module

public meta import Lean
public import UTZT.Support

/-!
Interval proof generator. All arithmetic here only proposes endpoints. The
resulting terms must typecheck with the lemmas in Bounds and Support.
-/
public meta section

open Lean Meta Elab Tactic
namespace UTZT.Range

structure Box where
  x : Expr
  lo : Int
  hi : Int
  pf : Expr

def scale : Int := 10^90
def zi : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def yes : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
def atom (n : Nat) : Box :=
  if n == 1 then ⟨mkConst ``UTZT.FP.one,scale,scale,mkConst ``UTZT.FP.oneBox⟩ else
  let z := n * scale
  let k := mkRawNatLit n
  ⟨mkApp (mkConst ``FP.nat) k, z, z, mkApp3 (mkConst ``FP.atom) k (zi z) yes⟩

def unary (n : Name) (e : Expr) (x : Box) (l u : Int) : Box :=
  ⟨e, l, u, mkAppN (mkConst n) #[x.x,zi x.lo,zi x.hi,x.pf,zi l,zi u,yes]⟩

def binArgs (x y : Box) : Array Expr :=
  #[x.x, y.x, zi x.lo, zi x.hi, zi y.lo, zi y.hi, x.pf, y.pf]

def binary (n : Name) (e : Expr) (x y : Box) (l u : Int) : Box :=
  ⟨e,l,u,mkAppN (mkConst n) (binArgs x y ++ #[zi l,zi u,yes])⟩

def neg (x : Box) := unary ``FP.neg (mkApp (mkConst ``FP.opp) x.x) x (-x.hi) (-x.lo)
def mul (x y : Box) : Box :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  binary ``FP.mul (mkApp2 (mkConst ``FP.prod) x.x y.x) x y
    (min (min a b) (min c d) / scale) (- (-(max (max a b) (max c d)) / scale))

def posInv (x : Box) : Box :=
  unary ``FP.invPos (mkApp (mkConst ``FP.reci) x.x) x
    (scale*scale / x.hi) (- (-(scale*scale) / x.lo))

def inv (x : Box) : Box :=
  if x.lo > 0 then posInv x else
    let r := neg (posInv (neg x))
    ⟨mkApp (mkConst ``FP.reci) x.x, r.lo, r.hi,
      mkApp4 (mkConst ``FP.invNeg) x.x (zi r.lo) (zi r.hi) r.pf⟩

def trig (e : Expr) (x : Box) (sine : Bool) : Box := Id.run do
  let offset := if sine then 1 else 0
  let mut h := atom 1
  let xx := mul x x
  for i in [:36] do
    let k := 2 * (35-i) + offset
    let y := atom ((k+1)*(k+2))
    let r := mul xx (posInv y)
    let q : Box := ⟨mkApp2 (mkConst ``UTZT.FP.quot) xx.x y.x,r.lo,r.hi,
      mkApp5 (mkConst ``UTZT.FP.div) xx.x y.x (zi r.lo) (zi r.hi) r.pf⟩
    let v := mul q h
    let expr := mkApp3 (mkConst ``trigH) x.x (mkRawNatLit k) (mkRawNatLit (i+1))
    h := binary ``FP.sub expr (atom 1) v (scale-v.hi) (scale-v.lo)
  if sine then h := mul x h
  return ⟨e,h.lo-10^28,h.hi+10^28,
    mkAppN (mkConst (if sine then ``FP.sine else ``FP.cosine))
      #[x.x,zi x.lo,zi x.hi,zi h.lo,zi h.hi,x.pf,yes,h.pf]⟩

abbrev Calc := StateT (Std.HashMap Expr Box) MetaM
def head (e : Expr) := e.getAppFn.constName?.getD .anonymous

def known (e : Expr) : Bool :=
  [``HAdd.hAdd,``HSub.hSub,``HMul.hMul,``HDiv.hDiv,``HPow.hPow,
   ``Neg.neg,``OfNat.ofNat,``Real.pi,``Real.sin,``Real.cos,
   ``Real.sqrt,``OfScientific.ofScientific].contains (head e)

partial def range (a : Expr) : Calc Box := do
  let a := a.consumeMData
  if let some v := (← get)[a]? then return v
  let e ← whnfHeadPred a fun x => pure (!known x)
  let n := head e
  let v ← (do
    if let some v := (← get)[e]? then return v
    if n == ``Real.pi then
      return ⟨e,314159265358979323846*10^70,314159265358979323847*10^70,mkConst ``FP.pi⟩
    if n == ``OfNat.ofNat then
      let some d := (e.getAppArgs[1]!).rawNatLit? | throwError "expected numeral"
      if d == 0 then return ⟨e,0,0,mkConst ``UTZT.FP.zeroBox⟩
      return atom d
    if n == ``OfScientific.ofScientific then
      let args := e.getAppArgs
      let some m := args[2]!.rawNatLit? | throwError "expected decimal"
      let some d := args[4]!.rawNatLit? | throwError "expected decimal"
      let z := (m : Int)*scale / 10^d
      return ⟨e,z,z,mkApp4 (mkConst ``FP.decimal) args[2]! args[4]! (zi z) yes⟩
    unless known e do throwError "unrecognized real term {e} (head {n}) in {a}"
    let arg := e.appArg!
    if n == ``Neg.neg then return neg (← range arg)
    if n == ``Real.sqrt then
      let x ← range arg
      if x.lo < 0 then throwError "negative radicand bound for {arg}"
      return unary ``FP.sqrt e x (x.lo*scale).toNat.sqrt ((x.hi*scale).toNat.sqrt+1)
    if n == ``Real.sin || n == ``Real.cos then
      let x ← range arg
      if x.lo < -2*scale || x.hi > 2*scale then throwError "angle out of range"
      return trig e x (n == ``Real.sin)
    let x ← range e.appFn!.appArg!
    if n == ``HPow.hPow then
      unless (← getNatValue? arg) == some 2 do throwError "expected square"
      let r := mul x x
      return ⟨e,r.lo,r.hi,mkApp4 (mkConst ``FP.sq) x.x (zi r.lo) (zi r.hi) r.pf⟩
    let y ← range arg
    if n == ``HAdd.hAdd then return binary ``FP.add e x y (x.lo+y.lo) (x.hi+y.hi)
    if n == ``HSub.hSub then return binary ``FP.sub e x y (x.lo-y.hi) (x.hi-y.lo)
    if n == ``HMul.hMul then return mul x y
    if y.lo ≤ 0 && y.hi ≥ 0 then throwError "cannot invert {arg}"
    let r := mul x (inv y)
    return ⟨e,r.lo,r.hi,mkApp5 (mkConst ``FP.div) x.x y.x (zi r.lo) (zi r.hi) r.pf⟩ : Calc Box)
  modify fun s => (s.insert e { v with x := e }).insert a { v with x := a }
  return { v with x := a }

def mem? (t : Expr) : Option (Expr × Expr × Expr) := do
  guard (t.isAppOf ``Membership.mem)
  let s := t.appFn!.appArg!
  guard (s.isAppOf ``Set.Icc)
  return (t.appArg!, s.appFn!.appArg!, s.appArg!)

def assumeBox (p : Expr) : Calc Unit := do
  let t ← instantiateMVars (← inferType p)
  let some (z,a,b) := mem? t | throwError "expected Icc assumption, got {t}"
  let x ← range a
  let y ← range b
  let h := mkAppN (mkConst ``FP.sandwich)
    #[a,b,zi x.lo,zi x.hi,zi y.lo,zi y.hi,z,p,x.pf,y.pf]
  modify fun s => s.insert z.consumeMData ⟨z,x.lo,y.hi,h⟩

def cmp (x y : Box) (lt : Bool) : Calc Expr := do
  if x.hi > y.lo || (lt && x.hi == y.lo) then
    throwError "inconclusive ranges for {x.x} and {y.x} (scaled by 10^90):\n[{x.lo}, {x.hi}]\n[{y.lo}, {y.hi}]"
  return mkAppN (mkConst (if lt then ``FP.less else ``FP.le)) ((binArgs x y).push yes)

partial def prove (t : Expr) : Calc Expr := do
  let t := t.consumeMData
  if t.isAppOf ``And then
    let l := t.appFn!.appArg!
    let r := t.appArg!
    return mkApp4 (mkConst ``And.intro) l r (← prove l) (← prove r)
  if let some (z,l,r) := mem? t then
    let x ← range z
    return mkApp5 (mkConst ``FP.inside) l r z (← cmp (← range l) x false) (← cmp x (← range r) false)
  unless [``LT.lt,``LE.le,``Ne].contains (head t) do throwError "unsupported goal {t}"
  let x ← range t.appFn!.appArg!
  let y ← range t.appArg!
  if t.isAppOf ``Ne then
    if x.hi < y.lo then return ← mkAppM ``ne_of_lt #[← cmp x y true]
    return ← mkAppM ``ne_of_gt #[← cmp y x true]
  cmp x y (t.isAppOf ``LT.lt)

elab "enclose" " [" hs:ident,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let go : Calc Expr := do
    for id in hs.getElems do assumeBox (← getFVarFromUserName id.getId)
    prove t
  let (pf,_) ← go.run {}
  g.assign pf
  replaceMainGoal []

end UTZT.Range
