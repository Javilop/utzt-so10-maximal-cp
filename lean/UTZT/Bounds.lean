module

public import UTZT.Trig
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Closed, signed fixed-point intervals. The tactic in Enclose proposes integers.
Each rounding decision is proved here using inequalities on integer products.
There is no computed floating point value in any of the statements.
-/
@[expose] public section

namespace UTZT
noncomputable section
namespace FP
def S : ℤ := 10 ^ 90
def val (z : ℤ) : ℝ := (z : ℝ) / (S : ℝ)
theorem pos : (0 : ℝ) < S := by norm_num [S]
theorem mono {a b : ℤ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) pos.le
theorem strict {a b : ℤ} (h : a < b) : val a < val b :=
  div_lt_div_of_pos_right (Int.cast_lt.mpr h) pos

def B (x : ℝ) (l u : ℤ) : Prop := val l ≤ x ∧ x ≤ val u
variable {x y : ℝ} {a b c d : ℤ}

theorem atom (n : ℕ) (z : ℤ) (e : decide (z = (n:ℤ)*S) = true) :
    B n z z := by
  have hn : val z = (n:ℝ) := by
    rw [val, of_decide_eq_true e, Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ pos.ne']
  exact ⟨hn.le, hn.ge⟩

theorem decimal (m e : ℕ) (z : ℤ) (h : decide (z * 10^e = (m:ℤ)*S) = true) :
    B (OfScientific.ofScientific m true e) z z := by
  have hn : val z = (m:ℝ) / 10^e := by
    rw [val, div_eq_div_iff pos.ne' (by positivity)]
    exact_mod_cast of_decide_eq_true h
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨hn.le, hn.ge⟩

theorem add (hx : B x a b) (hy : B y c d) (l u : ℤ)
    (e : decide (l = a+c ∧ u = b+d) = true) : B (x+y) l u := by
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true e
  unfold B val at *
  rw [Int.cast_add, Int.cast_add, add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem neg (hx : B x a b) (l u : ℤ)
    (e : decide (l = -b ∧ u = -a) = true) : B (-x) l u := by
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true e
  unfold B val at *
  rw [Int.cast_neg, Int.cast_neg, neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem sub (hx : B x a b) (hy : B y c d) (l u : ℤ)
    (e : decide (l = a-d ∧ u = b-c) = true) : B (x-y) l u := by
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true e
  unfold B val at *
  rw [Int.cast_sub, Int.cast_sub, sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem vle_mul {l a c : ℤ} (h : l*S ≤ a*c) : val l ≤ val a * val c := by
  unfold val
  rw [div_mul_div_comm, ← div_div, div_le_div_iff_of_pos_right pos,
      le_div_iff₀ pos]
  exact_mod_cast h

theorem mul_le_v {u a c : ℤ} (h : a*c ≤ u*S) : val a * val c ≤ val u := by
  unfold val
  rw [div_mul_div_comm, ← div_div, div_le_div_iff_of_pos_right pos,
      div_le_iff₀ pos]
  exact_mod_cast h

theorem mul (hx : B x a b) (hy : B y c d) (l u : ℤ)
    (e : decide (l*S ≤ a*c ∧ a*c ≤ u*S ∧ l*S ≤ a*d ∧ a*d ≤ u*S ∧
                 l*S ≤ b*c ∧ b*c ≤ u*S ∧ l*S ≤ b*d ∧ b*d ≤ u*S) = true) :
    B (x*y) l u := by
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8⟩ := of_decide_eq_true e
  have seg (z : ℝ) (h1 : B (z * val c) l u) (h2 : B (z * val d) l u) : B (z*y) l u := by
    rcases le_total 0 z with h|h
    · exact ⟨h1.1.trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans h2.2⟩
    · exact ⟨h2.1.trans (mul_le_mul_of_nonpos_left hy.2 h),
        (mul_le_mul_of_nonpos_left hy.1 h).trans h1.2⟩
  have h1 := seg (val a) ⟨vle_mul e1,mul_le_v e2⟩ ⟨vle_mul e3,mul_le_v e4⟩
  have h2 := seg (val b) ⟨vle_mul e5,mul_le_v e6⟩ ⟨vle_mul e7,mul_le_v e8⟩
  rcases le_total 0 y with h|h
  · exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right hx.1 h),
      (mul_le_mul_of_nonneg_right hx.2 h).trans h2.2⟩
  · exact ⟨h2.1.trans (mul_le_mul_of_nonpos_right hx.2 h),
      (mul_le_mul_of_nonpos_right hx.1 h).trans h1.2⟩

theorem invPos (hx : B x a b) (l u : ℤ)
    (e : decide (0 < a ∧ l*b ≤ S*S ∧ S*S ≤ u*a) = true) : B x⁻¹ l u := by
  obtain ⟨ha,hl,hu⟩ := of_decide_eq_true e
  have h0 : 0 < val a := div_pos (Int.cast_pos.mpr ha) pos
  have h1 : val S = 1 := div_self pos.ne'
  have lx := h0.trans_le hx.1
  constructor
  · refine le_trans ?_ (inv_anti₀ lx hx.2)
    rw [← one_div, le_div_iff₀ (lx.trans_le hx.2), ← h1]
    exact mul_le_v hl
  · refine le_trans (inv_anti₀ h0 hx.1) ?_
    rw [inv_le_iff_one_le_mul₀ h0, ← h1]
    exact vle_mul hu

theorem invNeg (x : ℝ) (l u : ℤ) (h : B (-((-x)⁻¹)) l u) : B x⁻¹ l u := by
  simpa only [inv_neg, neg_neg] using h

theorem div (x y : ℝ) (l u : ℤ) (h : B (x*y⁻¹) l u) : B (x/y) l u := by
  rwa [div_eq_mul_inv]
theorem sq (x : ℝ) (l u : ℤ) (h : B (x*x) l u) : B (x^2) l u := by
  rwa [pow_two]

theorem sqrt (hx : B x a b) (l u : ℤ)
    (e : decide (0 ≤ a ∧ 0 ≤ u ∧ l*l ≤ a*S ∧ b*S ≤ u*u) = true) :
    B (Real.sqrt x) l u := by
  obtain ⟨_,hu,hl2,hu2⟩ := of_decide_eq_true e
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    exact (mul_le_v hl2).trans hx.1
  · refine Real.sqrt_le_iff.mpr ⟨div_nonneg (by exact_mod_cast hu) pos.le, ?_⟩
    rw [pow_two]
    exact hx.2.trans (vle_mul hu2)

theorem sandwich {z : ℝ} (hz : z ∈ Set.Icc x y) (hx : B x a b) (hy : B y c d) :
    B z a d := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
theorem less (hx : B x a b) (hy : B y c d) (e : decide (b < c) = true) : x < y :=
  lt_of_le_of_lt hx.2 ((strict (of_decide_eq_true e)).trans_le hy.1)
theorem le (hx : B x a b) (hy : B y c d) (e : decide (b ≤ c) = true) : x ≤ y :=
  hx.2.trans ((mono (of_decide_eq_true e)).trans hy.1)

end FP
end
end UTZT
