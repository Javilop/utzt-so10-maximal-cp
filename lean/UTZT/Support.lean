module

public import UTZT.Bounds

@[expose] public section

namespace UTZT.FP
noncomputable section

-- Name the real operations used in intermediate terms in the proof generator.
def one : ℝ := 1
def quot (x y : ℝ) := x / y
theorem zeroBox : B (0:ℝ) 0 0 := by norm_num [B,val,S]
theorem oneBox : B (1:ℝ) S S := by norm_num [B,val,S]
def opp (x : ℝ) := -x
def reci (x : ℝ) := x⁻¹
def prod (x y : ℝ) := x * y
def nat (n : ℕ) : ℝ := n

theorem pi : B Real.pi (314159265358979323846 * 10^70) (314159265358979323847 * 10^70) := by
  constructor
  · exact le_trans (by norm_num [val,S]) Real.pi_gt_d20.le
  · exact le_trans Real.pi_lt_d20.le (by norm_num [val,S])

def δ : ℤ := 10^28
theorem abs_le_two {x : ℝ} {a b : ℤ} (hx : B x a b)
    (h : decide (-2*S ≤ a ∧ b ≤ 2*S) = true) : |x| ≤ 2 := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true h
  exact abs_le.mpr ⟨le_trans (by norm_num [val,S]) ((mono hl).trans hx.1),
    le_trans (hx.2.trans (mono hu)) (by norm_num [val,S])⟩

theorem inflate {x y : ℝ} {a b : ℤ} (hx : B x a b) (h : |y-x| ≤ 1 / 10^62) :
    B y (a-δ) (b+δ) := by
  have he : val δ = 1 / 10^62 := by norm_num [val,δ,S]
  have h1 : val (a-δ) = val a - val δ := by rw [val,val,val,Int.cast_sub,sub_div]
  have h2 : val (b+δ) = val b + val δ := by rw [val,val,val,Int.cast_add,add_div]
  rw [← he, abs_le] at h
  unfold B at *
  rw [h1,h2]
  constructor <;> linarith

theorem sine (x : ℝ) (a b c d : ℤ) (hx : B x a b)
    (e : decide (-2*S ≤ a ∧ b ≤ 2*S) = true)
    (ht : B (x * trigH x 1 36) c d) : B (Real.sin x) (c-δ) (d+δ) :=
  inflate ht (sin_err x (abs_le_two hx e))
theorem cosine (x : ℝ) (a b c d : ℤ) (hx : B x a b)
    (e : decide (-2*S ≤ a ∧ b ≤ 2*S) = true)
    (ht : B (trigH x 0 36) c d) : B (Real.cos x) (c-δ) (d+δ) :=
  inflate ht (cos_err x (abs_le_two hx e))

theorem inside {x y z : ℝ} (h : x ≤ z) (h' : z ≤ y) : z ∈ Set.Icc x y := ⟨h,h'⟩
theorem widen {x : ℝ} {a b : ℤ} (hx : B x a b) (l u : ℤ)
    (e : decide (l ≤ a ∧ b ≤ u) = true) : B x l u := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true e
  exact ⟨(mono hl).trans hx.1, hx.2.trans (mono hu)⟩
end
end UTZT.FP
