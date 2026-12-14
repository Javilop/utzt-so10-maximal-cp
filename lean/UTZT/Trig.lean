module

public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Real trigonometric enclosures for the interval calculations

A single real Horner recurrence evaluates the even and odd parts of
the exponential series. The error estimate uses `Complex.exp_bound'`
on the imaginary axis. Angles are in radians.
-/

@[expose] public section

namespace UTZT

noncomputable section

/-- Starting with the term of degree `k`, strip its leading factor and
retain `n` further terms of the same parity. -/
def trigH (x : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | k, n + 1 => 1 - x * x / (((k + 1) * (k + 2) : ℕ) : ℝ) * trigH x (k + 2) n

@[simp] theorem trigH_zero (x : ℝ) (k : ℕ) : trigH x k 0 = 1 := rfl

theorem trigH_succ (x : ℝ) (k n : ℕ) :
    trigH x k (n + 1) = 1 - x * x / (((k + 1) * (k + 2) : ℕ) : ℝ) * trigH x (k + 2) n := rfl

open Complex Finset

private def eTerm (x : ℝ) (k : ℕ) : ℂ := (x * I) ^ k / k.factorial

private theorem eTerm_two (x : ℝ) (k : ℕ) :
    eTerm x (k + 2) = -(eTerm x k * ↑(x * x / (((k + 1) * (k + 2) : ℕ) : ℝ))) := by
  have fac : (k + 2).factorial = k.factorial * ((k + 1) * (k + 2)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ac_rfl
  unfold eTerm
  rw [fac, Nat.cast_mul, pow_add, mul_pow _ _ 2, I_sq, ofReal_div, ofReal_mul,
    ofReal_natCast, div_mul_div_comm, sq, mul_neg_one, mul_neg, neg_div]

private theorem horner_step (x : ℝ) (k n : ℕ) :
    eTerm x k * ↑(trigH x k (n + 1)) =
      eTerm x k + eTerm x (k + 2) * ↑(trigH x (k + 2) n) := by
  rw [trigH_succ, ofReal_sub, ofReal_one, ofReal_mul, mul_sub, mul_one, ← mul_assoc,
    eTerm_two, neg_mul, sub_eq_add_neg]

/-- Group an even number of consecutive Taylor terms by parity. -/
private theorem pair_sum (x : ℝ) (n k : ℕ) :
    ∑ j ∈ range (2 * n + 2), eTerm x (k + j) =
      eTerm x k * ↑(trigH x k n) + eTerm x (k + 1) * ↑(trigH x (k + 1) n) := by
  induction n generalizing k with
  | zero => simp [sum_range_succ]
  | succ n ih =>
    rw [show 2 * n.succ + 2 = 2 * n + 2 + 1 + 1 by omega, sum_range_succ', sum_range_succ']
    have shift : (fun j : ℕ => eTerm x (k + (j + 1 + 1))) = (fun j => eTerm x (k + 2 + j)) := by
      funext j
      exact congrArg (eTerm x) (by omega)
    rw [shift, ih, horner_step, horner_step, zero_add, add_zero]
    ac_rfl

private theorem exp_sum (x : ℝ) (n : ℕ) :
    ∑ j ∈ range (2 * n + 2), (x * I) ^ j / (j.factorial : ℂ) =
      ↑(trigH x 0 n) + ↑(x * trigH x 1 n) * I := by
  have h := pair_sum x n 0
  simp only [zero_add] at h
  change (∑ j ∈ range (2 * n + 2), eTerm x j) = _
  rw [h]
  simp [eTerm, mul_comm, mul_assoc]

/-- Cosine and sine truncated at degrees `2*n` and `2*n+1` respectively.
The same geometric bound on the omitted tail controls both components. -/
theorem trig_error (x : ℝ) (n : ℕ) (hx : |x| / ((2 * n + 3 : ℕ) : ℝ) ≤ 1 / 2) :
    |Real.cos x - trigH x 0 n| ≤ |x| ^ (2 * n + 2) / (2 * n + 2).factorial * 2 ∧
    |Real.sin x - x * trigH x 1 n| ≤ |x| ^ (2 * n + 2) / (2 * n + 2).factorial * 2 := by
  have hnorm : ‖x * I‖ = |x| := by rw [Complex.norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have hx' : ‖x * I‖ / ((2 * n + 2).succ : ℝ) ≤ 1 / 2 := by rw [hnorm]; exact hx
  have h := Complex.exp_bound' (x := x * I) (n := 2 * n + 2) hx'
  rw [exp_sum, hnorm] at h
  constructor
  · simpa only [sub_re, exp_ofReal_mul_I_re, add_re, ofReal_re, mul_I_re, ofReal_im,
      neg_zero, add_zero] using (abs_re_le_norm _).trans h
  · simpa only [sub_im, exp_ofReal_mul_I_im, add_im, ofReal_im, mul_I_im, ofReal_re,
      zero_add] using (abs_im_le_norm _).trans h

private theorem trig_error_36 (x : ℝ) (hx : |x| ≤ 2) :
    |Real.cos x - trigH x 0 36| ≤ 1 / 10 ^ 62 ∧
    |Real.sin x - x * trigH x 1 36| ≤ 1 / 10 ^ 62 := by
  have hs : |x| / (75 : ℝ) ≤ 1 / 2 := by
    exact (div_le_div_of_nonneg_right hx (by norm_num : (0 : ℝ) ≤ 75)).trans (by norm_num)
  have he : |x| ^ 74 / (Nat.factorial 74 : ℝ) * 2 ≤ 1 / 10 ^ 62 := by
    calc
      _ ≤ (2 : ℝ) ^ 74 / (Nat.factorial 74 : ℝ) * 2 := by gcongr
      _ ≤ _ := by norm_num
  have h := trig_error x 36 (by simpa using hs)
  exact ⟨h.1.trans he, h.2.trans he⟩

theorem cos_err (x : ℝ) (hx : |x| ≤ 2) :
    |Real.cos x - trigH x 0 36| ≤ 1 / 10 ^ 62 := (trig_error_36 x hx).1

theorem sin_err (x : ℝ) (hx : |x| ≤ 2) :
    |Real.sin x - x * trigH x 1 36| ≤ 1 / 10 ^ 62 := (trig_error_36 x hx).2

end
end UTZT
