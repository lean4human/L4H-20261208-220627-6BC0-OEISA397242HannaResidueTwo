-- trureturing-ref: 6daa4c1eb7e4b9bf2fc02d74c90caca6805d2a29
import Target
import D5.S1.Recurrence.Residue.ExponentialSquareWeightTernarySupport

open PowerSeries
open D5.S1.Recurrence.Residue.ExponentialSquareWeightCatalanParity (a generating_unique)
open D5.S1.Recurrence.Residue.ExponentialSquareWeightTernarySupport (hanna_conjecture_two)

theorem A397242ResidueTwo.exponent_derivative_weights (b : ℕ → ℤ) (n : ℕ) (hn : 2 ≤ n) :
    coeff n (X * derivative (A397242ResidueTwo.exponent b)) =
      ((n : ℚ) ^ 2 - 1) * (b n : ℚ) / n := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  rw [coeff_succ_X_mul, coeff_derivative]
  simp only [A397242ResidueTwo.exponent, coeff_mk, ite_eq_right (Nat.succ_ne_zero k),
    ite_eq_right hn1]
  field_simp
  push_cast
  ring

private theorem source_coefficients (b : ℕ → ℤ)
    (h : mk (fun n => (b n : ℚ)) = (exp ℚ).subst (A397242ResidueTwo.exponent b)) :
    ∀ n : ℕ, b n = a n := by
  have hzero : constantCoeff (A397242ResidueTwo.exponent b) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [A397242ResidueTwo.exponent]
  have hconst := congrArg (constantCoeff (R := ℚ)) h
  rw [← coeff_zero_eq_constantCoeff_apply (mk _), coeff_mk,
    constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero (by exact hzero),
    constantCoeff_exp, map_one] at hconst
  have hderiv := congrArg (derivative (R := ℚ)) h
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hzero), derivative_exp, ← h] at hderiv
  have heq : X * derivative (mk (fun n => (b n : ℚ))) =
      (X * derivative (A397242ResidueTwo.exponent b)) * mk (fun n => (b n : ℚ)) := by
    rw [hderiv]
    ac_rfl
  have hm0 : coeff 0 (X * derivative (A397242ResidueTwo.exponent b)) = 0 := by simp
  have hm1 : coeff 1 (X * derivative (A397242ResidueTwo.exponent b)) = 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_derivative]
    simp [A397242ResidueTwo.exponent]
  intro n
  exact_mod_cast generating_unique _ _ hconst hm0 hm1
    (A397242ResidueTwo.exponent_derivative_weights b) heq n

theorem wishpool_solution : wishpool_target_prop := by
  intro b hb n hn
  rw [source_coefficients b hb n]
  exact hanna_conjecture_two n hn
