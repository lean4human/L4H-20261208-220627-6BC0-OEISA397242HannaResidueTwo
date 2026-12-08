import Mathlib.RingTheory.PowerSeries.Exp

/-- The exponent in the defining ordinary generating function of OEIS A397242. -/
noncomputable def A397242ResidueTwo.exponent (a : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else if n = 1 then 1 else
      ((n : ℚ) ^ 2 - 1) * (a n : ℚ) / (n : ℚ) ^ 2

/-- OEIS A397242, third conjecture in the COMMENTS field. -/
def wishpool_target_prop : Prop :=
  ∀ a : ℕ → ℤ,
    PowerSeries.mk (fun n => (a n : ℚ)) =
      (PowerSeries.exp ℚ).subst (A397242ResidueTwo.exponent a) →
    ∀ n : ℕ, 0 < n →
      (a n % 3 = 2 ↔ ∃ i j : ℕ, i < j ∧ n + 2 = 3 ^ i + 3 ^ j)
