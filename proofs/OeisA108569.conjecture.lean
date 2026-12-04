import FormalConjectures.OEIS.«108569»

/-! The existing odd witness has equal totients at itself and at its shift. -/

open OeisA108569

set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OeisA108569.conjecture) := by
  intro h
  have tx : Nat.totient 5095354107 = 3393612288 := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    decide +kernel
  have hx : A 5095354107 := by
    unfold A
    rw [tx]
    refine ⟨by decide, ?_⟩
    rw [Nat.totient_eq_div_primeFactors_mul]
    decide +kernel
  have hp := (show 0 < Nat.count A 2 by decide).trans_le
    (Nat.count_monotone A (show 2 ≤ 5095354107 by decide))
  exact (by decide : ¬ Even (5095354107 : ℕ)) (by
    simpa only [a, Nat.nth_count hx] using h _ hp)
