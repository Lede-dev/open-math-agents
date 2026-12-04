import OMAStatements.S_oeis_a132364

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a132364.main := by
  intro S c G hS h0 hc hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let P : ℚ⟦X⟧ := 2 - 2*X + 2*X^3
  have K : G * (2 - X + X*S) = 2 := by linear_combination 2*hG + G*X*hc
  have s : 2 - X - P*G = X*S :=
    mul_left_cancel₀ (fun q => by
      simpa [← map_ofNat C] using congrArg constantCoeff q : 2 - X + X*S ≠ 0)
      (by linear_combination (norm := (dsimp [P]; ring)) -X^2*hS - P*K)
  have hL : (2 - X - P*G)^2 = X^2*(1-4*X) := by
    linear_combination X^2*hS + (2 - X - P*G + X*S)*s
  have h := congrArg (derivative ℚ) hL
  simp only [P, ← map_ofNat C] at h
  simp [Derivation.leibniz, pow_succ] at h
  simp only [map_ofNat] at h
  have E : -2*(X*((1-4*X)*(P*derivative ℚ G)))
      + (2*X*(1-4*X)*(2-6*X^2) + (2-12*X)*P)*G - 4 + 24*X - 4*X^2 = 0 :=
    (mul_eq_zero.1 (by
      linear_combination (norm := (dsimp [P]; ring)) (X^2*(1-4*X))*h - (2*X-12*X^2)*hL :
        ((2 - X - P*G) * X) * _ = 0)).resolve_left
      (mul_ne_zero (by rw [s]; exact mul_ne_zero X_ne_zero (by rintro rfl; simp at h0)) X_ne_zero)
  simp only [P, ← map_ofNat C] at E
  have c := congrArg (coeff (m+4)) E
  rcases m with _ | m <;>
  simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, coeff_derivative, coeff_X] at c ⊢ <;>
  linear_combination (1/4 : ℚ) * c
