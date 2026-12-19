import EncisoActiveColors

open scoped BigOperators

namespace EncisoSpinChain

variable {N n : ℕ}

theorem permutationSlice_swap_relation (first second : Fin N) (v : SpinState N n)
    (c : ℂ) (hv : ∀ t, v (t ∘ Equiv.swap first second) = c * v t)
    (t : SpinWord N n) (i j : Fin N) :
    permutationSlice first second v t j i = c * permutationSlice first second v t i j := by
  classical
  symm
  unfold permutationSlice
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap first second))
  intro σ
  have hcomp : t ∘ (σ * Equiv.swap first second : Equiv.Perm (Fin N)) =
      (t ∘ σ) ∘ Equiv.swap first second := rfl
  change c * (if σ first = i ∧ σ second = j then v (t ∘ σ) else 0) =
    if σ (Equiv.swap first second first) = j ∧ σ (Equiv.swap first second second) = i then
      v (t ∘ (σ * Equiv.swap first second : Equiv.Perm (Fin N))) else 0
  rw [hcomp, hv]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_ite, mul_zero]
  simp only [and_comm]

theorem colorSlice_swap_relation (first second : Fin N) (v : SpinState N n)
    (c : ℂ) (hv : ∀ t, v (t ∘ Equiv.swap first second) = c * v t)
    (t : SpinWord N n) (a b : Fin n) :
    colorSlice first second v t b a = c * colorSlice first second v t a b := by
  classical
  by_cases h : ∃ p : Fin N × Fin N, p.1 ≠ p.2 ∧ t p.1 = a ∧ t p.2 = b
  · obtain ⟨⟨i,j⟩, hij, hi, hj⟩ := h
    subst a
    subst b
    rw [colorSlice_eq first second v t t rfl hij,
      colorSlice_eq first second v t t rfl hij.symm]
    exact permutationSlice_swap_relation first second v c hv t i j
  · have h' : ¬ ∃ p : Fin N × Fin N, p.1 ≠ p.2 ∧ t p.1 = b ∧ t p.2 = a := by
      rintro ⟨⟨i,j⟩, hij, hi, hj⟩
      exact h ⟨(j,i), hij.symm, hj, hi⟩
    simp [colorSlice, h, h']

end EncisoSpinChain
