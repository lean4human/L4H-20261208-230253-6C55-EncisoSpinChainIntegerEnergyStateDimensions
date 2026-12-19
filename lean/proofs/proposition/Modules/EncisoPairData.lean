import EncisoOrbit

open scoped BigOperators

namespace EncisoSpinChain

variable {N n : ℕ}

theorem permutationSlice_transport (first second : Fin N) (v : SpinState N n)
    {t t' : SpinWord N n} (π : Equiv.Perm (Fin N)) (hπ : t' ∘ π = t) (i j : Fin N) :
    permutationSlice first second v t i j =
      permutationSlice first second v t' (π i) (π j) := by
  classical
  unfold permutationSlice
  apply Fintype.sum_equiv (Equiv.mulLeft π)
  intro σ
  change (if σ first = i ∧ σ second = j then v (t ∘ σ) else 0) =
    (if π (σ first) = π i ∧ π (σ second) = π j then
      v (t' ∘ (π * σ : Equiv.Perm (Fin N))) else 0)
  have hcomp : t' ∘ (π * σ : Equiv.Perm (Fin N)) = t ∘ σ := by
    funext k
    exact congrFun hπ (σ k)
  rw [hcomp]
  simp only [π.injective.eq_iff]

theorem permutationSlice_diagonal (first second : Fin N) (hne : first ≠ second)
    (v : SpinState N n) (t : SpinWord N n) (i : Fin N) :
    permutationSlice first second v t i i = 0 := by
  unfold permutationSlice
  apply Finset.sum_eq_zero
  intro σ _
  split
  next h => exact (hne (σ.injective (h.1.trans h.2.symm))).elim
  next => rfl

/-- A canonical set of pair coefficients for an input, referred to one word of the content. -/
noncomputable def colorSlice (first second : Fin N) (v : SpinState N n) (t : SpinWord N n)
    (a b : Fin n) : ℂ := by
  classical
  exact if h : ∃ p : Fin N × Fin N, p.1 ≠ p.2 ∧ t p.1 = a ∧ t p.2 = b then
    permutationSlice first second v t h.choose.1 h.choose.2 else 0

theorem colorSlice_eq (first second : Fin N) (v : SpinState N n) (ref t : SpinWord N n)
    (h : wordContent ref = wordContent t) {i j : Fin N} (hij : i ≠ j) :
    colorSlice first second v ref (t i) (t j) = permutationSlice first second v t i j := by
  classical
  rcases exists_perm_of_wordContent_eq h with ⟨π, hπ⟩
  let s := π.symm i
  let u := π.symm j
  have hsu : s ≠ u := fun hs => hij (π.symm.injective hs)
  have hsi : ref s = t i := by
    rw [← hπ]
    simp [s]
  have huj : ref u = t j := by
    rw [← hπ]
    simp [u]
  have hp : ∃ p : Fin N × Fin N, p.1 ≠ p.2 ∧ ref p.1 = t i ∧ ref p.2 = t j :=
    ⟨(s,u), hsu, hsi, huj⟩
  rw [colorSlice, dite_eq_left hp]
  calc
    _ = permutationSlice first second v ref s u :=
      permutationSlice_color_eq first second v ref hp.choose_spec.1 hsu
        (hp.choose_spec.2.1.trans hsi.symm) (hp.choose_spec.2.2.trans huj.symm)
    _ = _ := by simpa [s,u] using permutationSlice_transport first second v π hπ s u

theorem symmetrize_eq_colorSlice (first second : Fin N) (hne : first ≠ second)
    (weight : Fin N → Fin N → ℂ) (v : SpinState N n) (ref t : SpinWord N n)
    (h : wordContent ref = wordContent t) :
    symmetrize first second weight v t = (N.factorial : ℂ)⁻¹ *
      ∑ i, ∑ j, if i = j then 0 else weight i j * colorSlice first second v ref (t i) (t j) := by
  rw [symmetrize_eq_sum_slices]
  apply congrArg ((N.factorial : ℂ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : i = j
  · subst j
    simp [permutationSlice_diagonal first second hne v t]
  · simp [hj, colorSlice_eq first second v ref t h hj]

end EncisoSpinChain
