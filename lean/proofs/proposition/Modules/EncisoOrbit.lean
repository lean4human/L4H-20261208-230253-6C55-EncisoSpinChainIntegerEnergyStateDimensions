import Mathlib
import Target

open scoped BigOperators

namespace EncisoSpinChain

variable {N n : ℕ}

def wordContent (t : SpinWord N n) (a : Fin n) : ℕ :=
  (Finset.univ.filter (fun i => t i = a)).card

private theorem wordContent_eq_card (t : SpinWord N n) (a : Fin n) :
    wordContent t a = Fintype.card {i // t i = a} := by
  simp [wordContent, Fintype.card_subtype]

/-- Equal-content words are in the same orbit of site permutations. -/
theorem exists_perm_of_wordContent_eq {s t : SpinWord N n}
    (h : wordContent s = wordContent t) :
    ∃ π : Equiv.Perm (Fin N), t ∘ π = s := by
  classical
  have fibers (a : Fin n) : Fintype.card {i // s i = a} = Fintype.card {i // t i = a} := by
    rw [← wordContent_eq_card, ← wordContent_eq_card, h]
  let e (a : Fin n) := Fintype.equivOfCardEq (fibers a)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext i
  exact (e (s i) ⟨i, rfl⟩).property

private theorem swap_preserves_color (t : SpinWord N n) {i j : Fin N} (h : t i = t j) :
    t ∘ Equiv.swap i j = t := by
  funext a
  by_cases hi : a = i
  · subst a
    simpa only [Function.comp_apply, Equiv.swap_apply_left] using h.symm
  by_cases hj : a = j
  · subst a
    simpa only [Function.comp_apply, Equiv.swap_apply_right] using h
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem pair_color_perm (t : SpinWord N n) {i j i' j' : Fin N}
    (hij : i ≠ j) (hi'j' : i' ≠ j') (hi : t i = t i') (hj : t j = t j') :
    ∃ π : Equiv.Perm (Fin N), π i = i' ∧ π j = j' ∧ t ∘ π = t := by
  let p := Equiv.swap i i'
  have hp : t ∘ p = t := swap_preserves_color t hi
  have hpi : p i = i' := Equiv.swap_apply_left _ _
  have hpj : p j ≠ i' := by
    intro e
    exact hij (p.injective (hpi.trans e.symm))
  have hc : t (p j) = t j' := (congrFun hp j).trans hj
  let q := Equiv.swap (p j) j'
  have hq : t ∘ q = t := swap_preserves_color t hc
  refine ⟨p.trans q, ?_, ?_, ?_⟩
  · change q (p i) = i'
    rw [hpi]
    exact Equiv.swap_apply_of_ne_of_ne hpj.symm hi'j'
  · exact Equiv.swap_apply_left _ _
  · funext a
    exact (congrFun hq (p a)).trans (congrFun hp a)

noncomputable def permutationSlice (first second : Fin N) (v : SpinState N n)
    (t : SpinWord N n) (i j : Fin N) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N),
    if σ first = i ∧ σ second = j then v (t ∘ σ) else 0

theorem permutationSlice_color_eq (first second : Fin N) (v : SpinState N n)
    (t : SpinWord N n) {i j i' j' : Fin N}
    (hij : i ≠ j) (hi'j' : i' ≠ j') (hi : t i = t i') (hj : t j = t j') :
    permutationSlice first second v t i j = permutationSlice first second v t i' j' := by
  classical
  rcases pair_color_perm t hij hi'j' hi hj with ⟨π, hπi, hπj, hπ⟩
  let e : Equiv.Perm (Equiv.Perm (Fin N)) := Equiv.mulLeft π
  unfold permutationSlice
  apply Fintype.sum_equiv e
  intro σ
  change (if σ first = i ∧ σ second = j then _ else _) =
    (if π (σ first) = i' ∧ π (σ second) = j' then v (t ∘ (π * σ : Equiv.Perm (Fin N))) else 0)
  simp only [← hπi, ← hπj, π.injective.eq_iff]
  have hcomp : t ∘ (π * σ) = t ∘ σ := by
    funext k
    exact congrFun hπ (σ k)
  rw [hcomp]

theorem symmetrize_eq_sum_slices (first second : Fin N) (weight : Fin N → Fin N → ℂ)
    (v : SpinState N n) (t : SpinWord N n) :
    symmetrize first second weight v t =
      (N.factorial : ℂ)⁻¹ * ∑ i, ∑ j, weight i j * permutationSlice first second v t i j := by
  classical
  unfold symmetrize
  apply congrArg ((N.factorial : ℂ)⁻¹ * ·)
  unfold permutationSlice
  have ho (σ : Equiv.Perm (Fin N)) :
      (∑ i : Fin N, ∑ j : Fin N,
        if σ first = i ∧ σ second = j then weight i j * v (t ∘ σ) else 0) =
        weight (σ first) (σ second) * v (t ∘ σ) := by
    have hi (i : Fin N) :
        (∑ j : Fin N, if σ first = i ∧ σ second = j then weight i j * v (t ∘ σ) else 0) =
          (if σ first = i then weight i (σ second) * v (t ∘ σ) else 0) := by
      by_cases h : σ first = i
      · simp [h, eq_comm]
      · simp [h]
    simp_rw [hi]
    simp [eq_comm]
  simp_rw [Finset.mul_sum, mul_ite, mul_zero, ← ho]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]


/-- Every nonnegative multiplicity vector summing to the number of sites is realized. -/
theorem exists_wordContent_eq (ν : Fin n → ℕ) (hν : ∑ a, ν a = N) :
    ∃ t : SpinWord N n, wordContent t = ν := by
  classical
  have hc : Fintype.card (Fin N) = Fintype.card (Σ a : Fin n, Fin (ν a)) := by
    simp [Fintype.card_sigma, hν]
  let e := Fintype.equivOfCardEq hc
  let t : SpinWord N n := fun i => (e i).1
  refine ⟨t, ?_⟩
  funext a
  rw [wordContent_eq_card]
  let F : {p : (Σ b : Fin n, Fin (ν b)) // p.1 = a} ≃ Fin (ν a) :=
    { toFun := fun p => p.property ▸ p.val.2
      invFun := fun j => ⟨⟨a, j⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨b, j⟩, h⟩
        cases h
        rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr ((Equiv.subtypeEquivOfSubtype
    (p := fun p : (Σ b : Fin n, Fin (ν b)) => p.1 = a) e).trans F)
  simpa [t] using h

end EncisoSpinChain
