import EncisoPairData

open scoped BigOperators

namespace EncisoSpinChain

variable {N n : ℕ}

theorem wordContent_permute (t : SpinWord N n) (σ : Equiv.Perm (Fin N)) :
    wordContent (t ∘ σ) = wordContent t := by
  classical
  funext a
  have hc := Fintype.card_congr
    (Equiv.subtypeEquivOfSubtype (p := fun i : Fin N => t i = a) σ)
  simpa [wordContent, Fintype.card_subtype] using hc

theorem symmetrize_offContent (first second : Fin N) (W : Fin N → Fin N → ℂ)
    {ν : Fin n → ℕ} {v : SpinState N n} (hv : HasContent ν v)
    (t : SpinWord N n) (ht : wordContent t ≠ ν) : symmetrize first second W v t = 0 := by
  unfold symmetrize
  have hz (σ : Equiv.Perm (Fin N)) : v (t ∘ σ) = 0 := by
    by_contra h
    apply ht
    rw [← wordContent_permute t σ]
    exact funext (hv _ h)
  simp [hz]

noncomputable def pairInput (ν : Fin n → ℕ) (first second : Fin N)
    (Q : Fin n → Fin n → ℂ) : SpinState N n := by
  classical
  exact fun t => if wordContent t = ν then Q (t first) (t second) else 0

theorem pairInput_hasContent (ν : Fin n → ℕ) (first second : Fin N) (Q : Fin n → Fin n → ℂ) :
    HasContent ν (pairInput ν first second Q) := by
  classical
  intro t ht a
  by_cases e : wordContent t = ν
  · exact congrFun e a
  · exact (ht (by simp [pairInput, e])).elim

theorem pairInput_swap (ν : Fin n → ℕ) (first second : Fin N)
    (Q : Fin n → Fin n → ℂ) (t : SpinWord N n) :
    pairInput ν first second Q (t ∘ Equiv.swap first second) =
      pairInput ν first second (fun a b => Q b a) t := by
  classical
  simp [pairInput, wordContent_permute]

noncomputable def pairCount (first second i j : Fin N) : ℂ :=
  permutationSlice first second (fun _ : SpinWord N 1 => 1) (fun _ => 0) i j

theorem pairCount_eq (first second : Fin N) {i j i' j' : Fin N} (hij : i ≠ j) (hi'j' : i' ≠ j') :
    pairCount first second i j = pairCount first second i' j' :=
  permutationSlice_color_eq first second _ _ hij hi'j' rfl rfl

theorem pairCount_at_first_second_ne (first second : Fin N) :
    pairCount first second first second ≠ 0 := by
  classical
  let s : Finset (Equiv.Perm (Fin N)) := Finset.univ.filter
    (fun σ => σ first = first ∧ σ second = second)
  have hs : Equiv.refl (Fin N) ∈ s := by simp [s]
  have hc : 0 < s.card := Finset.card_pos.mpr ⟨_, hs⟩
  have he : pairCount first second first second = (s.card : ℂ) := by
    unfold pairCount permutationSlice
    rw [← Finset.sum_filter]
    simp [s]
  rw [he]
  exact_mod_cast hc.ne'

theorem pairInput_slice (first second : Fin N) (ν : Fin n → ℕ) (Q : Fin n → Fin n → ℂ)
    (t : SpinWord N n) (ht : wordContent t = ν) (i j : Fin N) :
    permutationSlice first second (pairInput ν first second Q) t i j =
      pairCount first second i j * Q (t i) (t j) := by
  classical
  unfold permutationSlice pairCount permutationSlice
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ first = i ∧ σ second = j
  · simp [h, pairInput, wordContent_permute, ht, Function.comp_apply]
  · simp [h]

/-- Pair data depending only on the two colors are realized up to the same nonzero scalar. -/
theorem symmetrize_pairInput (ν : Fin n → ℕ) (first second : Fin N) (hne : first ≠ second)
    (W : Fin N → Fin N → ℂ) (Q : Fin n → Fin n → ℂ) (t : SpinWord N n)
    (ht : wordContent t = ν) :
    symmetrize first second W (pairInput ν first second Q) t =
      ((N.factorial : ℂ)⁻¹ * pairCount first second first second) *
        ∑ i, ∑ j, if i = j then 0 else W i j * Q (t i) (t j) := by
  rw [symmetrize_eq_sum_slices, mul_assoc]
  apply congrArg ((N.factorial : ℂ)⁻¹ * ·)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp [permutationSlice_diagonal first second hne]
  · rw [if_neg hij, pairInput_slice first second ν Q t ht,
      pairCount_eq first second hij hne]
    ring

end EncisoSpinChain
