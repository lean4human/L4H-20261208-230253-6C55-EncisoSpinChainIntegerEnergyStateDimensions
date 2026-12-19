import EncisoPairSymmetry
import EncisoSecondWeight
import EncisoOccurrenceKernel
import EncisoAdditiveCycle
import EncisoColorRank

open scoped BigOperators

namespace EncisoSpinChain

variable {N n : ℕ}

private abbrev secondWeight (z : Fin N → ℂ) (i j : Fin N) : ℂ :=
  z i ^ 2 + (N - 1 : ℕ) * z i * z j

private abbrev centeredSquare (z : Fin N → ℂ) (i : Fin N) : ℂ := 1 - z i ^ 2

private abbrev secondInput (first second : Fin N) (v : SpinState N n) : Prop :=
  (∀ t, v (t ∘ Equiv.swap first second) = v t) ∧ Symmetric (edgeCoefficientSum first second v)

private theorem edge_from_slice (hN : 3 ≤ N) (first second : Fin N) (hne : first ≠ second)
    (v : SpinState N n) (hv : ∀ t, v (t ∘ Equiv.swap first second) = v t)
    (ref : SpinWord N n) (σ : Equiv.Perm (Fin N)) :
    edgeCoefficientSum first second v (ref ∘ σ) =
      ((N.factorial : ℂ)⁻¹ * 2) * cycleWeight (colorSlice first second v ref) (ref ∘ σ) := by
  let Q := colorSlice first second v ref
  have hQ (a b : Fin n) : Q a b = Q b a := by
    simpa [Q] using (colorSlice_swap_relation first second v 1 (by simpa using hv) ref a b).symm
  unfold edgeCoefficientSum
  rw [symmetrize_eq_colorSlice first second hne _ v ref (ref ∘ σ)
    (wordContent_permute ref σ).symm]
  simp only [ite_mul, zero_mul, one_mul]
  rw [adjacent_pair_offDiag_sum_eq_two_cycleWeight hN
    (fun i j => Q ((ref ∘ σ) i) ((ref ∘ σ) j)) (fun i j => hQ _ _), mul_assoc]
  rfl

private theorem second_input_additive (hN : 5 ≤ N) (first second : Fin N) (hne : first ≠ second)
    (v : SpinState N n) (hv : secondInput first second v)
    {ν : Fin n → ℕ} (ref : SpinWord N n) (href : wordContent ref = ν) :
    ∃ g : ActiveColor ν → ℂ, ∀ i j : Fin N, i ≠ j →
      colorSlice first second v ref (ref i) (ref j) =
        g (activeWord ref href i) + g (activeWord ref href j) := by
  classical
  let Q := colorSlice first second v ref
  let W (i j : Fin N) := Q (ref i) (ref j)
  have hQ (a b : Fin n) : Q a b = Q b a := by
    have hv' : ∀ t, v (t ∘ Equiv.swap first second) = (1 : ℂ) * v t := by
      simpa using hv.1
    simpa [Q] using (colorSlice_swap_relation first second v 1 hv' ref a b).symm
  have hW (i j : Fin N) : W i j = W j i := hQ _ _
  have hc (σ τ : Equiv.Perm (Fin N)) : cycleWeight W σ = cycleWeight W τ := by
    have h := (hv.2 σ ref).trans (hv.2 τ ref).symm
    rw [edge_from_slice (by omega) first second hne v hv.1 ref σ,
      edge_from_slice (by omega) first second hne v hv.1 ref τ] at h
    have hne' : ((N.factorial : ℂ)⁻¹ * 2) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero N)) (by norm_num)
    exact (mul_left_cancel₀ hne' h : cycleWeight W σ = cycleWeight W τ)
  let a := Fin.castLE (by omega : 3 ≤ N)
  have h0 : a 0 ≠ a 1 := (Fin.castLE_injective _).ne (by decide)
  have h1 : a 0 ≠ a 2 := (Fin.castLE_injective _).ne (by decide)
  have h2 : a 1 ≠ a 2 := (Fin.castLE_injective _).ne (by decide)
  obtain ⟨f, hf⟩ := offDiagonal_additive_of_four_point W hW
    (four_point_of_cycleWeight_constant (by omega) W hW hc) h0 h1 h2
  let rep (a : ActiveColor ν) : Fin N := (activeWord_surjective ref href a).choose
  have hrep (a : ActiveColor ν) : activeWord ref href (rep a) = a :=
    (activeWord_surjective ref href a).choose_spec
  have hsame {i j : Fin N} (hij : ref i = ref j) : f i = f j := by
    have hz : ∃ z : Fin N, i ≠ z ∧ j ≠ z := by
      by_contra! h
      have hn (z : Fin N) : i = z ∨ j = z := by
        by_cases hi : i = z
        · exact Or.inl hi
        · exact Or.inr (h z hi)
      rcases hn (a 0) with hia | hja <;>
        rcases hn (a 1) with hib | hjb <;>
        rcases hn (a 2) with hic | hjc <;> aesop
    obtain ⟨z, hiz, hjz⟩ := hz
    exact additivePotential_eq_of_same_color ref Q f hf hij hiz hjz
  refine ⟨fun a => f (rep a), fun i j hij => ?_⟩
  have hi : ref i = ref (rep (activeWord ref href i)) := by
    exact (congrArg Subtype.val (hrep (activeWord ref href i))).symm
  have hj : ref j = ref (rep (activeWord ref href j)) := by
    exact (congrArg Subtype.val (hrep (activeWord ref href j))).symm
  simpa only [hsame hi, hsame hj] using hf i j hij


private theorem secondRange_upper (hN : 5 ≤ N) (first second : Fin N) (hne : first ≠ second)
    (ν : Fin n → ℕ) (hν : ∑ a, ν a = N) (z : Fin N → ℂ)
    (hz : ∑ i, z i = 0) (hz₂ : ∑ i, z i ^ 2 = (N : ℂ)) :
    stateSpan first second ν (secondInput first second) (secondWeight z) ≤
      LinearMap.range (weightedContent (ν := ν) (centeredSquare z)) := by
  classical
  apply Submodule.span_le.mpr
  intro w hw
  obtain ⟨v, hv, ha, rfl⟩ := hw
  obtain ⟨ref, href⟩ := exists_wordContent_eq ν hν
  obtain ⟨g, hg⟩ := second_input_additive hN first second hne v ha ref href
  let scale : ℂ := (N.factorial : ℂ)⁻¹ * (N : ℂ)
  refine ⟨fun a => scale * g a, ?_⟩
  funext t
  by_cases ht : wordContent t = ν
  · have hdata (i j : Fin N) (hij : i ≠ j) :
        colorSlice first second v ref (t i) (t j) =
          g (activeWord t ht i) + g (activeWord t ht j) := by
      obtain ⟨σ, hσ⟩ := exists_perm_of_wordContent_eq (ht.trans href.symm)
      subst t
      exact hg (σ i) (σ j) (σ.injective.ne hij)
    rw [weightedContent_apply _ _ _ ht, symmetrize_eq_colorSlice first second hne _ v ref t
      (href.trans ht.symm)]
    have hd :
        (∑ i, ∑ j, if i = j then 0 else secondWeight z i j *
          colorSlice first second v ref (t i) (t j)) =
        ∑ i, ∑ j, if i = j then 0 else secondWeight z i j *
          (g (activeWord t ht i) + g (activeWord t ht j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j <;> simp [hij, hdata]
    rw [hd, second_weight_sum_of_additive (by omega) z _ hz hz₂, ← mul_assoc]
    change (∑ i, centeredSquare z i * (scale * g (activeWord t ht i))) =
      scale * ∑ i, centeredSquare z i * g (activeWord t ht i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [weightedContent_off _ _ _ ht, symmetrize_offContent _ _ _ hv t ht]

private theorem symmetric_edge_pairInput (hN : 3 ≤ N) (first second : Fin N) (hne : first ≠ second)
    (ν : Fin n → ℕ) (g : Fin n → ℂ) :
    Symmetric (edgeCoefficientSum first second (pairInput ν first second (fun a b => g a + g b))) := by
  classical
  let Q (a b : Fin n) := g a + g b
  let c : ℂ := (N.factorial : ℂ)⁻¹ * pairCount first second first second
  have hh (t : SpinWord N n) (ht : wordContent t = ν) :
      edgeCoefficientSum first second (pairInput ν first second Q) t =
        c * (2 * cycleWeight Q t) := by
    unfold edgeCoefficientSum
    rw [symmetrize_pairInput ν first second hne _ Q t ht]
    simp only [ite_mul, one_mul, zero_mul]
    rw [adjacent_pair_offDiag_sum_eq_two_cycleWeight hN (fun i j => Q (t i) (t j))
      (fun i j => add_comm _ _)]
    rfl
  intro σ t
  by_cases ht : wordContent t = ν
  · rw [hh t ht, hh (t ∘ σ) ((wordContent_permute t σ).trans ht)]
    congr 2
    exact cycleWeight_additive_comp_perm g t σ
  · exact (symmetrize_offContent first second _ (pairInput_hasContent ν first second Q)
      (t ∘ σ) (by simpa [wordContent_permute] using ht)).trans
      (symmetrize_offContent first second _ (pairInput_hasContent ν first second Q) t ht).symm

private theorem secondRange_lower (hN : 5 ≤ N) (first second : Fin N) (hne : first ≠ second)
    (ν : Fin n → ℕ) (z : Fin N → ℂ) (hz : ∑ i, z i = 0) (hz₂ : ∑ i, z i ^ 2 = (N : ℂ)) :
    LinearMap.range (weightedContent (ν := ν) (centeredSquare z)) ≤
      stateSpan first second ν (secondInput first second) (secondWeight z) := by
  classical
  rintro _ ⟨g, rfl⟩
  let q := restrictActive g
  let Q (a b : Fin n) := q a + q b
  let v := pairInput ν first second Q
  let scale : ℂ := ((N.factorial : ℂ)⁻¹ * pairCount first second first second) * (N : ℂ)
  have hv := pairInput_hasContent ν first second Q
  have hcondition : secondInput first second v := by
    refine ⟨?_, symmetric_edge_pairInput (by omega) first second hne ν q⟩
    intro t
    simp only [v, pairInput_swap]
    congr 1
    funext a b
    exact add_comm _ _
  have hgen : symmetrize first second (secondWeight z) v ∈
      stateSpan first second ν (secondInput first second) (secondWeight z) :=
    Submodule.subset_span ⟨v, hv, hcondition, rfl⟩
  have hvalue : symmetrize first second (secondWeight z) v =
      scale • weightedContent (ν := ν) (centeredSquare z) g := by
    funext t
    by_cases ht : wordContent t = ν
    · rw [Pi.smul_apply, weightedContent_apply _ _ _ ht,
        symmetrize_pairInput ν first second hne _ Q t ht]
      have hq (i : Fin N) : q (t i) = g (activeWord t ht i) :=
        restrictActive_apply g (activeWord t ht i)
      simp only [Q, hq]
      rw [second_weight_sum_of_additive (by omega) z _ hz hz₂]
      simp [scale, smul_eq_mul, mul_assoc]
    · rw [symmetrize_offContent _ _ _ hv t ht, Pi.smul_apply, weightedContent_off _ _ _ ht, smul_zero]
  have hscale : scale ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero N))
        (pairCount_at_first_second_ne _ _)
    · exact_mod_cast (show N ≠ 0 by omega)
  have hm := Submodule.smul_mem _ scale⁻¹ hgen
  rwa [hvalue, smul_smul, inv_mul_cancel₀ hscale, one_smul] at hm

theorem secondStateRank (hN : 5 ≤ N) (first second : Fin N) (hne : first ≠ second)
    (ξ : Fin N → ℝ) (hξ : Sites ξ) (ν : Fin n → ℕ) (hν : ∑ a, ν a = N) :
    Module.finrank ℂ (stateSpan first second ν (secondInput first second)
      (secondWeight (fun i => (ξ i : ℂ)))) =
      (Finset.univ.filter (fun a => ν a ≠ 0)).card - 1 := by
  let z : Fin N → ℂ := fun i => ξ i
  have hz : ∑ i, z i = 0 := by
    dsimp only [z]
    exact_mod_cast sites_sum_zero (by omega) hξ
  have hz₂ : ∑ i, z i ^ 2 = (N : ℂ) := by
    dsimp only [z]
    exact_mod_cast sites_sum_sq (by omega) hξ
  have hEq := le_antisymm (secondRange_upper hN first second hne ν hν z hz hz₂)
    (secondRange_lower hN first second hne ν z hz hz₂)
  change Module.finrank ℂ (stateSpan first second ν (secondInput first second)
    (secondWeight z)) = _
  rw [hEq, ← card_activeColor]
  obtain ⟨t, ht⟩ := exists_wordContent_eq ν hν
  let a : Fin N := ⟨0, by omega⟩
  let _ : Nonempty (ActiveColor ν) := ⟨activeWord t ht a⟩
  have hw : ∃ i j : Fin N, centeredSquare z i ≠ centeredSquare z j := by
    obtain ⟨i,j,h⟩ := sites_square_weight_nonconstant (by omega) hξ.1
    refine ⟨i,j,fun e => h ?_⟩
    have e₂ : (ξ i : ℂ) ^ 2 = (ξ j : ℂ) ^ 2 := by
      linear_combination -e
    exact_mod_cast e₂
  have hzero : ∑ i, centeredSquare z i = 0 := by
    simp [Finset.sum_sub_distrib, hz₂]
  apply finrank_range_of_weighted_permutations _ (activeWord t ht) (activeWord_surjective t ht)
    (centeredSquare z) hw
  · intro c
    funext u
    by_cases h : wordContent u = ν
    · rw [weightedContent_apply _ _ _ h, ← Finset.sum_mul, hzero, zero_mul]
      rfl
    · exact weightedContent_off _ _ _ h
  · intro g hg σ
    have hperm := (wordContent_permute t σ).trans ht
    have he := congrFun hg (t ∘ σ)
    rwa [weightedContent_apply _ _ _ hperm, activeWord_comp] at he

end EncisoSpinChain
