import EncisoActiveColors
import EncisoColorRank
import EncisoSiteMoments

open scoped BigOperators

namespace EncisoSpinChain

variable {N n : ℕ}

private noncomputable def firstSlice (first : Fin N) (v : SpinState N n)
    (t : SpinWord N n) (i : Fin N) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), if σ first = i then v (t ∘ σ) else 0

private theorem firstSlice_transport (first : Fin N) (v : SpinState N n)
    {t t' : SpinWord N n} (π : Equiv.Perm (Fin N)) (hπ : t' ∘ π = t) (i : Fin N) :
    firstSlice first v t i = firstSlice first v t' (π i) := by
  unfold firstSlice
  apply Fintype.sum_equiv (Equiv.mulLeft π)
  intro σ
  change (if σ first = i then v (t ∘ σ) else 0) =
    (if π (σ first) = π i then v (t' ∘ (π * σ : Equiv.Perm (Fin N))) else 0)
  have hcomp : t' ∘ (π * σ : Equiv.Perm (Fin N)) = t ∘ σ := by
    funext k
    exact congrFun hπ (σ k)
  rw [hcomp]
  simp only [π.injective.eq_iff]

private theorem firstSlice_equal_color (first : Fin N) (v : SpinState N n)
    {ref t : SpinWord N n} (ht : wordContent ref = wordContent t)
    {i j : Fin N} (hc : ref i = t j) :
    firstSlice first v ref i = firstSlice first v t j := by
  obtain ⟨π, hπ⟩ := exists_perm_of_wordContent_eq ht
  rw [firstSlice_transport first v π hπ]
  have hcolor : t (π i) = t j := (congrFun hπ i).trans hc
  have hswap : t ∘ Equiv.swap (π i) j = t := by
    funext a
    by_cases ha : a = π i
    · subst a
      simpa only [Function.comp_apply, Equiv.swap_apply_left] using hcolor.symm
    by_cases hb : a = j
    · subst a
      simpa only [Function.comp_apply, Equiv.swap_apply_right] using hcolor
    simp [Equiv.swap_apply_of_ne_of_ne ha hb]
  simpa only [Equiv.swap_apply_left] using firstSlice_transport first v _ hswap (π i)

private theorem symmetrize_firstWeight (first second : Fin N) (w : Fin N → ℂ)
    (v : SpinState N n) (t : SpinWord N n) :
    symmetrize first second (fun i _ => w i) v t =
      (N.factorial : ℂ)⁻¹ * ∑ i, w i * firstSlice first v t i := by
  classical
  unfold symmetrize firstSlice
  apply congrArg ((N.factorial : ℂ)⁻¹ * ·)
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp [eq_comm]

private noncomputable def firstCount (first i : Fin N) : ℂ :=
  firstSlice first (fun _ : SpinWord N 1 => 1) (fun _ => 0) i

private theorem firstCount_eq (first i : Fin N) :
    firstCount first i = firstCount first first :=
  firstSlice_equal_color first _ rfl rfl

private theorem firstCount_ne_zero (first : Fin N) : firstCount first first ≠ 0 := by
  classical
  let s : Finset (Equiv.Perm (Fin N)) := Finset.univ.filter (fun σ => σ first = first)
  have hs : Equiv.refl (Fin N) ∈ s := by simp [s]
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨_, hs⟩
  have hc : firstCount first first = (s.card : ℂ) := by
    unfold firstCount firstSlice
    rw [← Finset.sum_filter]
    simp [s]
  rw [hc]
  exact_mod_cast hpos.ne'

private theorem firstSlice_pairInput (ν : Fin n → ℕ) (first second : Fin N)
    (G : Fin n → ℂ) (t : SpinWord N n) (ht : wordContent t = ν) (i : Fin N) :
    firstSlice first (pairInput ν first second (fun a _ => G a)) t i =
      firstCount first first * G (t i) := by
  classical
  rw [← firstCount_eq first i]
  unfold firstCount firstSlice
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ first = i
  · simp [h, pairInput, wordContent_permute, ht, Function.comp_apply]
  · simp [h]

/-- The span of outputs with a one-site weight is exactly the range of
the corresponding weighted sums of functions of the colors. -/
theorem stateSpan_firstWeight_eq_range (first second : Fin N)
    (ν : Fin n → ℕ) (hν : ∑ a, ν a = N) (w : Fin N → ℂ) :
    stateSpan first second ν (fun _ => True) (fun i _ => w i) =
      LinearMap.range (weightedContent (ν := ν) w) := by
  classical
  obtain ⟨ref, href⟩ := exists_wordContent_eq ν hν
  have hsurj := activeWord_surjective ref href
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, -, rfl⟩
    let g (a : ActiveColor ν) : ℂ :=
      (N.factorial : ℂ)⁻¹ * firstSlice first v ref (hsurj a).choose
    refine ⟨g, ?_⟩
    funext t
    by_cases ht : wordContent t = ν
    · rw [weightedContent_apply w g t ht, symmetrize_firstWeight, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hc : ref (hsurj (activeWord t ht i)).choose = t i :=
        congrArg Subtype.val (hsurj (activeWord t ht i)).choose_spec
      rw [show g (activeWord t ht i) =
          (N.factorial : ℂ)⁻¹ * firstSlice first v t i by
        exact congrArg ((N.factorial : ℂ)⁻¹ * ·)
          (firstSlice_equal_color first v (href.trans ht.symm) hc)]
      ring
    · rw [weightedContent_off w g t ht, symmetrize_offContent _ _ _ hv t ht]
  · rintro _ ⟨g, rfl⟩
    let factor : ℂ := (N.factorial : ℂ)⁻¹ * firstCount first first
    have hfac : factor ≠ 0 := by
      have hfactorial : (N.factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero N
      exact mul_ne_zero (inv_ne_zero hfactorial) (firstCount_ne_zero first)
    let G (a : Fin n) : ℂ := factor⁻¹ * restrictActive g a
    let v := pairInput ν first second fun a _ => G a
    have hv : HasContent ν v := pairInput_hasContent _ _ _ _
    apply Submodule.subset_span
    refine ⟨v, hv, trivial, ?_⟩
    funext t
    by_cases ht : wordContent t = ν
    · rw [weightedContent_apply w g t ht, symmetrize_firstWeight, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change _ = (N.factorial : ℂ)⁻¹ * (w i * firstSlice first v t i)
      rw [show firstSlice first v t i = firstCount first first * G (t i) from
        firstSlice_pairInput ν first second G t ht i]
      have hg : G (t i) = factor⁻¹ * g (activeWord t ht i) := by
        exact congrArg (factor⁻¹ * ·) (restrictActive_apply g (activeWord t ht i))
      rw [hg]
      calc
        w i * g (activeWord t ht i) = (factor * factor⁻¹) * (w i * g (activeWord t ht i)) := by
          rw [mul_inv_cancel₀ hfac, one_mul]
        _ = _ := by dsimp [factor]; ring
    · rw [weightedContent_off w g t ht, symmetrize_offContent _ _ _ hv t ht]

/-- The exact dimension of the first family in the frozen statement. -/
theorem firstStateSpan_finrank (first second : Fin N) (hN : 2 ≤ N)
    (ξ : Fin N → ℝ) (hξ : Sites ξ) (ν : Fin n → ℕ) (hν : ∑ a, ν a = N) :
    Module.finrank ℂ (stateSpan first second ν (fun _ => True)
      (fun i _ => (ξ i : ℂ))) = (Finset.univ.filter fun a => ν a ≠ 0).card - 1 := by
  classical
  obtain ⟨ref, href⟩ := exists_wordContent_eq ν hν
  let _ : Nonempty (ActiveColor ν) := ⟨activeWord ref href ⟨0, by omega⟩⟩
  let w (i : Fin N) : ℂ := ξ i
  have hdiff : ∃ i j, w i ≠ w j := by
    let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨1, by omega⟩
    have hij : i < j := by change 0 < 1; decide
    refine ⟨i, j, ?_⟩
    change (ξ i : ℂ) ≠ (ξ j : ℂ)
    exact_mod_cast (hξ.1 hij).ne
  have hsum : ∑ i, w i = 0 := by
    have hz := sites_sum_zero (by omega : 1 ≤ N) hξ
    change (∑ i, (ξ i : ℂ)) = 0
    exact_mod_cast hz
  rw [stateSpan_firstWeight_eq_range first second ν hν w, ← card_activeColor ν]
  apply finrank_range_of_weighted_permutations (weightedContent w) (activeWord ref href)
    (activeWord_surjective ref href) w hdiff
  · intro c
    funext t
    by_cases ht : wordContent t = ν
    · rw [weightedContent_apply w _ t ht, ← Finset.sum_mul, hsum, zero_mul]
      rfl
    · exact weightedContent_off w _ t ht
  · intro g hg σ
    have ht : wordContent (ref ∘ σ) = ν := (wordContent_permute ref σ).trans href
    have hz := congrFun hg (ref ∘ σ)
    rw [weightedContent_apply w g (ref ∘ σ) ht, activeWord_comp ref href σ] at hz
    exact hz

end EncisoSpinChain
