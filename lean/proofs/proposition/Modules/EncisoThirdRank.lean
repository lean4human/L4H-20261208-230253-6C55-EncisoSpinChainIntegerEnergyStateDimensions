import EncisoActiveColors
import EncisoSkewRank
import EncisoSiteMoments
import EncisoPairSymmetry

open scoped BigOperators

namespace EncisoSpinChain

variable {N n : ℕ}

private def thirdWeight (z : Fin N → ℂ) (i j : Fin N) : ℂ :=
  z i * z j * (z i - z j) + 2 * z i

private theorem third_weight_sum {C : Type*} (z : Fin N → ℂ) (Q : C → C → ℂ)
    (hQ : ∀ a b, Q b a = -Q a b) (t : Fin N → C) :
    (∑ i, ∑ j, if i = j then 0 else thirdWeight z i j * Q (t i) (t j)) =
      skewColorState (skewSiteKernel z) Q t := by
  have hdiag (a : C) : Q a a = 0 := by
    linear_combination (1 / 2 : ℂ) * hQ a a
  have hdrop (i j : Fin N) :
      (if i = j then 0 else thirdWeight z i j * Q (t i) (t j)) =
        thirdWeight z i j * Q (t i) (t j) := by
    by_cases h : i = j
    · subst j
      simp [hdiag]
    · simp [h]
  simp only [hdrop]
  have hrev : (∑ i, ∑ j, thirdWeight z i j * Q (t i) (t j)) =
      ∑ i, ∑ j, -(thirdWeight z j i * Q (t i) (t j)) := by
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hQ (t i) (t j), mul_neg]
  have hdouble : 2 * (∑ i, ∑ j, thirdWeight z i j * Q (t i) (t j)) =
      2 * skewColorState (skewSiteKernel z) Q t := by
    calc
      _ = (∑ i, ∑ j, thirdWeight z i j * Q (t i) (t j)) +
          (∑ i, ∑ j, -(thirdWeight z j i * Q (t i) (t j))) := by
        rw [← hrev, two_mul]
      _ = _ := by
        simp only [← Finset.sum_add_distrib, skewColorState, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [← sub_eq_add_neg, ← sub_mul, thirdWeight, thirdWeight,
          thirdWeight_sub_swap]
        ring
  have hn : (2 : ℂ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ hn hdouble

private noncomputable def contentSkewLinear (ν : Fin n → ℕ) (K : Fin N → Fin N → ℂ) :
    (ActiveColor ν → ActiveColor ν → ℂ) →ₗ[ℂ] SpinState N n := by
  classical
  exact {
    toFun := fun Q t => if ht : wordContent t = ν then skewColorState K Q (activeWord t ht) else 0
    map_add' := by
      intro Q R
      funext t
      by_cases ht : wordContent t = ν
      · simp [ht, skewColorState, mul_add, Finset.sum_add_distrib]
      · simp [ht]
    map_smul' := by
      intro c Q
      funext t
      by_cases ht : wordContent t = ν
      · simp only [dite_eq_left ht, RingHom.id_apply, Pi.smul_apply, skewColorState,
          smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      · simp [ht] }

private theorem contentSkew_on (ν : Fin n → ℕ) (K : Fin N → Fin N → ℂ)
    (Q : ActiveColor ν → ActiveColor ν → ℂ) (t : SpinWord N n) (ht : wordContent t = ν) :
    contentSkewLinear ν K Q t = skewColorState K Q (activeWord t ht) := by
  classical
  simp [contentSkewLinear, ht]

private theorem contentSkew_off (ν : Fin n → ℕ) (K : Fin N → Fin N → ℂ)
    (Q : ActiveColor ν → ActiveColor ν → ℂ) (t : SpinWord N n) (ht : wordContent t ≠ ν) :
    contentSkewLinear ν K Q t = 0 := by
  classical
  simp [contentSkewLinear, ht]

private theorem contentSkew_gradient (ν : Fin n → ℕ) {K : Fin N → Fin N → ℂ}
    (hK : ∀ i j, K j i = -K i j) (hrows : ∀ i, ∑ j, K i j = 0) (f : ActiveColor ν → ℂ) :
    contentSkewLinear ν K (colorGradient f) = 0 := by
  funext t
  by_cases ht : wordContent t = ν
  · rw [contentSkew_on ν K _ t ht, skewColorState_gradient hK hrows]
    rfl
  · exact contentSkew_off ν K _ t ht

private def extendColorPair {ν : Fin n → ℕ} (Q : ActiveColor ν → ActiveColor ν → ℂ)
    (a b : Fin n) : ℂ :=
  if ha : ν a ≠ 0 then
    if hb : ν b ≠ 0 then Q ⟨a, ha⟩ ⟨b, hb⟩ else 0
  else 0

private theorem extendColorPair_at {ν : Fin n → ℕ} (Q : ActiveColor ν → ActiveColor ν → ℂ)
    (a b : ActiveColor ν) : extendColorPair Q a.val b.val = Q a b := by
  simp [extendColorPair, a.property, b.property]

private theorem extendColorPair_skew {ν : Fin n → ℕ} {Q : ActiveColor ν → ActiveColor ν → ℂ}
    (hQ : ∀ a b, Q b a = -Q a b) (a b : Fin n) :
    extendColorPair Q b a = -extendColorPair Q a b := by
  by_cases ha : ν a = 0 <;> by_cases hb : ν b = 0
  · simp [extendColorPair, ha, hb]
  · simp [extendColorPair, ha, hb]
  · simp [extendColorPair, ha, hb]
  · simpa only [extendColorPair, dite_eq_left ha, dite_eq_left hb] using
      hQ ⟨a, ha⟩ ⟨b, hb⟩

private theorem symmetrize_third_pairInput (ν : Fin n → ℕ) (first second : Fin N)
    (hne : first ≠ second) (z : Fin N → ℂ) {Q : ActiveColor ν → ActiveColor ν → ℂ}
    (hQ : ∀ a b, Q b a = -Q a b) :
    symmetrize first second (thirdWeight z) (pairInput ν first second (extendColorPair Q)) =
      ((N.factorial : ℂ)⁻¹ * pairCount first second first second) •
        contentSkewLinear ν (skewSiteKernel z) Q := by
  funext t
  by_cases ht : wordContent t = ν
  · rw [symmetrize_pairInput ν first second hne _ _ t ht,
      third_weight_sum z _ (extendColorPair_skew hQ), Pi.smul_apply,
      contentSkew_on ν _ _ t ht, smul_eq_mul]
    congr 1
    unfold skewColorState
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (skewSiteKernel z i j * ·)
      (extendColorPair_at Q (activeWord t ht i) (activeWord t ht j))
  · rw [symmetrize_offContent _ _ _ (pairInput_hasContent ν first second (extendColorPair Q)) t ht,
      Pi.smul_apply, contentSkew_off ν _ _ t ht, smul_zero]

private theorem pairInput_antisymm {ν : Fin n → ℕ} (first second : Fin N)
    {Q : ActiveColor ν → ActiveColor ν → ℂ} (hQ : ∀ a b, Q b a = -Q a b)
    (t : SpinWord N n) :
    pairInput ν first second (extendColorPair Q) (t ∘ Equiv.swap first second) =
      -pairInput ν first second (extendColorPair Q) t := by
  rw [pairInput_swap]
  classical
  by_cases ht : wordContent t = ν
  · simpa only [pairInput, ite_eq_left ht] using extendColorPair_skew hQ (t first) (t second)
  · simp [pairInput, ht]


private theorem symmetrize_third_antisymm (ν : Fin n → ℕ) (first second : Fin N)
    (hne : first ≠ second) (z : Fin N → ℂ) (ref : SpinWord N n)
    (href : wordContent ref = ν) {v : SpinState N n} (hsupp : HasContent ν v)
    (hv : ∀ t, v (t ∘ Equiv.swap first second) = -v t) :
    symmetrize first second (thirdWeight z) v =
      (N.factorial : ℂ)⁻¹ • contentSkewLinear ν (skewSiteKernel z)
        (fun a b => colorSlice first second v ref a.val b.val) := by
  have hQ (a b : Fin n) :
      colorSlice first second v ref b a = -colorSlice first second v ref a b := by
    simpa only [neg_one_mul] using colorSlice_swap_relation first second v (-1)
      (fun t => by simpa only [neg_one_mul] using hv t) ref a b
  funext t
  by_cases ht : wordContent t = ν
  · rw [symmetrize_eq_colorSlice first second hne _ v ref t (href.trans ht.symm),
      third_weight_sum z _ hQ, Pi.smul_apply, contentSkew_on ν _ _ t ht, smul_eq_mul]
    rfl
  · rw [symmetrize_offContent _ _ _ hsupp t ht, Pi.smul_apply,
      contentSkew_off ν _ _ t ht, smul_zero]

private theorem third_span_eq_range (ν : Fin n → ℕ) (first second : Fin N)
    (hne : first ≠ second) (z : Fin N → ℂ)
    (hrows : ∀ i, ∑ j, skewSiteKernel z i j = 0)
    (ref : SpinWord N n) (href : wordContent ref = ν)
    (hp : 3 ≤ (Finset.univ.filter fun a => ν a ≠ 0).card) (anchor : ActiveColor ν) :
    stateSpan first second ν
        (fun v => 3 ≤ (Finset.univ.filter fun a => ν a ≠ 0).card ∧
          ∀ t, v (t ∘ Equiv.swap first second) = -v t) (thirdWeight z) =
      LinearMap.range ((contentSkewLinear ν (skewSiteKernel z)).comp (anchoredSkewLinear anchor)) := by
  classical
  let L := (contentSkewLinear ν (skewSiteKernel z)).comp (anchoredSkewLinear anchor)
  change Submodule.span ℂ {w | ∃ v, HasContent ν v ∧
      (3 ≤ (Finset.univ.filter fun a => ν a ≠ 0).card ∧
        ∀ t, v (t ∘ Equiv.swap first second) = -v t) ∧
      w = symmetrize first second (thirdWeight z) v} = LinearMap.range L
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨v, hsupp, ⟨_, hv⟩, rfl⟩
    let Q (a b : ActiveColor ν) := colorSlice first second v ref a.val b.val
    have hQ (a b : ActiveColor ν) : Q b a = -Q a b := by
      simpa only [Q, neg_one_mul] using colorSlice_swap_relation first second v (-1)
        (fun t => by simpa only [neg_one_mul] using hv t) ref a.val b.val
    obtain ⟨c, hc⟩ := skew_eq_anchored_add_gradient hQ anchor
    have hg := symmetrize_third_antisymm ν first second hne z ref href hsupp hv
    change symmetrize first second (thirdWeight z) v =
      (N.factorial : ℂ)⁻¹ • contentSkewLinear ν (skewSiteKernel z) Q at hg
    rw [hc, map_add, contentSkew_gradient ν (skewSiteKernel_swap z) hrows, add_zero] at hg
    rw [hg]
    exact Submodule.smul_mem (LinearMap.range L) _ ⟨c, rfl⟩
  · rintro w ⟨c, rfl⟩
    let Q : ActiveColor ν → ActiveColor ν → ℂ := anchoredSkew c
    let v := pairInput ν first second (extendColorPair Q)
    let scale := (N.factorial : ℂ)⁻¹ * pairCount first second first second
    have hscale : scale ≠ 0 := mul_ne_zero
      (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero N))
      (pairCount_at_first_second_ne first second)
    have hg : symmetrize first second (thirdWeight z) v = scale • L c :=
      symmetrize_third_pairInput ν first second hne z (anchoredSkew_swap c)
    have hv : symmetrize first second (thirdWeight z) v ∈ Submodule.span ℂ
        {w | ∃ v, HasContent ν v ∧
          (3 ≤ (Finset.univ.filter fun a => ν a ≠ 0).card ∧
            ∀ t, v (t ∘ Equiv.swap first second) = -v t) ∧
          w = symmetrize first second (thirdWeight z) v} :=
      Submodule.subset_span ⟨v, pairInput_hasContent ν first second (extendColorPair Q),
        ⟨hp, pairInput_antisymm first second (anchoredSkew_swap c)⟩, rfl⟩
    rw [hg] at hv
    simpa only [smul_smul, inv_mul_cancel₀ hscale, one_smul] using
      (Submodule.smul_mem _ scale⁻¹ hv)

/-- Exact dimension of the third family in the frozen spin-chain target. -/
theorem thirdStateRank (hN : 3 ≤ N) (first second : Fin N) (hne : first ≠ second)
    (ξ : Fin N → ℝ) (hξ : Sites ξ) (ν : Fin n → ℕ) (hν : ∑ a, ν a = N) :
    Module.finrank ℂ (stateSpan first second ν
        (fun v => 3 ≤ (Finset.univ.filter fun a => ν a ≠ 0).card ∧
          ∀ t, v (t ∘ Equiv.swap first second) = -v t)
        (fun i j => (ξ i : ℂ) * (ξ j : ℂ) * ((ξ i : ℂ) - (ξ j : ℂ)) + 2 * (ξ i : ℂ))) =
      ((Finset.univ.filter fun a => ν a ≠ 0).card - 1).choose 2 := by
  classical
  let z (i : Fin N) : ℂ := ξ i
  change Module.finrank ℂ (stateSpan first second ν _ (thirdWeight z)) = _
  by_cases hp : 3 ≤ (Finset.univ.filter fun a => ν a ≠ 0).card
  · obtain ⟨ref, href⟩ := exists_wordContent_eq ν hν
    let t := activeWord ref href
    let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨1, by omega⟩
    let k : Fin N := ⟨2, by omega⟩
    have hij : i ≠ j := by
      intro h
      have he := congrArg Fin.val h
      norm_num [i, j] at he
    have hjk : j ≠ k := by
      intro h
      have he := congrArg Fin.val h
      norm_num [j, k] at he
    have hki : k ≠ i := by
      intro h
      have he := congrArg Fin.val h
      norm_num [k, i] at he
    have hfirst : ∑ x, z x = 0 := by
      dsimp [z]
      exact_mod_cast sites_sum_zero (by omega) hξ
    have hsecond : ∑ x, z x ^ 2 = (Fintype.card (Fin N) : ℂ) := by
      rw [Fintype.card_fin]
      dsimp [z]
      exact_mod_cast sites_sum_sq (by omega) hξ
    have hz : Function.Injective z := fun a b hab => hξ.1.injective (Complex.ofReal_injective hab)
    have htri := skewSiteKernel_triangle_ne_zero z hz hij hjk hki
    let anchor := t i
    rw [third_span_eq_range ν first second hne z (skewSiteKernel_sum_right z hfirst hsecond)
      ref href hp anchor, ← card_activeColor ν]
    apply finrank_range_anchoredCoefficients (skewSiteKernel_swap z) hij hjk hki htri
      t (activeWord_surjective ref href) anchor
    intro c hc σ
    have hcontent := (wordContent_permute ref σ).trans href
    have h := congrFun hc (ref ∘ σ)
    change contentSkewLinear ν (skewSiteKernel z) (anchoredSkew c) (ref ∘ σ) = 0 at h
    rwa [contentSkew_on ν _ _ _ hcontent, activeWord_comp] at h
  · have hbot : stateSpan first second ν
        (fun v => 3 ≤ (Finset.univ.filter fun a => ν a ≠ 0).card ∧
          ∀ t, v (t ∘ Equiv.swap first second) = -v t) (thirdWeight z) = ⊥ := by
      apply le_bot_iff.mp
      apply Submodule.span_le.mpr
      rintro w ⟨v, _, ⟨hp', _⟩, _⟩
      exact (hp hp').elim
    rw [hbot, finrank_bot, Nat.choose_eq_zero_of_lt (by omega)]

end EncisoSpinChain
