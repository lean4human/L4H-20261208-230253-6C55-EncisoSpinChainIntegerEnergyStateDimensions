import EncisoSkewColor

open scoped BigOperators

namespace EncisoSpinChain

variable {ι C V : Type*} [LinearOrder C]

/-- Strictly ordered pairs of colors different from the distinguished color. -/
abbrev AnchoredColorPair (anchor : C) :=
  {p : C × C // p.1 ≠ anchor ∧ p.2 ≠ anchor ∧ p.1 < p.2}

theorem card_anchoredColorPair [Fintype C] (anchor : C) :
    Fintype.card (AnchoredColorPair anchor) = (Fintype.card C - 1).choose 2 := by
  let s := (Finset.univ : Finset C).erase anchor
  have h : (Finset.univ.filter fun p : C × C =>
      p.1 ≠ anchor ∧ p.2 ≠ anchor ∧ p.1 < p.2) =
      (s ×ˢ s).filter (fun p => p.1 < p.2) := by
    ext p
    simp [s, and_assoc]
  rw [Fintype.card_subtype, h, Finset.card_product_filter_lt]
  simp [s]

/-- Complete the upper-triangular coordinates to a skew function, with
every entry at the distinguished color set to zero. -/
def anchoredSkew {anchor : C} (c : AnchoredColorPair anchor → ℂ) (a b : C) : ℂ :=
  if ha : a ≠ anchor then
    if hb : b ≠ anchor then
      if h : a < b then c ⟨(a, b), ha, hb, h⟩
      else if h' : b < a then -c ⟨(b, a), hb, ha, h'⟩ else 0
    else 0
  else 0

@[simp] theorem anchoredSkew_left_anchor {anchor : C} (c : AnchoredColorPair anchor → ℂ)
    (a : C) : anchoredSkew c anchor a = 0 := by simp [anchoredSkew]

@[simp] theorem anchoredSkew_right_anchor {anchor : C} (c : AnchoredColorPair anchor → ℂ)
    (a : C) : anchoredSkew c a anchor = 0 := by by_cases h : a = anchor <;> simp [anchoredSkew, h]

theorem anchoredSkew_swap {anchor : C} (c : AnchoredColorPair anchor → ℂ) (a b : C) :
    anchoredSkew c b a = -anchoredSkew c a b := by
  by_cases ha : a = anchor
  · simp [ha]
  by_cases hb : b = anchor
  · simp [hb]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [anchoredSkew, h, h.asymm, ha, hb]
  · simp [anchoredSkew, ha]
  · simp [anchoredSkew, h, h.asymm, ha, hb]

theorem anchoredSkew_apply_pair {anchor : C} (c : AnchoredColorPair anchor → ℂ)
    (p : AnchoredColorPair anchor) : anchoredSkew c p.val.1 p.val.2 = c p := by
  simp [anchoredSkew, p.property.1, p.property.2.1, p.property.2.2]

def anchoredSkewLinear (anchor : C) : (AnchoredColorPair anchor → ℂ) →ₗ[ℂ] (C → C → ℂ) where
  toFun := anchoredSkew
  map_add' c d := by
    funext a b
    by_cases ha : a = anchor
    · simp [ha]
    by_cases hb : b = anchor
    · simp [hb]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [anchoredSkew, ha, hb, h]
    · simp [anchoredSkew, ha]
    · simp [anchoredSkew, ha, hb, h, h.asymm]
      ring
  map_smul' r c := by
    funext a b
    by_cases ha : a = anchor
    · simp [ha]
    by_cases hb : b = anchor
    · simp [hb]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [anchoredSkew, ha, hb, h]
    · simp [anchoredSkew, ha]
    · simp [anchoredSkew, ha, hb, h, h.asymm]

/-- An arbitrary skew function has the same contraction as its coordinates
away from the distinguished color after subtracting a gradient. -/
theorem skew_eq_anchored_add_gradient {Q : C → C → ℂ}
    (hQ : ∀ a b, Q b a = -Q a b) (anchor : C) :
    ∃ c : AnchoredColorPair anchor → ℂ, Q = anchoredSkew c + colorGradient (fun a => Q a anchor) := by
  let R (a b : C) := Q a b - (Q a anchor - Q b anchor)
  have hself (a : C) : Q a a = 0 := by
    linear_combination (1 / 2 : ℂ) * hQ a a
  have hRleft (a : C) : R anchor a = 0 := by
    dsimp [R]
    rw [hself anchor, hQ a anchor]
    ring
  have hRright (a : C) : R a anchor = 0 := by simp [R, hself anchor]
  have hRskew (a b : C) : R b a = -R a b := by
    dsimp [R]
    rw [hQ a b]
    ring
  let c (p : AnchoredColorPair anchor) := R p.val.1 p.val.2
  refine ⟨c, ?_⟩
  have hR (a b : C) : anchoredSkew c a b = R a b := by
    by_cases ha : a = anchor
    · simp [ha, hRleft]
    by_cases hb : b = anchor
    · simp [hb, hRright]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [anchoredSkew, c, ha, hb, h]
    · simp [anchoredSkew, ha, R, hself]
    · simpa [anchoredSkew, c, ha, hb, h, h.asymm] using (congrArg Neg.neg (hRskew a b))
  funext a b
  simp only [Pi.add_apply, hR, R, colorGradient]
  ring

private theorem injective_three {x y z : ι} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    Function.Injective (![x, y, z] : Fin 3 → ι) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Testing all permutations of one surjective color word detects every
coordinate away from the distinguished color. -/
theorem anchoredCoefficients_eq_zero [Fintype ι] [DecidableEq ι]
    {K : ι → ι → ℂ} (hK : ∀ i j, K j i = -K i j)
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (htriangle : K i j + K j k + K k i ≠ 0)
    (t : ι → C) (ht : Function.Surjective t)
    {anchor : C} (c : AnchoredColorPair anchor → ℂ)
    (hzero : ∀ σ : Equiv.Perm ι, skewColorState K (anchoredSkew c) (t ∘ σ) = 0) :
    c = 0 := by
  funext p
  obtain ⟨u, hu⟩ := ht p.val.1
  obtain ⟨v, hv⟩ := ht p.val.2
  obtain ⟨w, hw⟩ := ht anchor
  have huv : u ≠ v := by
    intro h
    exact p.property.2.2.ne (hu.symm.trans ((congrArg t h).trans hv))
  have hvw : v ≠ w := by
    intro h
    exact p.property.2.1 (hv.symm.trans ((congrArg t h).trans hw))
  have hwu : w ≠ u := by
    intro h
    exact p.property.1 (hu.symm.trans ((congrArg t h.symm).trans hw))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (![i, j, k] : Fin 3 → ι) ![u, v, w]
    (injective_three hij hjk hki) (injective_three huv hvw hwu)
  have hσi : σ i = u := hσ 0
  have hσj : σ j = v := hσ 1
  have hσk : σ k = w := hσ 2
  have h := colorTriangle_eq_zero_of_skewColorState hK (anchoredSkew_swap c) hij hjk hki
    htriangle (t ∘ σ) (fun π => hzero (π.trans σ))
  simpa only [Function.comp_apply, hσi, hσj, hσk, hu, hv, hw, colorTriangle,
    anchoredSkew_right_anchor, anchoredSkew_left_anchor, add_zero, anchoredSkew_apply_pair,
    Pi.zero_apply] using h

theorem finrank_range_anchoredCoefficients [Fintype ι] [DecidableEq ι] [Fintype C]
    [AddCommGroup V] [Module ℂ V]
    {K : ι → ι → ℂ} (hK : ∀ i j, K j i = -K i j)
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (htriangle : K i j + K j k + K k i ≠ 0)
    (t : ι → C) (ht : Function.Surjective t) (anchor : C)
    (L : (AnchoredColorPair anchor → ℂ) →ₗ[ℂ] V)
    (heval : ∀ c, L c = 0 →
      ∀ σ : Equiv.Perm ι, skewColorState K (anchoredSkew c) (t ∘ σ) = 0) :
    Module.finrank ℂ (LinearMap.range L) = (Fintype.card C - 1).choose 2 := by
  have hinj : Function.Injective L := (LinearMap.ker_eq_bot).mp
    (LinearMap.ker_eq_bot'.mpr fun c hc =>
      anchoredCoefficients_eq_zero hK hij hjk hki htriangle t ht c (heval c hc))
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, card_anchoredColorPair]

end EncisoSpinChain
