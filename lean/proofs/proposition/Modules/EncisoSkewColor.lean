import EncisoSkewKernel

open scoped BigOperators

namespace EncisoSpinChain

variable {ι C : Type*}

/-- Pairwise contraction between skew weights on sites and on colors. -/
def skewColorState [Fintype ι] (K : ι → ι → ℂ) (Q : C → C → ℂ) (t : ι → C) : ℂ :=
  ∑ i, ∑ j, K i j * Q (t i) (t j)

def colorGradient (f : C → ℂ) (a b : C) : ℂ := f a - f b

def colorTriangle (Q : C → C → ℂ) (a b c : C) : ℂ := Q a b + Q b c + Q c a

theorem skewColorState_gradient [Fintype ι] {K : ι → ι → ℂ}
    (hskew : ∀ i j, K j i = -K i j) (hsum : ∀ i, ∑ j, K i j = 0)
    (f : C → ℂ) (t : ι → C) :
    skewColorState K (colorGradient f) t = 0 := by
  have hcol (j : ι) : ∑ i, K i j = 0 := by
    simp only [hskew j _, Finset.sum_neg_distrib, hsum, neg_zero]
  have hfirst : ∑ i, ∑ j, K i j * f (t i) = 0 := by
    simp [← Finset.sum_mul, hsum]
  have hsecond : ∑ i, ∑ j, K i j * f (t j) = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hcol]
  simp only [skewColorState, colorGradient, mul_sub, Finset.sum_sub_distrib, hfirst, hsecond, sub_self]

private theorem self_eq_zero {Q : C → C → ℂ} (hQ : ∀ a b, Q b a = -Q a b) (a : C) :
    Q a a = 0 := by
  linear_combination (1 / 2 : ℂ) * hQ a a

theorem isGradient_iff_anchored_triangle {Q : C → C → ℂ}
    (hQ : ∀ a b, Q b a = -Q a b) (anchor : C) :
    (∃ f, Q = colorGradient f) ↔ ∀ a b, colorTriangle Q a b anchor = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ a b
    unfold colorTriangle colorGradient
    ring
  · intro h
    refine ⟨fun a => Q a anchor, ?_⟩
    funext a b
    have ht := h a b
    rw [colorTriangle, hQ a anchor] at ht
    unfold colorGradient
    linear_combination ht

private def paint [DecidableEq ι] (t : ι → C) (i j k : ι) (a b c : C) (u : ι) : C :=
  if u = i then a else if u = j then b else if u = k then c else t u

private def alternate (f : C → C → C → ℂ) (a b c : C) : ℂ :=
  f a b c + f b c a + f c a b - f a c b - f c b a - f b a c

private def signedPairs [DecidableEq ι] (i j k u v : ι) : ℂ :=
  (if u = i ∧ v = j then 1 else 0) +
  (if u = j ∧ v = k then 1 else 0) +
  (if u = k ∧ v = i then 1 else 0) -
  (if u = j ∧ v = i then 1 else 0) -
  (if u = k ∧ v = j then 1 else 0) -
  (if u = i ∧ v = k then 1 else 0)

private theorem alternate_pair [DecidableEq ι] (t : ι → C)
    (Q : C → C → ℂ) (hQ : ∀ a b, Q b a = -Q a b)
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (u v : ι) (a b c : C) :
    alternate (fun x y z => Q (paint t i j k x y z u) (paint t i j k x y z v)) a b c =
      2 * signedPairs i j k u v * colorTriangle Q a b c := by
  have alternatives (x : ι) : x = i ∨ x = j ∨ x = k ∨ (x ≠ i ∧ x ≠ j ∧ x ≠ k) := by tauto
  have hdiag := self_eq_zero hQ
  have hab := hQ a b
  have hbc := hQ b c
  have hca := hQ c a
  clear hQ
  rcases alternatives u with rfl | rfl | rfl | ⟨hui, huj, huk⟩ <;>
    rcases alternatives v with rfl | rfl | rfl | ⟨hvi, hvj, hvk⟩ <;>
    simp only [alternate, paint, signedPairs, colorTriangle, hij.symm, hjk.symm,
      hki.symm, *, ite_true, ite_false, and_true, and_false] <;> ring

private theorem sum_signedPairs [Fintype ι] [DecidableEq ι] {K : ι → ι → ℂ}
    (hK : ∀ i j, K j i = -K i j) (i j k : ι) :
    (∑ u, ∑ v, K u v * signedPairs i j k u v) = 2 * (K i j + K j k + K k i) := by
  have hsingle (a b : ι) :
      (∑ u, ∑ v, if u = a then (if v = b then K u v else 0) else 0) = K a b := by
    calc
      _ = ∑ u, if u = a then K u b else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : u = a <;> simp [hu]
      _ = _ := by simp
  simp only [signedPairs, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, ite_and, hsingle, hK i j, hK j k, hK k i]
  ring

private theorem alternating_painted_states [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℂ) (Q : C → C → ℂ) (t : ι → C)
    (hK : ∀ i j, K j i = -K i j) (hQ : ∀ a b, Q b a = -Q a b)
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (a b c : C) :
    alternate (fun x y z => skewColorState K Q (paint t i j k x y z)) a b c =
      4 * (K i j + K j k + K k i) * colorTriangle Q a b c := by
  calc
    _ = ∑ u, ∑ v, K u v *
        alternate (fun x y z => Q (paint t i j k x y z u) (paint t i j k x y z v)) a b c := by
      simp only [alternate, skewColorState, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    _ = (∑ u, ∑ v, K u v * signedPairs i j k u v) * (2 * colorTriangle Q a b c) := by
      simp only [alternate_pair t Q hQ hij hjk hki, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by rw [sum_signedPairs hK]; ring

private theorem paint_eq_comp [DecidableEq ι] (t : ι → C) {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (σ : Equiv.Perm ι)
    (hσ : ∀ u, u ≠ i → u ≠ j → u ≠ k → σ u = u) :
    paint t i j k (t (σ i)) (t (σ j)) (t (σ k)) = t ∘ σ := by
  funext u
  by_cases hi : u = i
  · subst u
    simp [paint]
  by_cases hj : u = j
  · subst u
    simp [paint, hij.symm]
  by_cases hk : u = k
  · subst u
    simp [paint, hki, hjk.symm]
  simp [paint, hi, hj, hk, hσ u hi hj hk]

/-- If the color contraction vanishes throughout a permutation-invariant class,
any three colors that can occur on these sites have zero triangle sum. -/
theorem colorTriangle_eq_zero_of_skewColorState [Fintype ι] [DecidableEq ι]
    {K : ι → ι → ℂ} {Q : C → C → ℂ}
    (hK : ∀ i j, K j i = -K i j) (hQ : ∀ a b, Q b a = -Q a b)
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (htriangle : K i j + K j k + K k i ≠ 0) (t : ι → C)
    (hzero : ∀ σ : Equiv.Perm ι, skewColorState K Q (t ∘ σ) = 0) :
    colorTriangle Q (t i) (t j) (t k) = 0 := by
  have hpaint (σ : Equiv.Perm ι)
      (hσ : ∀ u, u ≠ i → u ≠ j → u ≠ k → σ u = u) :
      skewColorState K Q (paint t i j k (t (σ i)) (t (σ j)) (t (σ k))) = 0 := by
    rw [paint_eq_comp _ hij hjk hki σ hσ]
    exact hzero σ
  have hid := hpaint (Equiv.refl ι) (fun _ _ _ _ => rfl)
  simp only [Equiv.refl_apply] at hid
  have hsij := hpaint (Equiv.swap i j) (fun u hi hj _ => Equiv.swap_apply_of_ne_of_ne hi hj)
  have hsik := hpaint (Equiv.swap i k) (fun u hi _ hk => Equiv.swap_apply_of_ne_of_ne hi hk)
  have hsjk := hpaint (Equiv.swap j k) (fun u _ hj hk => Equiv.swap_apply_of_ne_of_ne hj hk)
  simp [Equiv.swap_apply_of_ne_of_ne, hij, hij.symm, hjk, hjk.symm, hki, hki.symm] at hsij hsik hsjk
  have hcijk := hpaint ((Equiv.swap i j).trans (Equiv.swap i k)) (by
    intro u hi hj hk
    simp [Equiv.swap_apply_of_ne_of_ne, hi, hj, hk])
  have hcikj := hpaint ((Equiv.swap i k).trans (Equiv.swap i j)) (by
    intro u hi hj hk
    simp [Equiv.swap_apply_of_ne_of_ne, hi, hj, hk])
  simp [Equiv.swap_apply_of_ne_of_ne, hij.symm, hjk, hjk.symm, hki] at hcijk hcikj
  have h := alternating_painted_states K Q t hK hQ hij hjk hki (t i) (t j) (t k)
  rw [alternate, hid, hsij, hsik, hsjk, hcijk, hcikj] at h
  simp only [zero_add, sub_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (by norm_num) htriangle)

end EncisoSpinChain
