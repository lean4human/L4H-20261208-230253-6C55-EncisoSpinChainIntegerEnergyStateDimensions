import Mathlib

open scoped BigOperators

namespace EncisoSpinChain

private theorem weighted_sum_swap_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w f : ι → ℂ) {a b : ι} (hab : a ≠ b) :
    (∑ i, w i * f (Equiv.swap a b i)) - (∑ i, w i * f i) =
      (w a - w b) * (f b - f a) := by
  have he (i : ι) :
      w i * f (Equiv.swap a b i) - w i * f i =
        (if i = a then w a * (f b - f a) else 0) +
          (if i = b then w b * (f a - f b) else 0) := by
    by_cases hi : i = a
    · subst i
      simp [hab]
      ring
    by_cases hj : i = b
    · subst i
      simp [hab.symm]
      ring
    simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
  rw [← Finset.sum_sub_distrib]
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- A weighted sum with two unequal site weights detects every
nonconstant color function on the orbit of a surjective word. -/
theorem color_function_constant_of_weighted_permutations_zero
    {ι C : Type*} [Fintype ι] (t : ι → C) (ht : Function.Surjective t) (w : ι → ℂ)
    (hw : ∃ i j, w i ≠ w j) (g : C → ℂ) (hg : ∀ σ : Equiv.Perm ι, ∑ i, w i * g (t (σ i)) = 0) :
    ∀ a b, g a = g b := by
  classical
  intro a b
  by_cases hab : a = b
  · simp [hab]
  obtain ⟨i, j, hwij⟩ := hw
  have hij : i ≠ j := fun h => hwij (congrArg w h)
  obtain ⟨u, hu⟩ := ht a
  obtain ⟨v, hv⟩ := ht b
  have huv : u ≠ v := by
    intro h
    apply hab
    exact hu.symm.trans ((congrArg t h).trans hv)
  have hinj {x y : ι} (hxy : x ≠ y) : Function.Injective (![x, y] : Fin 2 → ι) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (![i, j] : Fin 2 → ι) ![u, v]
    (hinj hij) (hinj huv)
  have hσi : σ i = u := hσ 0
  have hσj : σ j = v := hσ 1
  have he := weighted_sum_swap_sub w (fun x => g (t (σ x))) hij
  change (∑ x, w x * g (t (((Equiv.swap i j).trans σ) x))) -
    (∑ x, w x * g (t (σ x))) =
      (w i - w j) * (g (t (σ j)) - g (t (σ i))) at he
  rw [hg, hg, sub_self, hσj, hσi, hv, hu] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hwij))).symm

/-- If the frozen output vanishes only when its generating color function is
uniform, the dimension drops by exactly one. -/
theorem finrank_range_of_weighted_permutations
    {ι C V : Type*} [Fintype ι] [Fintype C] [Nonempty C] [AddCommGroup V] [Module ℂ V]
    (L : (C → ℂ) →ₗ[ℂ] V) (t : ι → C) (ht : Function.Surjective t) (w : ι → ℂ)
    (hw : ∃ i j, w i ≠ w j)
    (hconstant : ∀ c : ℂ, L (fun _ => c) = 0)
    (heval : ∀ g, L g = 0 → ∀ σ : Equiv.Perm ι, ∑ i, w i * g (t (σ i)) = 0) :
    Module.finrank ℂ (LinearMap.range L) = Fintype.card C - 1 := by
  classical
  let c₀ : C := Classical.choice inferInstance
  let one : C → ℂ := fun _ => 1
  have hk : LinearMap.ker L = ℂ ∙ one := by
    ext g
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hg
      have he := color_function_constant_of_weighted_permutations_zero t ht w hw g (heval g hg)
      refine ⟨g c₀, ?_⟩
      funext c
      simpa [one] using he c₀ c
    · rintro ⟨c, rfl⟩
      rw [show c • one = (fun _ : C => c) by funext i; simp [one]]
      exact hconstant c
  have hone : one ≠ 0 := by
    intro h
    have hz := congrFun h c₀
    norm_num [one] at hz
  have hker : Module.finrank ℂ (LinearMap.ker L) = 1 := by
    rw [hk, finrank_span_singleton hone]
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [hker] at hdim
  simp only [Module.finrank_pi] at hdim
  omega

end EncisoSpinChain
