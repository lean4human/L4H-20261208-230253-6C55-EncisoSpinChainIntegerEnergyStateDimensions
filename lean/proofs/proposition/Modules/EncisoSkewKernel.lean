import Mathlib

open scoped BigOperators

namespace EncisoSpinChain

/-- The antisymmetric part of the site weights in the third state family. -/
def skewSiteKernel {ι : Type*} (z : ι → ℂ) (i j : ι) : ℂ :=
  (z i - z j) * (1 + z i * z j)

theorem skewSiteKernel_swap {ι : Type*} (z : ι → ℂ) (i j : ι) :
    skewSiteKernel z j i = -skewSiteKernel z i j := by
  unfold skewSiteKernel
  ring

theorem skewSiteKernel_triangle {ι : Type*} (z : ι → ℂ) (i j k : ι) :
    skewSiteKernel z i j + skewSiteKernel z j k + skewSiteKernel z k i =
      -(z i - z j) * (z j - z k) * (z k - z i) := by
  unfold skewSiteKernel
  ring

theorem skewSiteKernel_triangle_ne_zero {ι : Type*} (z : ι → ℂ)
    (hz : Function.Injective z) {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    skewSiteKernel z i j + skewSiteKernel z j k + skewSiteKernel z k i ≠ 0 := by
  rw [skewSiteKernel_triangle]
  exact mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hz.ne hij))) (sub_ne_zero.mpr (hz.ne hjk)))
    (sub_ne_zero.mpr (hz.ne hki))

theorem skewSiteKernel_sum_right {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hfirst : ∑ j, z j = 0) (hsecond : ∑ j, z j ^ 2 = (Fintype.card ι : ℂ)) (i : ι) :
    ∑ j, skewSiteKernel z i j = 0 := by
  calc
    _ = ∑ j, ((z i - z j) + (z i ^ 2 * z j - z i * z j ^ 2)) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold skewSiteKernel
      ring
    _ = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hfirst, hsecond, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring

theorem thirdWeight_sub_swap {ι : Type*} (z : ι → ℂ) (i j : ι) :
    (z i * z j * (z i - z j) + 2 * z i) - (z j * z i * (z j - z i) + 2 * z j) =
      2 * skewSiteKernel z i j := by
  unfold skewSiteKernel
  ring

end EncisoSpinChain
