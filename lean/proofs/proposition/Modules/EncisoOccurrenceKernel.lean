import Mathlib

namespace EncisoSpinChain

/-- A symmetric weight on distinct occurrences with the four-point relation
is the sum of two functions of a single occurrence. -/
theorem offDiagonal_additive_of_four_point {ι : Type*}
    (h : ι → ι → ℂ) (hsymm : ∀ i j, h i j = h j i)
    (ha : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      h i j + h k l = h i k + h j l)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g : ι → ℂ, ∀ i j, i ≠ j → h i j = g i + g j := by
  classical
  let ga := (h a b + h a c - h b c) / 2
  let gb := (h a b + h b c - h a c) / 2
  let g (i : ι) := if i = a then ga else if i = b then gb else h i a - ga
  have hga : g a = ga := ite_eq_left rfl
  have hgb : g b = gb := by simp [g, hab.symm]
  have hf (i : ι) (hia : i ≠ a) (hib : i ≠ b) : g i = h i a - ga := by
    simp [g, hia, hib]
  have hab' : h a b = ga + gb := by dsimp [ga, gb]; ring
  have hfromA (i : ι) (hia : i ≠ a) : h a i = g a + g i := by
    by_cases hib : i = b
    · subst i
      rwa [hga, hgb]
    · rw [hsymm a i, hga, hf i hia hib]
      ring
  have hfromB (i : ι) (hib : i ≠ b) : h b i = g b + g i := by
    by_cases hia : i = a
    · subst i
      rw [hsymm b a, hga, hgb, add_comm]
      exact hab'
    · have hdiff : h i a + h b c = h i b + h a c := by
        by_cases hic : i = c
        · subst i
          rw [hsymm c a, hsymm c b, add_comm]
        · exact ha i a b c hia hib hic hab hac hbc
      rw [hsymm b i, hgb, hf i hia hib]
      dsimp [ga, gb]
      linear_combination -hdiff
  refine ⟨g, fun i j hij => ?_⟩
  by_cases hia : i = a
  · subst i
    exact hfromA j hij.symm
  by_cases hib : i = b
  · subst i
    exact hfromB j hij.symm
  by_cases hja : j = a
  · subst j
    rw [hsymm i a, hfromA i hia, add_comm]
  by_cases hjb : j = b
  · subst j
    rw [hsymm i b, hfromB i hib, add_comm]
  have he := ha i j a b hij hia hib hja hjb hab
  rw [hsymm i a, hfromA i hia, hsymm j b, hfromB j hjb, hab', ← hga, ← hgb] at he
  linear_combination he

/-- Additive potentials of two occurrences of the same color agree,
provided there is a third occurrence for comparison. -/
theorem additivePotential_eq_of_same_color {ι C : Type*}
    (t : ι → C) (h : C → C → ℂ) (g : ι → ℂ)
    (hg : ∀ i j, i ≠ j → h (t i) (t j) = g i + g j)
    {i j z : ι} (hij : t i = t j) (hiz : i ≠ z) (hjz : j ≠ z) :
    g i = g j := by
  have hi := hg i z hiz
  have hj := hg j z hjz
  rw [hij] at hi
  exact add_right_cancel (hi.symm.trans hj)

end EncisoSpinChain
