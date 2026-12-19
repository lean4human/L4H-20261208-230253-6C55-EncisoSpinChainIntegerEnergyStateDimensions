import EncisoCycleFourPoint

open scoped BigOperators

namespace EncisoSpinChain

/-- Each site contributes twice to a cycle with additive pair weights. -/
theorem cycleWeight_additive {N : ℕ} {C : Type*} (g : C → ℂ) (t : Fin N → C) :
    cycleWeight (fun a b => g a + g b) t = 2 * ∑ i, g (t i) := by
  let shift : Equiv.Perm (Fin N) :=
    ⟨nextSite, prevSite, prevSite_nextSite, nextSite_prevSite⟩
  have hshift : (∑ i, g (t (nextSite i))) = ∑ i, g (t i) :=
    Equiv.sum_comp shift (fun i => g (t i))
  rw [cycleWeight, Finset.sum_add_distrib, hshift, two_mul]

/-- Additive pair weights give the same cycle sum after permuting the word. -/
theorem cycleWeight_additive_comp_perm {N : ℕ} {C : Type*}
    (g : C → ℂ) (t : Fin N → C) (σ : Equiv.Perm (Fin N)) :
    cycleWeight (fun a b => g a + g b) (t ∘ σ) =
      cycleWeight (fun a b => g a + g b) t := by
  rw [cycleWeight_additive, cycleWeight_additive]
  exact congrArg (fun s : ℂ => 2 * s) (Equiv.sum_comp σ (fun i => g (t i)))

end EncisoSpinChain
