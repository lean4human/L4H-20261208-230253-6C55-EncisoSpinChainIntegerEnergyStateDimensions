import EncisoSiteMoments

open scoped BigOperators

namespace EncisoSpinChain

/-- Sum a symmetric pair weight on the edges of the cyclically ordered word. -/
noncomputable def cycleWeight {N : ℕ} {C : Type*} (w : C → C → ℂ) (t : Fin N → C) : ℂ :=
  ∑ i, w (t i) (t (nextSite i))

private theorem cycleWeight_swap_middle {N : ℕ} (hN : 4 ≤ N)
    {C : Type*} (w : C → C → ℂ) (hw : ∀ a b, w a b = w b a) (t : Fin N → C) :
    let p := Fin.castLE hN
    cycleWeight w (t ∘ Equiv.swap (p 1) (p 2)) - cycleWeight w t =
      (w (t (p 0)) (t (p 2)) - w (t (p 0)) (t (p 1))) +
      (w (t (p 1)) (t (p 3)) - w (t (p 2)) (t (p 3))) := by
  classical
  let p := Fin.castLE hN
  have hp : Function.Injective p := Fin.castLE_injective hN
  have h01 : p 0 ≠ p 1 := hp.ne (by decide)
  have h02 : p 0 ≠ p 2 := hp.ne (by decide)
  have h12 : p 1 ≠ p 2 := hp.ne (by decide)
  have h31 : p 3 ≠ p 1 := hp.ne (by decide)
  have h32 : p 3 ≠ p 2 := hp.ne (by decide)
  have hn01 : nextSite (p 0) = p 1 := by
    apply Fin.ext
    change 1 % N = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hn12 : nextSite (p 1) = p 2 := by
    apply Fin.ext
    change 2 % N = 2
    exact Nat.mod_eq_of_lt (by omega)
  have hn23 : nextSite (p 2) = p 3 := by
    apply Fin.ext
    change 3 % N = 3
    exact Nat.mod_eq_of_lt (by omega)
  let changeLeft := w (t (p 0)) (t (p 2)) - w (t (p 0)) (t (p 1))
  let changeRight := w (t (p 1)) (t (p 3)) - w (t (p 2)) (t (p 3))
  have he (i : Fin N) :
      w ((t ∘ Equiv.swap (p 1) (p 2)) i)
        ((t ∘ Equiv.swap (p 1) (p 2)) (nextSite i)) - w (t i) (t (nextSite i)) =
      (if i = p 0 then changeLeft else 0) + (if i = p 2 then changeRight else 0) := by
    by_cases hi₀ : i = p 0
    · subst i
      simp [hn01, Equiv.swap_apply_of_ne_of_ne h01 h02, h02, changeLeft]
    by_cases hi₁ : i = p 1
    · subst i
      simp [hn12, h01.symm, h12, hw (t (p 2)) (t (p 1))]
    by_cases hi₂ : i = p 2
    · subst i
      simp [hn23, h02.symm, Equiv.swap_apply_of_ne_of_ne h31 h32, changeRight]
    have hins : Function.Injective (nextSite (N := N)) := fun _ _ h =>
      (prevSite_nextSite _).symm.trans ((congrArg prevSite h).trans (prevSite_nextSite _))
    have hnext₁ : nextSite i ≠ p 1 := by
      intro hn
      exact hi₀ (hins (hn.trans hn01.symm))
    have hnext₂ : nextSite i ≠ p 2 := by
      intro hn
      exact hi₁ (hins (hn.trans hn12.symm))
    simp [hi₀, hi₂, Equiv.swap_apply_of_ne_of_ne hi₁ hi₂,
      Equiv.swap_apply_of_ne_of_ne hnext₁ hnext₂]
  change cycleWeight w (t ∘ Equiv.swap (p 1) (p 2)) - cycleWeight w t = changeLeft + changeRight
  simp_rw [cycleWeight, ← Finset.sum_sub_distrib, he]
  simp [Finset.sum_add_distrib]

/-- Constancy of a cyclic sum on permutation words forces the four-point
identity on every four distinct occurrences. -/
theorem four_point_of_cycleWeight_constant {N : ℕ} (hN : 4 ≤ N)
    (w : Fin N → Fin N → ℂ) (hw : ∀ a b, w a b = w b a)
    (hc : ∀ σ τ : Equiv.Perm (Fin N), cycleWeight w σ = cycleWeight w τ) :
    ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      w i j + w k l = w i k + w j l := by
  classical
  intro i j k l hij hik hil hjk hjl hkl
  let p := Fin.castLE hN
  let q : Fin 4 → Fin N := ![i, j, k, l]
  have hq : Function.Injective q := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [q]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair p q (Fin.castLE_injective hN) hq
  have hcycle := cycleWeight_swap_middle hN w hw σ
  change cycleWeight w (σ ∘ Equiv.swap (p 1) (p 2)) - cycleWeight w σ = _ at hcycle
  have hperm := hc ((Equiv.swap (p 1) (p 2)).trans σ) σ
  change cycleWeight w (σ ∘ Equiv.swap (p 1) (p 2)) = cycleWeight w σ at hperm
  rw [hperm, sub_self] at hcycle
  change 0 = (w (σ (p 0)) (σ (p 2)) - w (σ (p 0)) (σ (p 1))) +
    (w (σ (p 1)) (σ (p 3)) - w (σ (p 2)) (σ (p 3))) at hcycle
  simp only [hσ] at hcycle
  change 0 = (w i k - w i j) + (w j l - w k l) at hcycle
  linear_combination hcycle

end EncisoSpinChain
