import EncisoCycleFourPoint

open scoped BigOperators

namespace EncisoSpinChain

private theorem sum_excluding_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (f : ι → ℂ) :
    (∑ j, if i = j then 0 else f j) = (∑ j, f j) - f i := by
  apply eq_sub_iff_add_eq.mpr
  have he : (∑ j, if i = j then f j else 0) = f i := by simp
  rw [← he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

/-- The second-family weight evaluated on an additive color function
reduces to a sum of individual site weights. -/
theorem second_weight_sum_of_additive {N : ℕ} (hN : 1 ≤ N) (z g : Fin N → ℂ)
    (hz : ∑ i, z i = 0) (hz₂ : (∑ i, z i ^ 2) = (N : ℂ)) :
    (∑ i, ∑ j, if i = j then 0 else
      (z i ^ 2 + (N - 1 : ℕ) * z i * z j) * (g i + g j)) =
      (N : ℂ) * ∑ i, (1 - z i ^ 2) * g i := by
  let w (i j : Fin N) := z i ^ 2 + (N - 1 : ℕ) * z i * z j
  have hcombine (i j : Fin N) :
      (if i = j then 0 else w i j * (g i + g j)) =
      (if i = j then 0 else w i j * g i) + (if i = j then 0 else w i j * g j) := by
    split <;> simp_all [mul_add]
  have hswap : (∑ i, ∑ j, if i = j then 0 else w i j * g j) =
      ∑ i, ∑ j, if i = j then 0 else w j i * g i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have hrow (i : Fin N) : (∑ j, if i = j then 0 else w i j + w j i) =
      (N : ℂ) * (1 - z i ^ 2) := by
    rw [sum_excluding_diag]
    have hinner (j : Fin N) : w i j + w j i =
        z i ^ 2 + z j ^ 2 + (2 * (N - 1 : ℕ) * z i) * z j := by
      dsimp [w]
      ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz, hz₂, mul_zero, add_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN,
      Nat.cast_one]
    ring
  change (∑ i, ∑ j, if i = j then 0 else w i j * (g i + g j)) = _
  simp_rw [hcombine, Finset.sum_add_distrib]
  rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, ← mul_assoc, ← hrow]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all [add_mul]

private theorem nextSite_nextSite_ne_self {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    nextSite (nextSite i) ≠ i := by
  intro h
  have he := Fin.ext_iff.mp h
  change ((i.val + 1) % N + 1) % N = i.val at he
  rw [Nat.mod_add_mod] at he
  have hi := i.isLt
  by_cases hlt : i.val + 2 < N
  · rw [Nat.mod_eq_of_lt (by omega)] at he
    omega
  · have ha : i.val + 1 + 1 = N + (i.val + 2 - N) := by omega
    rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at he
    omega

/-- The ordered-neighbor sum counts each undirected edge twice. -/
theorem adjacent_pair_sum_eq_two_cycleWeight {N : ℕ} (hN : 3 ≤ N)
    (w : Fin N → Fin N → ℂ) (hw : ∀ i j, w i j = w j i) :
    (∑ i, ∑ j, if nextSite i = j ∨ nextSite j = i then w i j else 0) =
      2 * cycleWeight w id := by
  let e : Equiv.Perm (Fin N) :=
    ⟨nextSite, prevSite, prevSite_nextSite, nextSite_prevSite⟩
  have he : (∑ i, w i (prevSite i)) = ∑ i, w i (nextSite i) := by
    calc
      (∑ i, w i (prevSite i)) = ∑ i, w (e i) (prevSite (e i)) :=
        (Equiv.sum_comp e (fun i => w i (prevSite i))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        change w (nextSite i) (prevSite (nextSite i)) = _
        rw [prevSite_nextSite, hw]
  have hcases (i j : Fin N) :
      (if nextSite i = j ∨ nextSite j = i then w i j else 0) =
      (if j = nextSite i then w i j else 0) + (if j = prevSite i then w i j else 0) := by
    have hright : nextSite j = i ↔ j = prevSite i := by
      constructor
      · intro h
        rw [← h, prevSite_nextSite]
      · rintro rfl
        exact nextSite_prevSite i
    have hne : nextSite i ≠ prevSite i := by
      intro h
      apply nextSite_nextSite_ne_self hN i
      rw [h, nextSite_prevSite]
    simp only [hright, show nextSite i = j ↔ j = nextSite i from eq_comm]
    by_cases h₁ : j = nextSite i
    · have h₂ : j ≠ prevSite i := fun h => hne (h₁.symm.trans h)
      simp [h₁, hne]
    · by_cases h₂ : j = prevSite i
      · simp [h₂, Ne.symm hne]
      · simp [h₁, h₂]
  simp_rw [hcases, Finset.sum_add_distrib]
  simp
  rw [he, cycleWeight, two_mul]
  rfl

theorem adjacent_pair_offDiag_sum_eq_two_cycleWeight {N : ℕ} (hN : 3 ≤ N)
    (w : Fin N → Fin N → ℂ) (hw : ∀ i j, w i j = w j i) :
    (∑ i, ∑ j, if i = j then 0 else
      if nextSite i = j ∨ nextSite j = i then w i j else 0) =
      2 * cycleWeight w id := by
  rw [← adjacent_pair_sum_eq_two_cycleWeight hN w hw]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp [nextSite_ne_self (by omega : 2 ≤ N)]
  · simp [h]

end EncisoSpinChain
