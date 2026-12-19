import Target
import Mathlib

open scoped BigOperators

namespace EncisoSpinChain

private theorem nextSite_eq_add_one {N : ℕ} [NeZero N] (i : Fin N) :
    nextSite i = i + 1 := by
  apply Fin.ext
  change (i.val + 1) % N = (i + 1).val
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem nextSite_surj_inj {N : ℕ} [NeZero N] :
    Function.Bijective (nextSite (N := N)) := by
  have he : (nextSite (N := N)) = ⇑(Equiv.addRight (1 : Fin N)) :=
    funext nextSite_eq_add_one
  rw [he]
  exact (Equiv.addRight (1 : Fin N)).bijective

theorem nextSite_prevSite {N : ℕ} (i : Fin N) : nextSite (prevSite i) = i := by
  apply Fin.ext
  change ((i.val + N - 1) % N + 1) % N = i.val
  rw [Nat.mod_add_mod]
  have h : i.val + N - 1 + 1 = N + i.val := by omega
  rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]

theorem prevSite_nextSite {N : ℕ} (i : Fin N) : prevSite (nextSite i) = i := by
  let _ : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  apply nextSite_surj_inj.1
  exact nextSite_prevSite (nextSite i)

theorem nextSite_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : nextSite i ≠ i := by
  let _ : NeZero N := ⟨by omega⟩
  have hone : (1 : Fin N) ≠ 0 := by
    intro he
    have h := Fin.ext_iff.mp he
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at h
    omega
  rw [nextSite_eq_add_one]
  exact fun h => hone (add_left_cancel (h.trans (add_zero i).symm))

private theorem sum_nextSite {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℝ) :
    (∑ i, f (nextSite i)) = ∑ i, f i := by
  let _ : NeZero N := ⟨by omega⟩
  exact nextSite_surj_inj.sum_comp f

/-- The first moment of the frozen site configuration vanishes. -/
theorem sites_sum_zero {N : ℕ} (hN : 1 ≤ N) {ξ : Fin N → ℝ}
    (hξ : Sites ξ) : ∑ i, ξ i = 0 := by
  have hrev : (∑ i, (ξ i - ξ (prevSite i))⁻¹) =
      ∑ i, (ξ (nextSite i) - ξ i)⁻¹ := by
    symm
    simpa only [prevSite_nextSite] using sum_nextSite hN
      (fun i => (ξ i - ξ (prevSite i))⁻¹)
  calc
    (∑ i, ξ i) =
        ∑ i, ((ξ i - ξ (prevSite i))⁻¹ + (ξ i - ξ (nextSite i))⁻¹) :=
      Finset.sum_congr rfl fun i _ => hξ.2 i
    _ = 0 := by
      rw [Finset.sum_add_distrib, hrev, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [← neg_sub (ξ i) (ξ (nextSite i)), inv_neg, neg_add_cancel]

/-- Each cyclic edge contributes one to the second moment. -/
theorem sites_sum_sq {N : ℕ} (hN : 2 ≤ N) {ξ : Fin N → ℝ}
    (hξ : Sites ξ) : (∑ i, ξ i ^ 2) = (N : ℝ) := by
  have hrev : (∑ i, ξ i * (ξ i - ξ (prevSite i))⁻¹) =
      ∑ i, ξ (nextSite i) * (ξ (nextSite i) - ξ i)⁻¹ := by
    symm
    simpa only [prevSite_nextSite] using sum_nextSite (by omega)
      (fun i => ξ i * (ξ i - ξ (prevSite i))⁻¹)
  have hedge (i : Fin N) :
      ξ (nextSite i) * (ξ (nextSite i) - ξ i)⁻¹ +
        ξ i * (ξ i - ξ (nextSite i))⁻¹ = 1 := by
    have hne := hξ.1.injective.ne (nextSite_ne_self hN i)
    rw [← neg_sub (ξ i) (ξ (nextSite i)), inv_neg, mul_neg, ← sub_eq_neg_add,
      ← sub_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne.symm)]
  calc
    (∑ i, ξ i ^ 2) = ∑ i,
        (ξ i * (ξ i - ξ (prevSite i))⁻¹ + ξ i * (ξ i - ξ (nextSite i))⁻¹) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_two]
      conv_lhs => arg 2; rw [hξ.2 i]
      rw [mul_add]
    _ = (N : ℝ) := by
      rw [Finset.sum_add_distrib, hrev, ← Finset.sum_add_distrib]
      simp [hedge]

/-- On at least three strictly ordered sites the squared coordinates are
not all equal. -/
theorem sites_square_weight_nonconstant {N : ℕ} (hN : 3 ≤ N) {ξ : Fin N → ℝ}
    (hξ : StrictMono ξ) : ∃ i j, ξ i ^ 2 ≠ ξ j ^ 2 := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  let k : Fin N := ⟨2, by omega⟩
  have hij : ξ i < ξ j := hξ (by change 0 < 1; decide)
  have hjk : ξ j < ξ k := hξ (by change 1 < 2; decide)
  by_contra! he
  have he₁ : ξ i = -ξ j :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (he i j)).resolve_left hij.ne
  have he₂ : ξ i = -ξ k :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (he i k)).resolve_left (hij.trans hjk).ne
  linarith

end EncisoSpinChain
