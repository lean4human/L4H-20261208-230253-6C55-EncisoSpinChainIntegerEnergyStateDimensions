import Target
import EncisoFirstRank
import EncisoSecondRank
import EncisoThirdRank

theorem wishpool_solution : wishpool_target_prop := by
  intro N n hN _ ξ hξ ν hν
  let first : Fin N := ⟨0, by omega⟩
  let second : Fin N := ⟨1, by omega⟩
  have hne : first ≠ second := by
    intro he
    have h := congrArg Fin.val he
    norm_num [first, second] at h
  exact ⟨EncisoSpinChain.firstStateSpan_finrank first second (by omega) ξ hξ ν hν,
    EncisoSpinChain.secondStateRank hN first second hne ξ hξ ν hν,
    EncisoSpinChain.thirdStateRank (by omega) first second hne ξ hξ ν hν⟩
