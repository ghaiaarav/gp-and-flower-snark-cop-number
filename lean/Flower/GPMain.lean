import Flower.GPLower
import Flower.GPFamilies
import Flower.GP12

/-!
# Generalized Petersen graphs: when are two cops enough?

**Theorem (`GP_three_le`).** Let `2 ≤ k` and `2k < n`. Unless
`(n, k) ∈ {(6,2), (8,2), (9,3), (12,3)}`, two cops cannot catch the robber on `GP n k`; hence every
winning team has at least three cops, and `copNumber (GP n k) ≥ 3`.

Cases:
* `n ≠ 3k, 4k`: girth ≥ 5, Aigner–Fromme (`GP_robberWins_two`, `GPLower.lean`);
* `n = 3k`, `k ≥ 5` and `n = 4k`, `k ≥ 4`: the invariant of `research/gp_robber_proof.md`
  (`GP3k_robberWins`, `GP4k_robberWins`, `GPFamilies.lean`);
* `GP(12,4)`: explicit certificate (`GP12_4_robberWins`, `GP12.lean`).

(`k = 1` is the prism, which has cop number 2; the four excluded graphs also have cop number 2.)
-/

namespace GPet
open GV CopsRobber

theorem GP_robberWins_two_all {n k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k < n)
    (hex : (n, k) ≠ (6, 2) ∧ (n, k) ≠ (8, 2) ∧ (n, k) ≠ (9, 3) ∧ (n, k) ≠ (12, 3)) :
    RobberWins (GP n k) 2 := by
  obtain ⟨h62, h82, h93, h123⟩ := hex
  simp only [ne_eq, Prod.mk.injEq, not_and] at h62 h82 h93 h123
  by_cases h3 : n = 3 * k
  · subst h3
    by_cases hk5 : 5 ≤ k
    · exact GP3k_robberWins hk5
    · have : k = 4 := by
        by_contra h
        have : k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl
        · exact h62 rfl rfl
        · exact h93 rfl rfl
      subst this
      exact GP12_4_robberWins
  by_cases h4 : n = 4 * k
  · subst h4
    have hk4 : 4 ≤ k := by
      by_contra h
      have : k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl
      · exact h82 rfl rfl
      · exact h123 rfl rfl
    exact GP4k_robberWins hk4
  exact GP_robberWins_two hk h2k h3 h4

/-- **Main GP theorem.** Every winning team of cops on `GP n k` has at least three cops. -/
theorem GP_three_le {n k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k < n)
    (hex : (n, k) ≠ (6, 2) ∧ (n, k) ≠ (8, 2) ∧ (n, k) ≠ (9, 3) ∧ (n, k) ≠ (12, 3)) :
    ∀ m, CopsWin (GP n k) m → 3 ≤ m := by
  haveI : Nonempty (GV n) := ⟨u ⟨0, by omega⟩⟩
  exact le_of_robberWins (GP_robberWins_two_all hk h2k hex)

/-- The same statement for `copNumber` (the set of winning team sizes is nonempty because
`|V|` cops can occupy every vertex). -/
theorem GP_copNumber_ge {n k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k < n)
    (hex : (n, k) ≠ (6, 2) ∧ (n, k) ≠ (8, 2) ∧ (n, k) ≠ (9, 3) ∧ (n, k) ≠ (12, 3)) :
    3 ≤ copNumber (GP n k) := by
  have hne : CopsWin (GP n k) (Fintype.card (GV n)) :=
    copsWin_of_surj (fun i => (Fintype.equivFin (GV n)).symm i)
      (Fintype.equivFin (GV n)).symm.surjective
  exact le_csInf ⟨_, hne⟩ (GP_three_le hk h2k hex)

end GPet
