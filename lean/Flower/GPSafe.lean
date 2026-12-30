import Flower.GPLower

/-!
# The robber's safe set on `GP(3k,k)` and `GP(4k,k)` (common part)

This file follows `research/gp_robber_proof.md`, §§1–5.

* `Dom k x y` : `x` dominates `y`, i.e. `y ∈ N[x]`.
* `Bset i`    : `B_i = {u_{i±1}, u_{i±2}, v_{i±1}}`.
* `Safe k A c₀ c₁ r` : the set `S`, parametrised by the family-specific `A`:
  (S1) neither cop dominates `r`; (S2) if `r = v i`, not (one cop in `A i`, the other in `B i`).

`robberWins_of_closure` turns placement + closure into `RobberWins (GP n k) 2`.
`closure_outer` is the outer case (§4), valid for both families given `A_i ∩ B_i = ∅`.
-/

set_option linter.unusedSimpArgs false

namespace GPet
open GV CopsRobber

variable {n k : ℕ}

/-- `x` dominates `y`: `y` is `x` or a neighbour of `x`. -/
def Dom (k : ℕ) (x y : GV n) : Prop := y = x ∨ (GP n k).Adj x y

/-- `B_i = {u_{i-2}, u_{i-1}, u_{i+1}, u_{i+2}, v_{i-1}, v_{i+1}}`. -/
def Bset (i : Fin n) : GV n → Prop
  | u j => j.val = i.val + 1 ∨ j.val + n = i.val + 1 ∨ j.val = i.val + 2 ∨ j.val + n = i.val + 2 ∨
      j.val + 1 = i.val ∨ j.val + 1 = i.val + n ∨ j.val + 2 = i.val ∨ j.val + 2 = i.val + n
  | v j => j.val = i.val + 1 ∨ j.val + n = i.val + 1 ∨ j.val + 1 = i.val ∨ j.val + 1 = i.val + n

/-- The safe set `S` (robber at `r`, cops at `c₀, c₁`, cops to move). -/
def Safe (k : ℕ) (A : Fin n → GV n → Prop) (c₀ c₁ r : GV n) : Prop :=
  ¬ Dom k c₀ r ∧ ¬ Dom k c₁ r ∧
    ∀ i, r = v i → ¬ ((A i c₀ ∧ Bset i c₁) ∨ (A i c₁ ∧ Bset i c₀))

theorem safe_outer {A : Fin n → GV n → Prop} {c₀ c₁ : GV n} {j : Fin n}
    (h₀ : ¬ Dom k c₀ (u j)) (h₁ : ¬ Dom k c₁ (u j)) : Safe k A c₀ c₁ (u j) :=
  ⟨h₀, h₁, fun _ h => by cases h⟩

theorem safe_symm {A : Fin n → GV n → Prop} {c₀ c₁ r : GV n} (h : Safe k A c₀ c₁ r) :
    Safe k A c₁ c₀ r :=
  ⟨h.2.1, h.1, fun i hi hb => h.2.2 i hi (hb.symm)⟩

/-- Placement + closure give a robber win against two cops. -/
theorem robberWins_of_closure (A : Fin n → GV n → Prop)
    (hplace : ∀ c₀ c₁ : GV n, ∃ r, Safe k A c₀ c₁ r)
    (hclos : ∀ c₀ c₁ r c₀' c₁' : GV n, Safe k A c₀ c₁ r → Dom k c₀ c₀' → Dom k c₁ c₁' →
      ∃ r', Dom k r r' ∧ Safe k A c₀' c₁' r') :
    RobberWins (GP n k) 2 := by
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
  refine ⟨fun C r => Safe k A (C 0) (C 1) r, fun C => hplace (C 0) (C 1), ?_⟩
  intro C r hS
  have nc : ∀ (D : Fin 2 → GV n) (x : GV n), Safe k A (D 0) (D 1) x → ¬ Caught D x := by
    rintro D x hx ⟨t, ht⟩
    rcases two t with rfl | rfl
    · exact hx.1 (Or.inl ht.symm)
    · exact hx.2.1 (Or.inl ht.symm)
  refine ⟨nc C r hS, fun C' hstep => ?_⟩
  have hd : ∀ t, Dom k (C t) (C' t) := fun t => hstep t
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    have hdom : Dom k (C t) r := by
      rcases hstep t with h | h
      · exact Or.inl (ht.symm.trans h)
      · exact Or.inr (ht ▸ h)
    rcases two t with rfl | rfl
    · exact hS.1 hdom
    · exact hS.2.1 hdom
  · obtain ⟨r', hr', hs'⟩ := hclos _ _ _ _ _ hS (hd 0) (hd 1)
    refine ⟨r', ?_, nc C' r' hs', hs'⟩
    rcases hr' with h | h
    · exact Or.inl h
    · exact Or.inr h

/-! ### Placement (§3) -/

theorem exists_free_outer (hn : 9 ≤ n) (c₀ c₁ : GV n) :
    ∃ j : Fin n, ¬ Dom k c₀ (u j) ∧ ¬ Dom k c₁ (u j) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let i6 : Fin n := ⟨6, by omega⟩
  by_contra hcon
  have cov : ∀ j, Dom k c₀ (u j) ∨ Dom k c₁ (u j) := by
    intro j
    by_contra hj
    exact hcon ⟨j, fun h => hj (Or.inl h), fun h => hj (Or.inr h)⟩
  have m0 : i0.val = 0 ∨ i0.val = 3 ∨ i0.val = 6 := Or.inl rfl
  have m3 : i3.val = 0 ∨ i3.val = 3 ∨ i3.val = 6 := Or.inr (Or.inl rfl)
  have m6 : i6.val = 0 ∨ i6.val = 3 ∨ i6.val = 6 := Or.inr (Or.inr rfl)
  have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
  have h06 : i0 ≠ i6 := by simp [i0, i6, Fin.ext_iff]
  have h36 : i3 ≠ i6 := by simp [i3, i6, Fin.ext_iff]
  rcases cov i0 with h0 | h0 <;> rcases cov i3 with h1 | h1 <;> rcases cov i6 with h2 | h2 <;>
    first
      | exact h03 (GP_one_u036 hn _ _ _ m0 m3 h0 h1)
      | exact h06 (GP_one_u036 hn _ _ _ m0 m6 h0 h2)
      | exact h36 (GP_one_u036 hn _ _ _ m3 m6 h1 h2)

theorem placement (A : Fin n → GV n → Prop) (hn : 9 ≤ n) (c₀ c₁ : GV n) :
    ∃ r, Safe k A c₀ c₁ r := by
  obtain ⟨j, h₀, h₁⟩ := exists_free_outer (k := k) hn c₀ c₁
  exact ⟨u j, safe_outer h₀ h₁⟩

/-! ### Local facts used in the outer case -/

/-- A cop that did not dominate `y` cannot move onto `y`. -/
theorem ne_of_not_dom {c c' y : GV n} (h : ¬ Dom k c y) (hc : Dom k c c') : c' ≠ y := by
  rintro rfl
  exact h hc

/-- (F2) + Case O2: if `u_{i-1}, u_i, u_{i+1}` are all dominated by two cops, neither on `u_i`,
then both cops are in `B_i`. -/
theorem both_in_B_of_cover (h2k : 2 * k < n) (hk : 2 ≤ k) (i : Fin n) (x y : GV n)
    (hx : x ≠ u i) (hy : y ≠ u i)
    (h0 : Dom k x (u i) ∨ Dom k y (u i))
    (h1 : Dom k x (unext i) ∨ Dom k y (unext i))
    (h2 : Dom k x (uprev i) ∨ Dom k y (uprev i)) : Bset i x ∧ Bset i y := by
  have hi := i.isLt
  simp only [unext, uprev] at h1 h2
  split_ifs at h1 h2 <;>
  rcases x with ⟨⟨a, ha⟩⟩ | ⟨⟨a, ha⟩⟩ <;> rcases y with ⟨⟨b, hb⟩⟩ | ⟨⟨b, hb⟩⟩ <;>
  simp only [Dom, Bset, GP_adj, E, ne_eq, GV.u.injEq, GV.v.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_mk,
    not_false_eq_true, true_and, false_or, or_false, and_false, false_and, and_true, true_or,
    or_true] at * <;>
  omega

/-- (F1) a vertex of `B_i` does not dominate `v_i`. -/
theorem not_dom_v_of_B (h2k : 2 * k < n) (hk : 2 ≤ k) (i : Fin n) (x : GV n)
    (hx : Bset i x) : ¬ Dom k x (v i) := by
  have hi := i.isLt
  rcases x with ⟨⟨a, ha⟩⟩ | ⟨⟨a, ha⟩⟩ <;>
  simp only [Dom, Bset, GP_adj, E, ne_eq, GV.u.injEq, GV.v.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_mk,
    not_false_eq_true, true_and, false_or, or_false, and_false, false_and, and_true, true_or,
    or_true] at * <;>
  omega

/-! ### Closure, robber on an outer vertex (§4), both families -/

theorem closure_outer (A : Fin n → GV n → Prop) (hAB : ∀ i x, A i x → ¬ Bset i x)
    (h2k : 2 * k < n) (hk : 2 ≤ k) (c₀ c₁ c₀' c₁' : GV n) (i : Fin n)
    (hs : Safe k A c₀ c₁ (u i)) (hd₀ : Dom k c₀ c₀') (hd₁ : Dom k c₁ c₁') :
    ∃ r', Dom k (u i) r' ∧ Safe k A c₀' c₁' r' := by
  have hi := i.isLt
  -- O1: an undominated vertex among u_i, u_{i+1}, u_{i-1}
  by_cases g0 : ¬ Dom k c₀' (u i) ∧ ¬ Dom k c₁' (u i)
  · exact ⟨u i, Or.inl rfl, safe_outer g0.1 g0.2⟩
  have hnext : Dom k (u i) (unext i) := by
    simp only [unext]; split_ifs <;> simp [Dom, GP_adj, E, Fin.ext_iff] <;> omega
  have hprev : Dom k (u i) (uprev i) := by
    simp only [uprev]; split_ifs <;> simp [Dom, GP_adj, E, Fin.ext_iff] <;> omega
  have isu : ∀ x : GV n, (x = unext i ∨ x = uprev i) → ∃ j, x = u j := by
    rintro x (rfl | rfl)
    · simp only [unext]; split_ifs <;> exact ⟨_, rfl⟩
    · simp only [uprev]; split_ifs <;> exact ⟨_, rfl⟩
  by_cases g1 : ¬ Dom k c₀' (unext i) ∧ ¬ Dom k c₁' (unext i)
  · obtain ⟨j, hj⟩ := isu _ (Or.inl rfl)
    exact ⟨unext i, hnext, hj ▸ safe_outer (hj ▸ g1.1) (hj ▸ g1.2)⟩
  by_cases g2 : ¬ Dom k c₀' (uprev i) ∧ ¬ Dom k c₁' (uprev i)
  · obtain ⟨j, hj⟩ := isu _ (Or.inr rfl)
    exact ⟨uprev i, hprev, hj ▸ safe_outer (hj ▸ g2.1) (hj ▸ g2.2)⟩
  -- O2: all three dominated; drop to v_i
  have e0 := ne_of_not_dom hs.1 hd₀
  have e1 := ne_of_not_dom hs.2.1 hd₁
  have dd : ∀ P Q : Prop, ¬ (¬ P ∧ ¬ Q) → P ∨ Q := fun P Q h =>
    (not_and_or.1 h).imp not_not.1 not_not.1
  have hB := both_in_B_of_cover h2k hk i c₀' c₁' e0 e1 (dd _ _ g0) (dd _ _ g1) (dd _ _ g2)
  refine ⟨v i, Or.inr ?_, not_dom_v_of_B h2k hk i _ hB.1, not_dom_v_of_B h2k hk i _ hB.2, ?_⟩
  · simp [GP_adj, E]
  · rintro j hj (⟨ha, -⟩ | ⟨ha, -⟩)
    · cases hj; exact hAB _ _ ha hB.1
    · cases hj; exact hAB _ _ ha hB.2

/-! ### Closure, robber on an inner vertex: common part (§5) -/

/-- `i + k (mod n)`, without `mod` (the last branch never happens when `k < n`). -/
def addk (k : ℕ) (i : Fin n) : Fin n :=
  if h : i.val + k < n then ⟨i.val + k, h⟩
  else if h' : i.val + k - n < n then ⟨i.val + k - n, h'⟩ else i

/-- `i - k (mod n)`, without `mod`. -/
def subk (k : ℕ) (i : Fin n) : Fin n :=
  if h : k ≤ i.val then ⟨i.val - k, by have := i.isLt; omega⟩
  else if h' : i.val + n - k < n then ⟨i.val + n - k, h'⟩ else i

/-- `x ∈ {u_{i-1}, u_i, u_{i+1}}`. -/
def NearU (i : Fin n) : GV n → Prop
  | u j => j.val = i.val ∨ j.val = i.val + 1 ∨ j.val + n = i.val + 1 ∨ j.val + 1 = i.val ∨
      j.val + 1 = i.val + n
  | v _ => False

theorem dom_v_addk (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) : Dom k (v i) (v (addk k i)) := by
  have hi := i.isLt
  right
  simp only [addk]
  split_ifs <;> simp only [GP_adj, E, ne_eq, GV.v.injEq, Fin.ext_iff, Fin.val_mk, true_or, or_true,
    and_true, not_false_eq_true] <;> omega

theorem dom_v_subk (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) : Dom k (v i) (v (subk k i)) := by
  have hi := i.isLt
  right
  simp only [subk]
  split_ifs <;> simp only [GP_adj, E, ne_eq, GV.v.injEq, Fin.ext_iff, Fin.val_mk, true_or, or_true,
    and_true, not_false_eq_true] <;> omega

/-- Lemma 5.1: a cop `X` outside `N[v_i]` whose new position `X'` dominates `u_i` started in
`B_i`, and `X' ∈ {u_{i-1}, u_i, u_{i+1}}`. -/
theorem near_of_dom (h2k : 2 * k < n) (hk : 2 ≤ k) (i : Fin n) (X X' : GV n)
    (hX : ¬ Dom k X (v i)) (hd : Dom k X X') (hX' : Dom k X' (u i)) : Bset i X ∧ NearU i X' := by
  have hi := i.isLt
  rcases X with ⟨⟨a, ha⟩⟩ | ⟨⟨a, ha⟩⟩ <;> rcases X' with ⟨⟨b, hb⟩⟩ | ⟨⟨b, hb⟩⟩ <;>
  simp only [Dom, Bset, NearU, GP_adj, E, ne_eq, GV.u.injEq, GV.v.injEq, reduceCtorEq,
    Fin.ext_iff, Fin.val_mk, not_false_eq_true, true_and, false_or, or_false, and_false,
    false_and, and_true, true_or, or_true, not_or, not_and] at * <;>
  omega

/-- (F4), (F7): a cop on `u_{i-1}, u_i, u_{i+1}` dominates neither `v_{i±k}` and lies in neither
`B_{i±k}`. -/
theorem near_facts (hk : 4 ≤ k) (hn : n = 3 * k ∨ n = 4 * k) (i : Fin n) (X' : GV n)
    (h : NearU i X') :
    ¬ Dom k X' (v (addk k i)) ∧ ¬ Dom k X' (v (subk k i)) ∧
      ¬ Bset (addk k i) X' ∧ ¬ Bset (subk k i) X' := by
  have hi := i.isLt
  simp only [addk, subk]
  rcases X' with ⟨⟨b, hb⟩⟩ | ⟨⟨b, hb⟩⟩ <;>
  split_ifs <;>
  simp only [Dom, Bset, NearU, GP_adj, E, ne_eq, GV.u.injEq, GV.v.injEq, reduceCtorEq,
    Fin.ext_iff, Fin.val_mk, not_false_eq_true, true_and, false_or, or_false, and_false,
    false_and, and_true, true_or, or_true, not_or, not_and] at * <;>
  omega

/-- The family-specific input (the "Y-lemma"): if `Y ∉ N[v_i] ∪ A_i` and `Y` moves to `Y'`, then
one of the two inner neighbours `t = v_{i±k}` is not dominated by `Y'` and `Y' ∉ B_t`. -/
def YLemma (k : ℕ) (A : Fin n → GV n → Prop) : Prop :=
  ∀ (i : Fin n) (Y Y' : GV n), ¬ Dom k Y (v i) → ¬ A i Y → Dom k Y Y' →
    (¬ Dom k Y' (v (addk k i)) ∧ ¬ Bset (addk k i) Y') ∨
      (¬ Dom k Y' (v (subk k i)) ∧ ¬ Bset (subk k i) Y')

/-- Closure for a robber on `v_i` (Cases I1 and I2 of §§5–7). -/
theorem closure_inner (A : Fin n → GV n → Prop) (h2k : 2 * k < n) (hk : 4 ≤ k)
    (hn : n = 3 * k ∨ n = 4 * k) (hY : YLemma k A) (c₀ c₁ c₀' c₁' : GV n) (i : Fin n)
    (hs : Safe k A c₀ c₁ (v i)) (hd₀ : Dom k c₀ c₀') (hd₁ : Dom k c₁ c₁') :
    ∃ r', Dom k (v i) r' ∧ Safe k A c₀' c₁' r' := by
  -- Case I1: step out to u_i
  by_cases g : ¬ Dom k c₀' (u i) ∧ ¬ Dom k c₁' (u i)
  · exact ⟨u i, Or.inr (by simp [GP_adj, E]), safe_outer g.1 g.2⟩
  -- Case I2: some cop's new position dominates u_i
  have key : ∀ X Y X' Y' : GV n, ¬ Dom k X (v i) → ¬ Dom k Y (v i) → ¬ (A i Y ∧ Bset i X) →
      Dom k X X' → Dom k Y Y' → Dom k X' (u i) → ∃ t, Dom k (v i) t ∧ Safe k A X' Y' t := by
    intro X Y X' Y' hX hYv hAB' hdX hdY hX'
    obtain ⟨hBX, hnear⟩ := near_of_dom h2k (by omega) i X X' hX hdX hX'
    have hYA : ¬ A i Y := fun h => hAB' ⟨h, hBX⟩
    obtain ⟨n1, n2, n3, n4⟩ := near_facts hk hn i X' hnear
    rcases hY i Y Y' hYv hYA hdY with ⟨d, b⟩ | ⟨d, b⟩
    · refine ⟨v (addk k i), dom_v_addk (by omega) (by omega) i, n1, d, ?_⟩
      rintro j hj (⟨-, hb⟩ | ⟨-, hb⟩) <;> cases hj
      · exact b hb
      · exact n3 hb
    · refine ⟨v (subk k i), dom_v_subk (by omega) (by omega) i, n2, d, ?_⟩
      rintro j hj (⟨-, hb⟩ | ⟨-, hb⟩) <;> cases hj
      · exact b hb
      · exact n4 hb
  have hS2 := hs.2.2 i rfl
  rcases not_and_or.1 g with g | g <;> push Not at g
  · exact key c₀ c₁ c₀' c₁' hs.1 hs.2.1 (fun h => hS2 (Or.inr h)) hd₀ hd₁ g
  · obtain ⟨t, ht, hst⟩ :=
      key c₁ c₀ c₁' c₀' hs.2.1 hs.1 (fun h => hS2 (Or.inl h)) hd₁ hd₀ g
    exact ⟨t, ht, safe_symm hst⟩

/-- **Main reduction.** For `n = 3k` or `n = 4k`, `k ≥ 4`: if `A_i ∩ B_i = ∅` and the Y-lemma holds
for `A`, then the robber beats two cops on `GP n k`. -/
theorem robberWins_family (A : Fin n → GV n → Prop) (hk : 4 ≤ k) (hn : n = 3 * k ∨ n = 4 * k)
    (hAB : ∀ i x, A i x → ¬ Bset i x) (hY : YLemma k A) : RobberWins (GP n k) 2 := by
  refine robberWins_of_closure A (placement A (by omega)) ?_
  intro c₀ c₁ r c₀' c₁' hs hd₀ hd₁
  cases r with
  | u i => exact closure_outer A hAB (by omega) (by omega) _ _ _ _ i hs hd₀ hd₁
  | v i => exact closure_inner A (by omega) hk hn hY _ _ _ _ i hs hd₀ hd₁

end GPet
