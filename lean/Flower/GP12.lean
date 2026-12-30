import Flower.GPSafe

/-!
# The exceptional case `GP(12,4)` (`research/gp_robber_proof.md` §8)

The uniform invariant fails on `GP(12,4)` only through (F9). Here the safe set is

  `S₁₂ = {(c₀, c₁, r) : no cop dominates r, and if r = v_i the cops' offsets from i are not one
         of 20 forbidden pairs}`

and closure + placement are checked by evaluating a `Bool` program in the kernel
(`decide +kernel`; no `native_decide`). Vertices are encoded `u i ↦ i`, `v i ↦ 12 + i`.
-/

namespace GPet
open GV CopsRobber

/-! ### A generic reduction (any safe-set predicate) -/

theorem robberWins_of_closure_gen {n k : ℕ} (S : GV n → GV n → GV n → Prop)
    (hS1 : ∀ c₀ c₁ r, S c₀ c₁ r → ¬ Dom k c₀ r ∧ ¬ Dom k c₁ r)
    (hplace : ∀ c₀ c₁ : GV n, ∃ r, S c₀ c₁ r)
    (hclos : ∀ c₀ c₁ r c₀' c₁' : GV n, S c₀ c₁ r → Dom k c₀ c₀' → Dom k c₁ c₁' →
      ∃ r', Dom k r r' ∧ S c₀' c₁' r') :
    RobberWins (GP n k) 2 := by
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
  refine ⟨fun C r => S (C 0) (C 1) r, fun C => hplace (C 0) (C 1), ?_⟩
  intro C r hS
  have nc : ∀ (D : Fin 2 → GV n) (x : GV n), S (D 0) (D 1) x → ¬ Caught D x := by
    rintro D x hx ⟨t, ht⟩
    rcases two t with rfl | rfl
    · exact (hS1 _ _ _ hx).1 (Or.inl ht.symm)
    · exact (hS1 _ _ _ hx).2 (Or.inl ht.symm)
  refine ⟨nc C r hS, fun C' hstep => ?_⟩
  have hd : ∀ t, Dom k (C t) (C' t) := fun t => hstep t
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    have hdom : Dom k (C t) r := by
      rcases hstep t with h | h
      · exact Or.inl (ht.symm.trans h)
      · exact Or.inr (ht ▸ h)
    rcases two t with rfl | rfl
    · exact (hS1 _ _ _ hS).1 hdom
    · exact (hS1 _ _ _ hS).2 hdom
  · obtain ⟨r', hr', hs'⟩ := hclos _ _ _ _ _ hS (hd 0) (hd 1)
    exact ⟨r', hr', nc C' r' hs', hs'⟩

/-! ### The certificate as a `Bool` program -/

def enc12 : GV 12 → ℕ
  | u i => i.val
  | v i => 12 + i.val

def dec12 (m : ℕ) : GV 12 :=
  if h : m < 12 then u ⟨m, h⟩ else if h' : m - 12 < 12 then v ⟨m - 12, h'⟩ else u 0

/-- `domB a r`: the vertex with code `a` dominates the vertex with code `r` (`r ∈ N[a]`). -/
def domB (a r : ℕ) : Bool :=
  if a < 12 then r == a || r == (a + 1) % 12 || r == (a + 11) % 12 || r == a + 12
  else r == a || r == a - 12 || r == 12 + (a - 12 + 4) % 12 || r == 12 + (a - 12 + 8) % 12

/-- The closed neighbourhood `N[x]` as a list of codes. -/
def nb12 (x : ℕ) : List ℕ :=
  if x < 12 then [x, (x + 1) % 12, (x + 11) % 12, 12 + x]
  else [x, x - 12, 12 + (x - 12 + 4) % 12, 12 + (x - 12 + 8) % 12]

/-- Offset code of vertex `x` relative to index `i` (`u_{i+d} ↦ d mod 12`, `v_{i+d} ↦ 12 + d mod 12`). -/
def off12 (i x : ℕ) : ℕ :=
  if x < 12 then (x + 12 - i) % 12 else 12 + (x - 12 + 12 - i) % 12

/-- The 20 forbidden (unordered) offset pairs, as a bitmask: bit `24p + q` is set iff `{p, q}` is
forbidden. The pairs are
`{u+1,u+4} {u+1,u+5} {u+1,u+6} {u+1,u-4} {u+1,u-5} {u+1,v+6} {u+2,u+4} {u+2,u-4} {u+4,u-1}
{u+4,u-2} {u+4,v+1} {u+4,v-1} {u+5,u-1} {u+6,u-1} {u-1,u-4} {u-1,u-5} {u-1,v+6} {u-2,u-4}
{u-4,v+1} {u-4,v-1}` (`code/gp_robber_g12_4.log`). -/
def forbMask : ℕ := 4009835076372887686756651742300035719335120288483149803692715503984262042989928399096957902829612060504434392644795048237645377525480557699088480861520991610211510779904

/-- The safe set `S₁₂` on codes. -/
def safeB (a b r : ℕ) : Bool :=
  !domB a r && !domB b r &&
    (decide (r < 12) || (forbMask >>> (off12 (r - 12) a * 24 + off12 (r - 12) b)) % 2 == 0)

def closB : Bool :=
  (List.range 24).all fun a => (List.range 24).all fun b => (List.range 24).all fun r =>
    !safeB a b r || ((nb12 a).all fun a' => (nb12 b).all fun b' =>
      (nb12 r).any fun r' => safeB a' b' r')

def startB : Bool :=
  (List.range 24).all fun a => (List.range 24).all fun b => (List.range 24).any fun r =>
    safeB a b r

/-- Closure of `S₁₂`, checked by the kernel. -/
theorem closB_true : closB = true := by decide +kernel

/-- Placement for `S₁₂`, checked by the kernel. -/
theorem startB_true : startB = true := by decide +kernel

/-! ### Bridge between the codes and `GP 12 4` -/

theorem enc12_lt (x : GV 12) : enc12 x < 24 := by
  cases x with
  | u i => simp only [enc12]; omega
  | v i => simp only [enc12]; omega

theorem enc12_dec12 (m : ℕ) (hm : m < 24) : enc12 (dec12 m) = m := by
  unfold dec12
  split_ifs with h h' <;> simp only [enc12] <;> omega

theorem dom_spec : ∀ x y : GV 12, Dom 4 x y ↔ domB (enc12 x) (enc12 y) = true := by
  unfold Dom; decide

theorem nb_spec : ∀ x y : GV 12, Dom 4 x y → enc12 y ∈ nb12 (enc12 x) := by
  unfold Dom; decide

theorem nb_sound : ∀ x : GV 12, ∀ m ∈ nb12 (enc12 x), m < 24 ∧ Dom 4 x (dec12 m) := by
  unfold Dom; decide

/-- **Two cops lose on `GP(12,4)`.** -/
theorem GP12_4_robberWins : RobberWins (GP 12 4) 2 := by
  refine robberWins_of_closure_gen (k := 4)
    (fun c₀ c₁ r => safeB (enc12 c₀) (enc12 c₁) (enc12 r) = true) ?_ ?_ ?_
  · intro c₀ c₁ r h
    simp only [safeB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨fun hd => by rw [dom_spec] at hd; simp_all,
      fun hd => by rw [dom_spec] at hd; simp_all⟩
  · intro c₀ c₁
    have h := startB_true
    simp only [startB, List.all_eq_true, List.any_eq_true, List.mem_range] at h
    obtain ⟨m, hm, hs⟩ := h _ (enc12_lt c₀) _ (enc12_lt c₁)
    exact ⟨dec12 m, by rw [enc12_dec12 m hm]; exact hs⟩
  · intro c₀ c₁ r c₀' c₁' hs hd₀ hd₁
    have h := closB_true
    simp only [closB, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    rcases h _ (enc12_lt c₀) _ (enc12_lt c₁) _ (enc12_lt r) with h | h
    · simp_all
    · obtain ⟨m, hm, hs'⟩ := h _ (nb_spec _ _ hd₀) _ (nb_spec _ _ hd₁)
      obtain ⟨hm24, hdm⟩ := nb_sound r m hm
      exact ⟨dec12 m, hdm, by rw [enc12_dec12 m hm24]; exact hs'⟩

end GPet
