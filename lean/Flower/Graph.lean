import Flower.Game

/-!
# The flower snark `J n`

Definition 2.1 of the paper (Isaacs 1975). The vertices are `a i, b i, c i, d i` for
`i ∈ {0, …, n-1}`. The edges are:

* `a i b i`, `a i c i`, `a i d i` (the claws);
* `b i b (i+1)` with indices mod `n` (the inner `n`-cycle);
* `c i c (i+1)` and `d i d (i+1)` for `i ≤ n-2`, plus `c (n-1) d 0` and `d (n-1) c 0`
  (together these form the outer `2n`-cycle `c 0 … c (n-1) d 0 … d (n-1) c 0`).

Every condition is stated on natural-number indices, with no `mod`, so that `omega` can do all
the index arithmetic in the general-`n` proofs.
-/

namespace Flower

inductive FV (n : ℕ) where
  | a (i : Fin n)
  | b (i : Fin n)
  | c (i : Fin n)
  | d (i : Fin n)
  deriving DecidableEq

namespace FV
variable {n : ℕ}

/-- Directed edge relation, one orientation of each edge of Definition 2.1. -/
def E : FV n → FV n → Prop
  | a _, a _ => False
  | a i, b j => i = j
  | a i, c j => i = j
  | a i, d j => i = j
  | b _, a _ => False
  | b i, b j => j.val = i.val + 1 ∨ (i.val + 1 = n ∧ j.val = 0)
  | b _, c _ => False
  | b _, d _ => False
  | c _, a _ => False
  | c _, b _ => False
  | c i, c j => j.val = i.val + 1
  | c i, d j => i.val + 1 = n ∧ j.val = 0
  | d _, a _ => False
  | d _, b _ => False
  | d i, c j => i.val + 1 = n ∧ j.val = 0
  | d i, d j => j.val = i.val + 1

instance : DecidableRel (E (n := n)) := fun u v => by
  cases u <;> cases v <;> unfold E <;> infer_instance

/-- Encoding of the vertices as `0, …, 4n-1`: `a i ↦ i`, `b i ↦ n+i`, `c i ↦ 2n+i`,
`d i ↦ 3n+i`. Used by the finite computations. -/
def enc : FV n → ℕ
  | a i => i.val
  | b i => n + i.val
  | c i => 2 * n + i.val
  | d i => 3 * n + i.val

theorem enc_lt (v : FV n) : enc v < 4 * n := by
  cases v with
  | a i => simp only [enc]; omega
  | b i => simp only [enc]; omega
  | c i => simp only [enc]; omega
  | d i => simp only [enc]; omega

def dec [NeZero n] (m : ℕ) : FV n :=
  if h : m < n then a ⟨m, h⟩
  else if h' : m < 2 * n then b ⟨m - n, by omega⟩
  else if h'' : m < 3 * n then c ⟨m - 2 * n, by omega⟩
  else if h''' : m < 4 * n then d ⟨m - 3 * n, by omega⟩
  else a ⟨0, Nat.pos_of_neZero n⟩

theorem dec_enc [NeZero n] (v : FV n) : dec (enc v) = v := by
  cases v <;> rename_i i <;> have hi := i.isLt <;> simp only [enc] <;> unfold dec <;> split_ifs <;>
    first
      | (exfalso; omega)
      | (simp only [FV.a.injEq, FV.b.injEq, FV.c.injEq, FV.d.injEq, Fin.ext_iff]; omega)
      | simp [Fin.ext_iff]

theorem dec_surj [NeZero n] : Function.Surjective (fun m : Fin (4 * n) => (dec m.val : FV n)) :=
  fun v => ⟨⟨enc v, enc_lt v⟩, dec_enc v⟩

instance [NeZero n] : Fintype (FV n) :=
  Fintype.ofSurjective (fun m : Fin (4 * n) => (dec m.val : FV n)) dec_surj

end FV

open FV

/-- The flower snark `J n`. -/
def J (n : ℕ) : SimpleGraph (FV n) where
  Adj u v := u ≠ v ∧ (E u v ∨ E v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (J n).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (E u v ∨ E v u)))

theorem J_adj {n : ℕ} {u v : FV n} : (J n).Adj u v ↔ u ≠ v ∧ (E u v ∨ E v u) := Iff.rfl

end Flower
