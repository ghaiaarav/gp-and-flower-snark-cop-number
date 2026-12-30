import Flower
open GPet GV
def enc {n : ℕ} : GV n → ℕ | u i => i.val | v i => n + i.val
def verts (n : ℕ) : List (GV n) := (List.finRange n).map u ++ (List.finRange n).map v
def gpEdges (n k : ℕ) : List (ℕ × ℕ) :=
  ((verts n).flatMap fun x =>
    (verts n).filterMap fun y =>
      if enc x < enc y ∧ (GP n k).Adj x y then some (enc x, enc y) else none)
#eval gpEdges 7 2
#eval gpEdges 10 3
#eval gpEdges 12 4
#eval gpEdges 15 5
#eval gpEdges 16 4
