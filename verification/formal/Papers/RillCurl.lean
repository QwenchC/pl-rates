import Papers.RillProducts
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

def kappa (t : ℝ) := D.pressure t-D.delay t*D.depth (bend t)+D.depth (bend t)^2/4
def rate (t : ℝ) := D.depth (bend t)/2-D.delay t

lemma rate_le (t : ℝ) : κ*(D.dist-D.depth (bend t))≤D.rate t := by
  rw [κ,one_div,inv_mul_eq_div,div_le_iff₀ mp,rate]
  have h := D.best_le t
  rw [mass] at h
  rw [M] at h ⊢
  linarith only [h]

lemma value_le (t : ℝ) :
    D.depth (bend t)*D.rate t+D.radius (bend t)^2/2≤D.kappa t := by
  rw [rate,kappa]
  have he := D.energy_lim t
  rw [D.len_split] at he
  linarith only [he]

lemma arc_le (t r : ℝ) : D.kappa r+(D.radius (bend r)-D.radius (bend t))^2/2 ≤
    D.kappa t+D.rate t*(D.depth (bend r)-D.depth (bend t)) := by
  rw [kappa,kappa,rate,delay,delay]
  linarith only [D.gap_radius t r]

def dial (x : ℝ) := if h : 0<x then (D.full_range h).choose else 0
lemma dial_eq (h : 0<x) : D.depth (bend (D.dial x))=x := by
  rw [dial,dite_eq_left h]
  exact (D.full_range h).choose_spec
def whereAt (u : ℚ) := D.dial (D.dist*u)
lemma at_depth (hd : 0<D.dist) {j : ℚ} (hj : j∈Ioo (0:ℚ) 1) :
    D.depth (bend (D.whereAt j))=D.dist*j :=
  D.dial_eq (mul_pos hd (by exact_mod_cast hj.1))

def turn (u : ℚ) : Turn :=
  if 0<D.dist then ⟨D.kappa (D.whereAt u),D.dist*D.rate (D.whereAt u),
    D.radius (bend (D.whereAt u))⟩ else ⟨0,0,0⟩
lemma no_turn (he : ¬0<D.dist) (u : ℚ) : D.turn u=⟨0,0,0⟩ := by
  rw [turn,ite_eq_right he]
lemma turn_eq (he : 0<D.dist) (u : ℚ) : D.turn u=⟨D.kappa (D.whereAt u),
    D.dist*D.rate (D.whereAt u),D.radius (bend (D.whereAt u))⟩ := by rw [turn,ite_eq_left he]

variable {j i : ℚ}
lemma r_nn (j : ℚ) : 0≤(D.turn j).r := by
  by_cases h : 0<D.dist
  · rw [D.turn_eq h];exact D.radius_nn _
  rw [D.no_turn h]

lemma turn_rate (hj : j∈Ioo (0:ℚ) 1) :
    κ*D.dist^2*(1-j:ℝ)≤(D.turn j).b := by
  by_cases h : 0<D.dist
  · have he := D.rate_le (D.whereAt j)
    rw [D.at_depth h hj] at he
    rw [D.turn_eq h]
    dsimp
    linarith only [mul_le_mul_of_nonneg_left he h.le]
  rw [D.no_turn h,le_antisymm (not_lt.mp h) D.nonneg]
  simp

lemma turn_tip (hj : j∈Ioo (0:ℚ) 1) :
    (j:ℝ)*(D.turn j).b+(D.turn j).r^2/2 ≤ (D.turn j).k := by
  by_cases h : 0<D.dist
  · have he := D.value_le (D.whereAt j)
    rw [D.at_depth h hj] at he
    rw [D.turn_eq h]
    dsimp
    linarith only [he]
  rw [D.no_turn h]
  simp

lemma turn_step (hi : i∈Ioo (0:ℚ) 1) (hj : j∈Ioo (0:ℚ) 1) :
    (D.turn j).k+((D.turn j).r-(D.turn i).r)^2/2≤
      (D.turn i).k+(D.turn i).b*((j:ℝ)-i) := by
  by_cases h : 0<D.dist
  · have he := D.arc_le (D.whereAt i) (D.whereAt j)
    rw [D.at_depth h hj,D.at_depth h hi] at he
    rw [D.turn_eq h,D.turn_eq h]
    dsimp
    linarith only [he]
  rw [D.no_turn h,D.no_turn h]
  simp
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
