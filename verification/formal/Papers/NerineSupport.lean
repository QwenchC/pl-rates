import Papers.NerineSize
import Papers.SeedBill
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}
variable [CompleteSpace E] {F : Smooth E} {A B P H C U V X : E}

def mainFees (q : Plan) (F : Smooth E) (A B P H x : E) :=
  q.u*fee F x 0+(q.v-q.M)*fee F x (q.siteB A)+q.a*outputs q A B P H (fee F x)

namespace Sample
variable (r : Sample q F n A B P H U V X)
include r

lemma main_at {Y R : E} {d : ℝ} (hy : Y=(1+d) • A) (hr : negGrad F Y=B+R) :
    mainFees q F A B P H Y =
      localD q A B (q.mix U V X) R d (probeFee q F A) (finalFees q F A B P H)
        (fee F Y (q.siteB A)) := by
  simp only [mainFees,localD,probeFee,finalFees,outputs,fee,hr,r.a,r.b,r.u,r.v,r.x]
  simp only [Plan.ω,Plan.sigma,Plan.mix,Plan.mean,hy,Plan.siteB,zero_add,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma shared (g : Ready q) (m : Model q.D F) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    {v : E} {c : ℝ} (hf : ∀ y, c ≤ fee F (point q A s) y+⟪negGrad F y,v⟫) :
    c ≤ (diam q*‖A‖)^2/4+⟪B+P,v⟫ ∧
    c ≤ (diam q*‖A‖)^2/4+⟪B+(P+H),v⟫ := by
  have all : ∀ t ∈ Icc (0:ℝ) 1,
      c ≤ (diam q*‖A‖)^2/4+⟪B+P,v⟫+⟪shift q F A t,v⟫ := by
    intro t ht
    have hh := hf (point q A t)
    rw [r.gradient,←add_assoc,inner_add_left,←add_assoc] at hh
    have hm := (move m g (point q A s) (point q A t)).1
    have hd := pow_le_pow_left₀ (norm_nonneg _) (distance g.diam A hs ht) 2
    linarith only [hh,hm,hd]
  constructor
  · simpa only [shift_zero,inner_zero_left,add_zero] using all 0 (left_mem_Icc.mpr zero_le_one)
  have h := avg_lower r.pos (f:=fun i =>
      (diam q*‖A‖)^2/4+⟪B+P,v⟫+⟪shifts q F A n i,v⟫)
      (fun _ hi => all _ (center_mem hi))
  rw [avg_add,avg_const r.pos,avg_inner',r.avg] at h
  rwa [←add_assoc B,inner_add_left,←add_assoc]

end Sample

end PL01.Family.Coin.Seeds.Interval
