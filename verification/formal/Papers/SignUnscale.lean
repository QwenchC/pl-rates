import Papers.SignRange
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Polys
open BoxProof Plot
variable {q t u y m β z ℓ p k b r w e a j v x d h : ℝ}

lemma nu_scale : N q y (u*ℓ) u=u*N q y ℓ 1 := by unfold N;ring
lemma C_scale : C q y (u*ℓ) u=u*C q y ℓ 1 := by
  unfold C
  rw [nu_scale];ring
lemma J_scale : J q y (u*ℓ) u m=u*J q y ℓ 1 m := by
  unfold J
  rw [nu_scale,C_scale];ring
lemma H_scale : H q y (u*ℓ) u m=u*H q y ℓ 1 m := by
  unfold H
  rw [J_scale];ring
lemma edge_scale : edge q y (u*ℓ) u=u*edge q y ℓ 1 := by
  unfold edge
  rw [nu_scale,H_scale];ring
lemma tip_scale : tip q y (u*ℓ) u=u^2*tip q y ℓ 1 := by
  unfold tip ratio
  rw [nu_scale,H_scale];ring

lemma Zone.unscaled (D : Zone q y ℓ) (hb : Side y b) :
    Signs q y ℓ 1 (max (7*q) (15*q-7)) b := by
  obtain ⟨u,hu,h⟩ := D.covered hb
  have e {x : ℝ} : 0≤u*x ↔ 0≤x := mul_nonneg_iff_of_pos_left hu
  rcases h with ⟨hC,hJ,hR,hH,hS,hE,hT,hb⟩
  rw [C_scale] at hC
  rw [J_scale] at hJ hR
  rw [H_scale] at hH hS
  rw [edge_scale] at hE
  rw [tip_scale] at hT
  exact ⟨e.mp hC,e.mp hJ,e.mp hR,e.mp hH,e.mp hS,e.mp hE,nonneg_of_mul_nonneg_right hT
    (sq_pos_of_pos hu),hb⟩
end PL01.Family.PG.Polys
