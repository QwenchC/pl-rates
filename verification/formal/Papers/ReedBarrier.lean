import Papers.ReedRescale
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

lemma ready (H : Scope B c) : ∃ T, Ready B c T := by
  have hz : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_refl _,zero_le_one⟩
  rcases H.branch with ⟨D,rfl⟩|⟨D,rfl⟩
  · obtain ⟨f,X,hf,hX,v,w,y,z,K⟩ := curves B.run.hl H.low (sq_nonneg _) H.reg
    refine ⟨plane B.z f (cub v w y z),base_plane (hf _) (K 0 hz).init,?_⟩
    intro t ht
    have Z := curtain H ht
    have L := K _ Z.unit
    have hd := plane_d (t:=t) B.run.hz (hf _) (hX _) (cub_deriv v w y z _)
    have A := plane_view Z (hf _) L.num hd
    have hg := L.three (radial_range D)
    rw [←rz D] at hg
    exact ⟨A.apt,A.ps hg,fun hn => A.radial_excess D rfl
      (neg_pos.mpr (div_neg_of_neg_of_pos hn B.run.hz)) L hd⟩
  obtain ⟨h,hh,K⟩ := lines B.run.hl H.low (sq_nonneg _) H.reg
  have hp {x : ℝ} := flat_pos (x:=x) (sq_nonneg _) (Weave.zp B) hh.le
  refine ⟨plane B.z (fun s => flat (B.z^2) s h) (fun s => 1-s),
    base_plane (hp hz) (K 0 hz).init,?_⟩
  intro t ht
  have Z := curtain H ht
  have L := K _ Z.unit
  have hd := plane_d (t:=t) (f:=fun s => flat (B.z^2) s h) (X:=fun s => 1-s)
    B.run.hz (hp Z.unit) (flat_deriv _ _ _) ((hasDerivAt_id' _).const_sub _)
  have A := plane_view Z (hp Z.unit) L.num hd
  have hg := L.three (m:=Weave.ratio B) ⟨H.rq,ru B⟩
  have hi : initial B=0 := by rw [initial,D.zero,mul_zero]
  rw [←hi] at hg
  exact ⟨A.apt,A.ps hg,fun _ => A.straight_excess D hh rfl rfl L hd⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
