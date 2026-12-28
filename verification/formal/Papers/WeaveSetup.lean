import Papers.MirrorRegion
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

def lever (B : Seed p ℓ β L) := 1/B.v
def ratio (B : Seed p ℓ β L) := B.z*lever B
def pmin (ℓ : ℝ) := max ℓ 0
def floorQ (ℓ : ℝ) := floorV ℓ (pmin ℓ)
def width (ℓ q : ℝ) := Tile.bias q ℓ (pmin ℓ)

structure Scope (B : Seed p ℓ β L) (c : ℝ) : Prop where
  branch : (B.Radial ∧ c=gate B) ∨ (B.Straight ∧ c=1)
  low : ℓ≤3/4
  reg : B.z^2≤quota ℓ (pmin ℓ)
  g : 3/5≤gamma ℓ B.z

lemma radialScope {M : Frame p ℓ} (D : M.Spot B.z) (hl : ℓ≤3/4) (hb : B.Radial) :
    Scope B (gate B) :=
  ⟨Or.inl ⟨hb,rfl⟩,hl,(region D B.run.hz hl).le,Cutoff.gs_bound D B.run.hz⟩

lemma straightScope {M : Frame p ℓ} (D : M.Spot B.z) (hl : ℓ≤3/4) (hb : B.Straight) :
    Scope B 1 :=
  ⟨Or.inr ⟨hb,rfl⟩,hl,(region D B.run.hz hl).le,Cutoff.gs_bound D B.run.hz⟩

lemma lever_pos (B : Seed p ℓ β L) : 0<lever B := one_div_pos.mpr B.vp'
lemma lv (B : Seed p ℓ β L) : lever B*B.v=1 := div_mul_cancel₀ _ B.vp'.ne'
lemma zp (B : Seed p ℓ β L) : B.z^2<1 := by nlinarith only [B.run.hz,B.run.ht]
lemma rp (B : Seed p ℓ β L) : 0<ratio B := mul_pos B.run.hz (lever_pos B)
lemma ru (B : Seed p ℓ β L) : ratio B≤1 := by
  rw [ratio,lever,← mul_div_assoc,mul_one,div_le_one B.vp']
  exact B.hv
lemma rz (h : B.Radial) : ratio B=1 := by
  rw [ratio,h.v.symm,mul_comm];exact lv B

lemma yp (ht : t∈B.arcSet) : t/B.z∈Icc (-1:ℝ) 1 := by
  exact ⟨(le_div_iff₀ B.run.hz).mpr (by simpa using ht.1),
    (div_le_iff₀ B.run.hz).mpr (by simpa using ht.2)⟩

lemma arg (B : Seed p ℓ β L) (t : ℝ) : B.z*(t/B.z)=t :=
  mul_div_cancel₀ _ B.run.hz.ne'

lemma floor_p (B : Seed p ℓ β L) : pmin ℓ<p :=
  max_lt B.run.gap B.run.hp
lemma floor_nn (ℓ : ℝ) : 0≤pmin ℓ := le_max_right _ _
lemma floor_hi (B : Seed p ℓ β L) : pmin ℓ<1 := (floor_p B).trans B.run.hu

namespace Scope
variable (H : Scope B c)
include H

lemma kind : B.Radial ∨ B.Straight :=
  H.branch.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
lemma hc : B.S B.z<c := by
  rcases H.branch with ⟨D,rfl⟩|⟨D,rfl⟩
  · exact D.large (T:=fun _ => mark B) (mark_pos B)
  exact D.unit
lemma hu : c≤1 := by
  rcases H.branch with ⟨D,rfl⟩|⟨_,rfl⟩
  · exact (D.small (T:=fun _ => mark B) (mark_pos B)).le
  exact le_rfl
lemma hr : B.S B.z<1 := H.hc.trans_le H.hu
lemma cp : 0<c := B.s_pos.trans H.hc
lemma test : BackTest B c := by
  rcases H.branch with ⟨D,rfl⟩|⟨D,rfl⟩
  · exact radial_test D
  exact straight_test D
lemma zv : B.z*B.v≤1 := by
  rcases H.kind with D|D
  · rw [D.v,← sq];exact (zp B).le
  exact zv_straight D
lemma zk : B.z≤lever B := (le_div_iff₀ B.vp').mpr H.zv
lemma rq : B.z^2≤ratio B := by rw [sq];exact mul_le_mul_of_nonneg_left H.zk B.run.hz.le

lemma sun (ht : t∈B.arcSet) (h : 0≤ t) : Sun (B.z^2) ℓ (pmin ℓ) (t/B.z) :=
  light B.run.hl H.low (sq_nonneg _) H.reg ⟨div_nonneg h B.run.hz.le,(yp ht).2⟩

lemma shade (ht : t∈B.arcSet) (h : t≤0) : Shade (B.z^2) ℓ (pmin ℓ) (t/B.z) (hp (B.z^2)) :=
  shadow B.run.hl H.low (sq_nonneg _) H.reg ⟨(yp ht).1,div_nonpos_of_nonpos_of_nonneg h B.run.hz.le⟩

lemma xu : width ℓ (B.z^2)≤1 := sub_nonneg.mp (H.sun B.last_mem B.run.hz.le).length
end Scope

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
