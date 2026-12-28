import Papers.ReturnMatrix
import Papers.ReturnCont
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

open Cutoff
namespace Bend
variable {F : Frame p ℓ}
variable (D : F.Spot B.z) (hl : 3/4≤ℓ)
include D hl


lemma interior (h : B.S (-B.z)=0 ∨ B.v=B.z) (hr : B.S B.z<1) (hc : B.S B.z<c)
    (hu : c≤1) (hx : ∀ t∈B.arcSet,(B.v-t*B.S t)*bump B.z t≤c-B.S t) :
    B.Interior B.tiltMap c := by
  have hh (t : ℝ) (ht : t∈B.arcSet) : B.Room B.tiltMap c t := by
    have Z := D.zone B.run.hz hl ht
    exact room ht hr hc (low Z) (high Z ht) (sub_nonneg.mp (tip Z ht).le)
      (der Z).differentiableAt
  exact ⟨hh,fun t ht => (hh t ht).returns (omega (D.zone B.run.hz hl ht))
    (returns D hl (hx t ht) ht (hh t ht)),
    fun t ht => (hh t ht).strong hu (omega (D.zone B.run.hz hl ht)) (bound D hl h ht),
    out_cont D hl hh⟩

lemma radial (R : B.Radial) :
    B.Interior B.tiltMap (B.blend B.tiltMap) := by
  have he := B.run.hz.trans_le (high (D.zone B.run.hz hl B.last_mem) B.last_mem)
  exact interior D hl (Or.inr R.v) R.unit (R.large he) (R.small he).le
    (fun _ ht => R.target D hl he ht)
lemma line (R : B.Straight) : B.Interior B.tiltMap 1 :=
  interior D hl (Or.inl R.zero) R.unit R.unit le_rfl (fun _ ht => R.target D hl ht)

theorem round_legal (R : B.Radial)
    (H : B.integral B.tiltMap L≤L-B.exitCost B.tiltMap) :
    ∃ A c,Radial.Legal B A c :=
  ⟨_,_,R.legal (radial D hl R) (Or.inr H)⟩

theorem straight_legal (R : B.Straight)
    (H : B.integral B.tiltMap B.initial≤B.initial) :
    ∃ A,Straight.Legal B A := ⟨_,R.legal (line D hl R) (Or.inr H)⟩

end Bend
end Seed
end PL01.Family.PG.Transfer
