import Papers.ReturnOmega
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

lemma angular : ContinuousOn (Ω p ℓ B.tiltMap) B.arcSet := by
  let f := fun t => Polys.Om (B.z^2) (t/B.z) ℓ p
  have h : ContinuousOn f B.arcSet := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have Z := D.zone B.run.hz hl ht
    let u := fun t => t/B.z
    let q := B.z^2
    have h1 : Continuous u := by unfold u;fun_prop
    have h2 : Continuous (fun t => Polys.K q (u t)) := by unfold Polys.K;fun_prop
    have h3 : Continuous (fun t => Polys.nu q (u t) ℓ) := by unfold Polys.nu;fun_prop
    have h4 : Continuous (fun t => Polys.W q (u t)) := by unfold Polys.W;fun_prop
    have hp : Polys.K q (u t)≠0 := Z.kpos.ne'
    have hn : Polys.nu q (u t) ℓ≠0 := Z.npos.ne'
    have hd : ContinuousAt (fun t => Polys.dT q (u t)) t := by
      unfold Polys.dT
      fun_prop (disch:=first | exact pow_ne_zero _ hp | assumption)
    have he : ContinuousAt (fun t => Polys.Tbar q (u t)) t := by
      unfold Polys.Tbar
      fun_prop (disch:=first | exact pow_ne_zero _ hp | assumption)
    change ContinuousAt (fun t => Polys.Om q (u t) ℓ p) t
    have hw := h4.continuousAt (x:=t)
    have hv := h3.continuousAt (x:=t)
    have hh := ((h1.continuousAt (x:=t)).const_mul (3*q)).mul_const (1-ℓ)
    exact (((hw.mul hd).add ((hw.const_mul p).div hv hn)).add
      ((hh.mul he).div hv hn)).sub ((he.pow 2).const_mul q)
  exact h.congr (fun _ ht => formula (D.zone B.run.hz hl ht))

lemma out_cont (hr : ∀ t∈B.arcSet,B.Room B.tiltMap c t) :
    ContinuousOn (B.out B.tiltMap c) B.arcSet := by
  have h1 : ContinuousOn B.tiltMap B.arcSet :=
    fun t ht => (hr t ht).smooth.continuousAt.continuousWithinAt
  have h2 : ContinuousOn B.S B.arcSet := fun t ht => (B.cont_S ht).continuousWithinAt
  have h3 : ContinuousOn (B.U B.tiltMap) B.arcSet :=
    fun _ ht => (hr _ ht).uc.continuousWithinAt
  have h4 : ContinuousOn (B.j B.tiltMap) B.arcSet :=
    fun _ ht => (hr _ ht).jc.continuousWithinAt
  have h5 := (angular D hl).div h3 (fun t ht => (hr _ ht).hu.ne')
  exact ((h1.sub continuousOn_id).add (h2.mul (h5.add h4))).div_const c
end Bend
end Seed
end PL01.Family.PG.Transfer
