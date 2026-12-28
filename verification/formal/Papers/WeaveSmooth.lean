import Papers.WeaveSwitch
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma omega_cont (B : Seed p ℓ β L) (T : ℝ → ℝ) (ht : ContinuousOn T B.arcSet)
    (hd : ContinuousOn (deriv T) B.arcSet) : ContinuousOn (Ω p ℓ T) B.arcSet := by
  have hn : ∀ t∈B.arcSet,n ℓ t≠0 := fun t h => (npos B.run.lt (B.run.inside_arc h)).ne'
  have hc : Continuous (n ℓ) := by unfold n;fun_prop
  have hw : Continuous w := by unfold w;fun_prop
  have hr : ContinuousOn (rwgt ℓ) B.arcSet := hw.continuousOn.div hc.continuousOn hn
  unfold Ω
  exact (((hw.continuousOn.mul hd).add (continuousOn_const.mul hr)).add
    ((((continuousOn_const.mul continuousOn_id).mul continuousOn_const).mul ht).div
      hc.continuousOn hn)).sub (ht.pow 2)

lemma night_smooth (B : Seed p ℓ β L) :
    ContinuousOn (Ω p ℓ (night B)) B.arcSet := by
  refine omega_cont B _ (fun _ ht => (nightfall ht).smooth.continuousAt.continuousWithinAt) ?_
  let a := fun t => rear (B.z^2) (t/B.z) (Tile.hp (B.z^2))
  let d := fun t => Tile.speed (B.z^2) (t/B.z) (Tile.hp (B.z^2))
  have hn : ContinuousOn (fun t => changeRate (a t) (t/B.z) (d t)) B.arcSet := by
    have h₁ : Continuous a := by unfold a rear;fun_prop
    have h₂ : Continuous d := by unfold d Tile.speed;fun_prop
    unfold changeRate
    exact (h₁.continuousOn.sub
      ((continuousOn_const.add (continuousOn_id.div_const _)).mul h₂.continuousOn)).div
      (h₁.continuousOn.pow 2) (fun t ht => (sq_pos_of_pos (nightfall ht).den).ne')
  exact hn.congr (fun t ht => (nightfall ht).der.deriv)

namespace Scope
variable (H : Scope B c)
include H

lemma target_smooth : ContinuousOn (Ω p ℓ (target B c)) B.arcSet := by
  let T := target B c
  have hc : ContinuousOn (fun t => B.U T t*(B.back T c t-B.j T t)) B.arcSet :=
    fun t ht => ((H.active ht).uc.mul
      ((H.active ht).bc.sub (H.active ht).jc)).continuousWithinAt
  exact hc.congr (fun t ht => H.law ht)

lemma patch_smooth (ε : ℝ) : ContinuousOn (Ω p ℓ (patch B c ε)) B.arcSet := by
  have hT : ContinuousOn (target B c) B.arcSet :=
    fun _ ht => (H.active ht).smooth.continuousAt.continuousWithinAt
  have hN : ContinuousOn (night B) B.arcSet :=
    fun _ ht => (nightfall ht).smooth.continuousAt.continuousWithinAt
  have hr := (ramp_cont ε).continuous
  have hd := (ramp_cont ε).continuous_deriv le_rfl
  have hw : Continuous w := by unfold w;fun_prop
  have hn := night_smooth B
  have he := H.target_smooth
  have hc : ContinuousOn (fun t => combo (ramp ε t) (Ω p ℓ (night B) t)
      (Ω p ℓ (target B c) t)+w t*deriv (ramp ε) t*(target B c t-night B t)+
      ramp ε t*(1-ramp ε t)*(target B c t-night B t)^2) B.arcSet := by
    unfold combo
    fun_prop
  exact hc.congr (fun _ ht => omega_blend _ _ (ramp_d _ _) (nightfall ht).smooth (H.active ht).smooth)

lemma patch_out (ε : ℝ) : ContinuousOn (B.out (patch B c ε) c) B.arcSet := by
  intro t ht
  have h := H.patch_room ε ht
  exact ((h.smooth.continuousAt.continuousWithinAt.sub continuousWithinAt_id).add
    (h.ds.continuousAt.continuousWithinAt.mul
    (((H.patch_smooth ε t ht).div h.uc.continuousWithinAt h.hu.ne').add
      h.jc.continuousWithinAt))).div_const c
end Scope

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
