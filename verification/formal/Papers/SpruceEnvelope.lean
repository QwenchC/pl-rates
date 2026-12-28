import Papers.SpruceMeasure
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Chart

structure Regular (F : ℝ → Chart) (s : ℝ) : Prop where
  smooth : DifferentiableAt ℝ (fun u => (F u).Q) s
  shift : DifferentiableAt ℝ (fun u => (F u).d) s
  point : DifferentiableAt ℝ (fun u => (F u).x) s
  left : DifferentiableAt ℝ (fun u => (F u).R2) s
  right : DifferentiableAt ℝ (fun u => (F u).r2) s

lemma Regular.map {f : ℝ → ℝ} (H : Regular F (f s)) (h : DifferentiableAt ℝ f s) :
    Regular (F ∘ f) s :=
  ⟨H.smooth.comp s h,H.shift.comp s h,H.point.comp s h,H.left.comp s h,H.right.comp s h⟩

theorem envelope (H : Regular F s) (B : ∀ᶠ u in 𝓝 s,(F u).Root)
    (A : HasDerivAt (fun u => (F u).a) ((1+(F s).a)^2) s) :
    HasDerivAt (fun u => (F u).Q) (-(F s).decay) s := by
  have hs := B.self_of_nhds
  have he := envelope_at (X:=hs.fit) A H.smooth H.shift H.point H.left H.right
    rfl rfl rfl rfl hs.Rsq.symm hs.rsq.symm (by
      filter_upwards [B] with u hu
      rw [← hu.Rsq,← hu.rsq]
      exact hs.stationary.support hu.stationary)
  rw [hs.measure,show hs.fit.R^2=(F s).R2 from hs.Rsq] at he
  have hp := hs.pos
  have hi := hs.inv_gt
  have hq : 0<(F s).a+(F s).R2 :=
    add_pos_of_pos_of_nonneg hp ((sq_nonneg _).trans_eq hs.Rsq)
  convert! H.smooth.hasDerivAt using 1
  rw [decay]
  change (F s).a*deriv (fun u => (F u).Q) s*((F s).R2+(F s).a)+
    (1+(F s).a)^2*((F s).duration/(F s).inv)=0 at he
  field_simp at he ⊢
  linarith
end Chart

def odds (p : ℝ) := p/(1-p)
lemma odds_deriv (h : p<1) : HasDerivAt odds ((1+odds p)^2) p := by
  have hp := sub_pos.mpr h
  have hd := hasDerivAt_id' p
  convert! hd.div (hd.const_sub 1) hp.ne' using 1
  rw [odds]
  field_simp
  ring
lemma Chart.policy_deriv (H : Chart.Regular F p) (B : ∀ᶠ u in 𝓝 p,(F u).Root)
    (A : (fun u => (F u).a) =ᶠ[𝓝 p] odds) (hp : p<1) :
    HasDerivAt (fun u => (F u).Q) (-(F p).decay) p := by
  apply Chart.envelope H B
  have hi := (odds_deriv hp).congr_of_eventuallyEq A
  rw [← A.eq_of_nhds] at hi
  exact hi

end PL01.Family.TwoQuery.Slate
