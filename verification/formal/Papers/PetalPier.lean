import Papers.PetalShore
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

def Docked (a R z w h : ℝ) : Prop :=
  ∃ r v y κ X Y, Front a R v X κ ∧ Base a R r h (1-κ r*y) y z w X Y ∧
    r≤R ∧ 0<y ∧ (∀ t∈Icc 0 r,Y t 2=X t 2-X r 2) ∧ h=rise a R r (κ r) y

theorem Docked.prelude (Dk : Docked a R z w h) (hz : 0≤z) :
    ∀ u≤h,covered a R z w u := by
  obtain ⟨r,v,y,κ,X,Y,hf,hb,hr,hy,hs,rfl⟩ := Dk
  exact hf.prelude hb hr hy hz hs

lemma track_shared (C : Continuous T) (a R r d x y t : ℝ) :
    track a r (tip₁ d x y) T t 2=
      track a R tip₀ T t 2-track a R tip₀ T r 2 := by
  have h : Continuous (fun t => T t 2) := (EuclideanSpace.proj (𝕜:=ℝ) 2).continuous.comp C
  rw [track_component C,track_component C,track_component C,
    ← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable t r)
      (h.intervalIntegrable r R)]
  change 0-_/a=0-_/a-(0-_/a)
  ring
namespace Landing
variable (E : Landing x y z k V b)
include E

lemma front (ha : 0<a) (hv : v∈Icc 0 R) (hs : v≤b) :
    Front a R v (track a R tip₀ (port k b v)) (tilt b) := by
  have hc := track_co (E.cont v) a R tip₀
  refine ⟨ha,hv,fun j => (continuous_iff_continuousAt.mpr fun t => (hc j t).continuousAt).continuousOn,
    E.flow.continuousOn,E.falling.antitoneOn _,?_,?_,?_,?_⟩
  · intro t ht
    rw [E.pick (ht.2.trans hs),E.pick hs]
  · intro t _
    have hd := hc 0 t
    rwa [port_eval,E.xdir] at hd
  · intro t _
    have hd := hc 1 t
    rw [port_eval,E.ydir,mul_div_assoc] at hd
    rcases le_total v t with h|h
    · rwa [max_eq_left h] at hd ⊢
    rw [max_eq_right h,E.pick hs] at hd
    rwa [max_eq_right h,E.pick (h.trans hs)]
  apply Monotone.monotoneOn
  apply monotone_of_hasDerivAt_nonneg (hc 2)
  intro t
  change 0≤port k b v t 2/a
  rw [port_eval]
  exact div_nonneg (E.zdir _) ha.le

lemma dock (ha : 0<a) (hv : v∈Icc 0 R) (hs : v≤b) (hr : r≤R) (hb : r≤b)
    (hd : d=scale a R r-x)
    (M : Base a R r (1+d) x y z w (track a R tip₀ (port k b v))
      (track a r (tip₁ d x y) (port k b v))) : Docked a R z w (1+d) := by
  refine ⟨r,v,y,tilt b,_,_,E.front ha hv hs,?_,hr,E.pos,fun t _ =>
    track_shared (E.cont v) a R r d x y t,?_⟩
  · rw [E.pick hb,show 1-k*y=x by linarith [E.cent]]
    exact M
  rw [E.pick hb,hd,scale_eq,rise]
  linarith [E.cent]
end Landing

end PL01.Family.TwoQuery.Pattern
