import Papers.SailTube
import Papers.SailAim
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {Q : E → Grid ι} {P : E → Vec ι} {I : Finset ι}
variable {A : E → Jet ι} {D X T : E → ℝ}

variable {U : Vec ι}

lemma diag_aim (hu : ∀ i, 0<U i) {A : Jet ι} (hv : A.v=(launch (diag U)).v)
    {i : ι} (hi : i∉I) (ht : A.t=speed (diag U)) (hn : 0<denom (diag U) I A.t) :
    1-act (diag U) (aimed (diag U) I A) i=1/denom (diag U) I A.t := by
  rw [aim_eq,act_mix,act_diag_coef hu hi,hv,first_act (regular_diag hu _),←ht]
  generalize he : denom (diag U) I A.t=d at hn ⊢
  field_simp
  rw [←he,denom]
  ring

lemma next_axis (hq : ContDiffAt ℝ ω Q x₀) (ht : ContDiffAt ℝ ω T x₀)
    (h : Axis (Q x₀) I (T x₀)) :
    ∀ᶠ x in 𝓝 x₀,Axis (Q x) I (T x) :=
  (h.reg.event hq).mp <| ((weightI_cda hq h.reg).continuousAt.eventually (lt_mem_nhds h.wt)).mp <|
    ((denom_cda hq h.reg ht).continuousAt.eventually (lt_mem_nhds h.dn)).mono
      fun _ hd hw hr => ⟨hr,hw,hd⟩

lemma leg_local (hq : ContDiffAt ℝ ω Q x₀) (ha : Varies A x₀)
    (hd : ContDiffAt ℝ ω D x₀) (hx : ContDiffAt ℝ ω X x₀) (hz : D x₀=0)
    (hu : ∀ i, 0<U i) (he : Q x₀=diag U) (hi : I.Nonempty) (hs : I≠Finset.univ)
    (ht : (A x₀).t=speed (diag U)) (hv : (A x₀).v=(launch (diag U)).v) :
    Varies (fun e => fly (Q e) (D e) I (A e) (X e)) x₀ ∧
    ∀ᶠ e in 𝓝 x₀, Leg (Q e) (D e) I (A e) (X e) := by
  have h : Axis (Q x₀) I (A x₀).t := by rw [he,ht];exact diag_axis hu hi hs
  have hf := freq_cda hq ha.t h
  have hb : ContDiffAt ℝ ω (fun e => bend (Q e) I (A e).t) x₀ := (hf.pow 2).neg.mul ha.t
  have hn : ∀ᶠ e in 𝓝 x₀, ∀ i∈I, 0<coef (Q e) I i := by
    rw [eventually_all]
    intro i
    by_cases h₁ : i∈I
    · have p : 0<coef (Q x₀) I i := by simp [he,coef_diag hu,h₁,hu i]
      filter_upwards [(contDiffAt_pi.mp (coef_cda hq h.reg) i).continuousAt.eventually
        (lt_mem_nhds p)] with _ q _
      exact q
    exact Eventually.of_forall fun _ e => (h₁ e).elim
  have hg : ∀ᶠ e in 𝓝 x₀, ∀ i∉I, 0<1-act (Q e) (aimed (Q e) I (A e)) i := by
    rw [eventually_all]
    intro i
    by_cases h₁ : i∉I
    · have hp := h.dn
      rw [he] at hp
      have p : 0<1-act (Q x₀) (aimed (Q x₀) I (A x₀)) i := by
        rw [he,diag_aim hu hv h₁ ht hp]
        exact one_div_pos.mpr hp
      have hc := act_cda hq (P:=fun e => aimed (Q e) I (A e)) (aimed_cda hq ha h) i
      filter_upwards [(continuousAt_const.sub hc.continuousAt).eventually (lt_mem_nhds p)] with _ q _
      exact q
    exact Eventually.of_forall fun _ e => (h₁ e).elim
  refine ⟨fly_cda hq ha hd hx h (by simp [hz]),?_⟩
  filter_upwards [hn,hg,next_axis hq ha.t h,wave_tube hd hf hb hx hz] with e h₁ h₂ h₃ h₄
  exact ⟨h₃,h₁,h₂,fun _ h => (h₄ _ h).1,fun _ h => (h₄ _ h).2.1,fun _ h => (h₄ _ h).2.2⟩

end PL01.Family.Coin.Fixed.Core.Saddle
