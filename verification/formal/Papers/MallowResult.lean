import Papers.MallowPolicy
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.SevenPlace
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Scheme Oracle PL01.Family.Bounds
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {x y w z : E}

def Outcome (F : Smooth E) (u x y : E) :=
  Read F tol 0 u ∧
    ((25/1000000≤‖u‖^2 ∧ x=u ∧ y=u) ∨
    (‖u‖^2<25/1000000 ∧
      ∃ v w : E, Read F tol ((plan false).α • u) v ∧ Read F tol ((plan true).α • u) w ∧
        x=(plan false).c • u+(plan false).b • v ∧ y=(plan true).c • u+(plan true).b • w))

lemma included (H : Outcome F w x y) : Inexact F tol (s^3) exactPlan w x y := by
  refine ⟨H.1,?_⟩
  obtain ⟨h₁,h₂,hc,hb,_⟩ := digits
  rcases H.2 with ⟨hu,hx,hy⟩ | ⟨hu,v,t,hv,ht,hx,hy⟩
  · exact .inl ⟨by unfold s;nlinarith [norm_nonneg w],hx,hy⟩
  rw [hx,hy]
  exact .inr ⟨by unfold s;nlinarith [norm_nonneg w],
    Perturbed.rounded (plan false) h₁ hc hb hv,
    Perturbed.rounded (plan true) h₂ hc hb ht⟩

theorem upper (hf : ConvexPL μ F) (hn : F.f 0=1) (H : Outcome F w x y) :
    (3*F.f x+F.f y)/4 < ceiling := by
  have hi := valid_data.robust hf hn (by norm_num [tol] : 0≤ tol) (by norm_num [tol,s])
    (included H)
  apply hi.trans_lt
  have h := digits.2.2.2.2.1
  rw [← pow_mul,← pow_mul] at h
  exact h

theorem deterministic_lower [FiniteDimensional ℝ E] (M : Alg E)
    (hd : Module.finrank ℝ (Submodule.span ℝ {M []})+5 ≤ Module.finrank ℝ E) :
    ∃ F : Smooth E, ConvexPL μ F ∧ F.f 0=1 ∧ floor<F.f (query F M 2) := by
  obtain ⟨G,hg,h₀,hv⟩ := unit_lower M valid_data.tiny hd
  rw [← pow_mul,show 3*2=(6:ℕ) from rfl] at hg
  exact ⟨G,valid_data.convex.mpr hg,h₀,digits.2.2.2.2.2.trans_le hv⟩

theorem gap : ceiling+0.00000000261608690945=floor := by norm_num [ceiling,floor]

end PL01.Family.Coin.SevenPlace
