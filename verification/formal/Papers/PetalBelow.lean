import Papers.PetalPier
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

lemma endpoint_tests (M : Base a R r (1+d) x y z w T Y) (ha : 0<a) :
    Needs a R r d x y (a*(Planar.cost a w+z^2)) 0 0 0 0 := by
  have A := good_iff.mp (M.capX R ⟨M.Rpos,le_rfl⟩)
  have B := good_iff.mp (M.capY r ⟨M.rpos,le_rfl⟩)
  rw [M.tipX] at A
  rw [M.tipY] at B
  have h₀ : Planar.cost a r+x*(-1+(1+d)+x)+y*(0+y)≤Planar.cost a R := A.2.1
  have h₁ : Planar.cost a R+(-(1+d)-x+1)≤Planar.cost a r := B.1
  have h₂ : Planar.cost a w+z*(0+z)≤Planar.cost a R := A.2.2
  have h₃ : Planar.cost a w+z*(0+z)≤Planar.cost a r := B.2.2
  constructor
  · rw [merit,scale_eq,zero_div];linarith
  · unfold Planar.cost at h₂ ⊢
    field_simp at h₂ ⊢
    linarith
  · unfold Planar.cost at h₃ ⊢
    field_simp at h₃ ⊢
    linarith
  rw [offset,scale_eq,zero_div];linarith

lemma no_loss (hs : ∀ t∈Icc 0 R,t≤⟪G,T t⟫) : Limit T R G 0 := by
  intro u hu
  exact loss_nonpos hu.2 (fun _ ht => hs _ ⟨hu.1.trans ht.1,ht.2⟩)
namespace Landing
variable (E : Landing x y z k V b)
include E

lemma before (hR : R∈Icc 0 V) (u : ℝ) (hu : u≤R) :
    ‖port k b R u‖=1 ∧ ⟪g₀,port k b R u⟫=R ∧
    ⟪g₁ x y,port k b R u⟫=R ∧ R≤⟪g₂ z,port k b R u⟫ := by
  have h := hR.2.trans E.well.le
  rw [port,start_left hu,bow,join_left h,arr₀]
  have hz := E.height
  refine ⟨?_,turn_active (by rw [dot₀];rfl) (by rw [dot₀];rfl) _ _,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,turn_dot,turn,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    simp only [d₀,e₂,dot_point]
    have hc := cap_sq (v:=b) (t:=R) ⟨hR.1,h⟩
    rw [div_pow] at hc
    have he := E.width
    linear_combination (norm:=ring) hc - R^2*he
  · apply turn_active
    · rw [dot₁]
      change x*1+y*k=1
      rw [mul_one,E.cent]
    simp [dot₁,e₂,point]
  rw [dot₂,turn_component]
  change R≤z*(R*0+cap b R*1)
  have ht := cap_anti E.side hR.1 hR.2
  have hc : cap b V=V*(1/z) := by rw [← E.left,cap_reach E.side (by positivity)]
  rw [hc,← mul_div_assoc,mul_one] at ht
  linarith [(div_le_iff₀ hz).mp ht,hR.2]

lemma short_base (M : Base a R r (1+d) x y z w T Y) (ha : 0<a) (hr : r≤R) (hs : R≤V) :
    Base a R r (1+d) x y z w (track a R tip₀ (port k b R))
      (track a r (tip₁ d x y) (port k b R)) := by
  have f := E.before ⟨M.Rpos,hs⟩
  apply (endpoint_tests M ha).base _ _ ha E.pos (by field_simp)
  · exact ⟨⟨M.Rpos,E.cont _,fun t ht => (f t ht.2).1⟩,
      no_loss (fun t ht => ht.2.trans_eq (f t ht.2).2.1.symm),
      no_loss (fun t ht => ht.2.trans_eq (f t ht.2).2.2.1.symm),
      no_loss (fun t ht => ht.2.trans (f t ht.2).2.2.2)⟩
  exact ⟨⟨M.rpos,E.cont _,fun t ht => (f t (ht.2.trans hr)).1⟩,
    no_loss (fun t ht => (ht.2.trans hr).trans_eq (f t (ht.2.trans hr)).2.1.symm),
    no_loss (fun t ht => (ht.2.trans hr).trans_eq (f t (ht.2.trans hr)).2.2.1.symm),
    no_loss (fun t ht => (ht.2.trans hr).trans (f t (ht.2.trans hr)).2.2.2)⟩
end Landing

end PL01.Family.TwoQuery.Pattern
