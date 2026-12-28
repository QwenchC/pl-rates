import Papers.PalmVault
import Papers.PalmHigh
import Papers.PalmContinuous
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Haven
variable (f : Haven E q ε ξ ω R)

def normal (X Y U : E) : Prop :=
  ∀ T : E, ‖T-f.A‖ ≤ R → ⟪f.A,f.A⟫ ≤ ⟪f.A,T⟫ → ⟪X-Y+U,T-Y⟫ ≤ 0
structure ModelAt (δ : ℝ) (F : Smooth E) : Prop where
  dp : 0<δ
  eq : δ^2=ε
  m : Model ε F
  sol : Solution (f.vault δ) F

variable {f : Haven E q ε ξ ω R}
namespace ModelAt
variable (run : f.ModelAt δ F)
include run
theorem hit (h : f.Site Y i r) (hn : f.normal X Y (f.mix i r)) :
    F.f (δ • X)=level ε (f.pay Y i r)+‖δ • X-δ • Y‖^2/2 ∧ F.g (δ • X)=δ • X-δ • Y := by
  apply run.sol.hit (f.legal_tip h.legal)
  rintro _ ⟨e,χ,t,hχ,hb,ht,rfl⟩
  have hv := hn _ (hb _ ht) (hχ.side _ ht)
  rw [inner_add_left] at hv
  have he : f.plane i r ∈ f.menu := Or.inr (Or.inl ⟨i,h.unit,r,h.range,rfl⟩)
  have hh := hχ.cut t ht (f.mix i r) (f.plane i r).2 he
  have hs : f.pay Y i r=(f.plane i r).2-⟪f.mix i r,Y⟫ := rfl
  simp only [zero_smul,add_zero,←smul_sub,real_inner_smul_left,real_inner_smul_right]
  rw [hs,level]
  rw [inner_sub_right (f.mix i r)] at hv
  rw [←mul_assoc δ,←sq,run.eq]
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos f.law.ep.le hv]

def price (q : Data) (ε ξ : ℝ) := 1-ε*(q.cost+30*ξ)
theorem guard (h : q.Root s u y) (X : E) :
    price q ε ξ-δ*⟪f.grad s u y,X⟫ ≤ F.f X := by
  have hb : f.bill s u y ∈ f.menu := Or.inr (Or.inr ⟨s,u,y,h,rfl⟩)
  let G := f.grad s u y
  have hw : ∀ w ∈ f.vault δ, 1+ε*(-(q.cost+30*ξ)+⟪G,G⟫/2)-⟪δ • G,w.1⟫ ≤ w.2 := by
    rintro _ ⟨e,χ,t,hχ,_,ht,rfl⟩
    have hc := hχ.cut t ht G (-(q.cost+30*ξ)+⟪G,G⟫/2) hb
    rw [real_inner_smul_left,real_inner_smul_right]
    rw [←mul_assoc δ,←sq,run.eq]
    linarith only [hc]
  have hx := run.sol.guard _ _ hw X
  rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,run.eq,real_inner_self_eq_norm_sq] at hx
  change price q ε ξ-δ*⟪G,X⟫ ≤ _
  rw [price]
  linarith only [hx]
end ModelAt

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family

