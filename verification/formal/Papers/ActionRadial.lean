import Papers.ActionEndValue
import Papers.ContactAttain
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β : ℝ} {x y z : E}
variable {K L α c w a b m δ J M d ρ r T e g ξ j df : ℝ} {X Y P Z : E} {U : State}


lemma reduce_upper (hℓ : -1≤ℓ) (he : ℓ<1) (hL : 0<L)
    (H : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
      ∀ B : Model E p ℓ β,L^2*B.F 0≤B.F B.jump) : Transfer.Upper p ℓ β (1/L) := by
  intro E i1 i2 i3 A hd x y h
  obtain ⟨S,hf,hg⟩ := Sector.separate hd.low he.le y
  let T : Model E p ℓ β := ⟨A,hd,hℓ,he,x,y,h,S,hf,hg⟩
  have hz := H E T
  rw [T.at_zero,T.at_jump] at hz
  change L^2*A.F y≤A.F x at hz
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hL),mul_comm]
  exact hz

namespace Radial
variable {q ζ W D Jx Je : ℝ} {F : ℝ → State} {R l u : ℝ → ℝ} {C : ℝ}
variable (hc : Chart p ℓ a b F R l u C)
variable (h0 : Initial ℓ β (R a) L α c w J M (F a))
variable (h1 : Terminal ℓ β (R b) L ρ c w q ζ W D Jx Je (F b))
include hc h0 h1

theorem estimate (B : Model E p ℓ β) (hab : a≤b) (hi : 1+p*(F b).I=L^2) :
    L^2*B.F 0≤B.F B.jump := by
  have S := h1.edge B
  have hx := B.segment B.target (show ρ∈Icc (0:ℝ) 1 from ⟨h1.pp.le,h1.pe.le⟩)
  apply h1.result B hi
  exact (B.chart hc S _).full hab hx (fun _ hz => sub_nonneg.mpr (h0.start_bound B S hz))

theorem upper (hab : a≤b) (hi : 1+p*(F b).I=L^2) (hl : -1≤ℓ) :
    Transfer.Upper p ℓ β (1/L) :=
  reduce_upper hl h1.low (h0.scale.symm ▸ mul_pos h0.ak h0.aa)
    (fun _ _ _ _ B => estimate hc h0 h1 B hab hi)
end Radial
end PL01.Family.PG.Action
