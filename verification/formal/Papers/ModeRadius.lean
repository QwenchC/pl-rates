import Papers.ModeRadPay
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable {B : Seed p ℓ β L}

open PL01.Family.PG.Action
namespace Radial
variable (D : B.Radial)
variable {A : Ledger} {c : ℝ}
include D


lemma left_K : L=(B.flow L).K (-B.z)*B.S (-B.z) := by
  simp only [flow,B.flux_init,div_mul_cancel₀ _ D.pos.ne']
lemma initT : (B.flow L).t (-B.z)= -B.S (-B.z) := by
  simp only [flow,D.v,neg_mul,neg_div,mul_div_cancel_left₀ _ B.run.hz.ne']
lemma lastT : (B.flow L).t B.z=B.S B.z := by
  simp only [flow,D.v,mul_div_cancel_left₀ _ B.run.hz.ne']

structure Legal (B : Seed p ℓ β L) (A : Ledger) (c : ℝ) : Prop where
  paid : A.M B.z<(B.flow L).K B.z
  split : c*(B.flow L).mass A L (B.S B.z) B.z=
    L+B.S B.z*(1-B.S B.z)*(B.flow L).tail A B.z
  localSigns : ∀ t∈B.arcSet,(B.flow L).Signs A ℓ c t
  reg : (B.flow L).Regular A (-B.z) B.z
  cap : (B.flow L).RoundBudget A L (B.S B.z) (-B.z) B.z

variable (H : Legal B A c)
include H
lemma range : B.S B.z<c ∧ c<1 := by
  have ep : 0<(B.flow L).tail A B.z := sub_pos.mpr H.paid
  have a := mul_pos (sub_pos.mpr D.unit) ep
  have wp : 0<(B.flow L).mass A L (B.S B.z) B.z := add_pos B.lp a
  have he := H.split
  rw [Modes.mass] at he wp
  constructor
  · apply lt_of_mul_lt_mul_right _ wp.le
    linarith only [he,mul_lt_of_lt_one_left B.lp D.unit]
  apply lt_of_mul_lt_mul_right _ wp.le
  linarith only [he,mul_lt_of_lt_one_left a D.unit]

theorem upper : Upper p ℓ β (1/L) := by
  obtain ⟨C,hc,he⟩ := B.uniform
  obtain ⟨hr,hp⟩ := D.range H
  have h1 := B.s_pos.trans hr
  have hv : c*B.z<B.v := D.v.symm ▸ mul_lt_of_lt_one_left B.run.hz hp
  have u : (B.flow L).Round A p ℓ β L (B.S (-B.z)) (B.S B.z) c C (-B.z) B.z :=
    ⟨B.span,hc,B.run.hl,B.run.lt,B.high,B.lp,D.pos,
     (B.run.s_max B.first_mem).trans_lt hr,B.s_pos,D.unit,hr,hp,H.paid,H.split,D.left_K,
     by linarith only [D.stopX],rfl,D.initT,dx,D.dy,B.income_init L,
     (B.ks L).trans D.flux,rfl,D.lastT,D.xend,D.yend,B.same_box L,D.energy,
     fun t ht => ⟨B.at_point B.lp ht (D.positive ht) D.unit h1 hp.le hv (he t ht),
       H.localSigns t ht⟩,fun _ ht => B.t_bound L ht⟩
  exact u.upper H.cap H.reg
end Radial
end Seed
end PL01.Family.PG.Transfer
