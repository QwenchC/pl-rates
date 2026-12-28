import Papers.WeaveInterior
import Papers.WeaveBudget
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable {B : Seed p ℓ β L}

open PL01.Family.PG.Action

open Mirror.Weave
variable {T : ℝ → ℝ}
namespace Radial
theorem back_upper (D : B.Radial) (H : B.Interior T (B.blend T))
    (hd : Tail B T (B.blend T)) : Upper p ℓ β (1/L) := by
  obtain ⟨C,hc,he⟩ := B.uniform
  have ht := H.room _ B.last_mem
  have ht' := B.run.hz.trans_le ht.high
  have hr := D.large ht'
  have hp := D.small ht'
  let c := B.blend T
  let A := B.book T c L
  have h1 := B.s_pos.trans hr
  have hv : c*B.z<B.v := D.v.symm ▸ mul_lt_of_lt_one_left B.run.hz hp
  have u : (B.flow L).Round A p ℓ β L (B.S (-B.z)) (B.S B.z) c C (-B.z) B.z :=
    ⟨B.span,hc,B.run.hl,B.run.lt,B.high,B.lp,D.pos,
     (B.run.s_max B.first_mem).trans_lt hr,B.s_pos,D.unit,hr,hp,ht.strict B.s_pos ht' B.lp,D.split H,D.left_K,
     by linarith only [D.stopX],rfl,D.initT,dx,D.dy,B.income_init L,
     (B.ks L).trans D.flux,rfl,D.lastT,D.xend,D.yend,B.same_box L,D.energy,
     fun t ht => ⟨B.at_point B.lp ht (D.positive ht) D.unit h1 hp.le hv (he t ht),
       H.signs B.lp ht (D.positive ht)⟩,fun _ ht => B.t_bound L ht⟩
  exact u.backed ((H.room _ B.first_mem).ratio_end D.pos B.lp).2
    (fun _ h => sign_rule H hd B.lp (Ioc_subset_Icc_self h)) (H.regular L)
end Radial

namespace Straight
theorem back_upper (D : B.Straight) (H : B.Interior T 1) (hd : Tail B T 1) :
    Upper p ℓ β (1/L) := by
  obtain ⟨C,hc,he⟩ := B.uniform
  let A := B.book T 1 B.initial
  have hE := (H.room _ B.last_mem).ratio_end B.s_pos (kpos (B:=B))
  have u : (B.flow B.initial).Flat A p ℓ β L B.lineFactor B.initial B.penalty
      B.finalRate C (-B.z) B.z := by
    refine ⟨B.span,hc,B.run.hl,D.bp,B.high,B.lp,line_pos,penalty_pos,hE.1.le,
      hE.2.trans lowerK,B.s_pos,D.unit,D.gap,D.endX,D.endY,D.end1,D.end2,D.bal1,D.bal2,
      ?_,rfl,⟨B.F B.z/B.h,div_pos (B.f_pos B.last_mem) D.hp,D.rate,rfl,D.price_K⟩,
      D.energy,?_,D.limitS,D.limitT,D.limitX,D.limitY,ratio,mass,H.mass _ D.zero,?_,?_⟩
    · simp only [lineFactor,flow]
      ring
    · intro t ht
      have h := Ioc_subset_Icc_self ht
      exact ⟨B.at_point kpos h (B.run.strict t ht).1 D.unit zero_lt_one le_rfl
        (by rw [one_mul];exact D.v) (he t h),H.signs kpos h (B.run.strict t ht).1⟩
    · simpa only [B.income_init] using!
        (B.dincome B.initial B.first_mem).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s:=Ioi (-B.z)))
    simpa only [B.same_box] using!
      (B.dbox B.initial B.first_mem).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (-B.z)))
  exact u.backed (fun _ h => sign_rule H hd kpos (Ioc_subset_Icc_self h)) (H.regular _)
end Straight
end Seed
end PL01.Family.PG.Transfer
