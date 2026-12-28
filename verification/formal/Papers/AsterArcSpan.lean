import Papers.AsterDeriv
import Papers.AsterRank
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

lemma clock_open (hr : 0<r) (hl : s≤x) (hu : y≤r) (ht : r*t∈Ioo x y) :
    t∈Ioo (s/r) 1 := by
  rw [mem_Ioo,div_lt_iff₀ hr,mul_comm t]
  refine ⟨hl.trans_lt ht.1,?_⟩
  exact lt_of_mul_lt_mul_left (by rw [mul_one];exact ht.2.trans_le hu) hr.le

namespace Roll
variable (F : Roll s r U W Ω)
include F

lemma subarc (ha : 0<a) (hl : s≤x) (hu : y≤r)
    (hm : StrictMonoOn (fun t => W t 1) (Ioo x y)) (ht : r*t∈Ioo x y) :
    ((F.law ha).law 1).μ.support∈𝓝 t := by
  have hc : Continuous (fun t : ℝ => r*t) := continuous_const.mul continuous_id'
  have he : {u | r*u∈Ioo x y}∈𝓝 t := hc.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  refine mem_of_superset he ?_
  intro u hx
  apply F.support_inside ha 1 (clock_open F.pos hl hu hx)
  have hy : {v | r*v∈Ioo x y}∈𝓝[>] u :=
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt (Ioo_mem_nhds (show r*u∈Ioo x y from hx).1
      (show r*u∈Ioo x y from hx).2))
  filter_upwards [hy,self_mem_nhdsWithin] with v hv hv'
  exact hm hx hv (mul_lt_mul_of_pos_left hv' F.pos)

lemma sees (ha : 0<a) (P : Law a) (d : ℝ) {I : Lens} (H : I.Ready)
    (hl : s≤I.lo) (hu : I.hi≤r) (hd : 0<I.D 1) (hne : I.lo<I.hi)
    (hw : EqOn W I.mass (Ioo I.lo I.hi)) (ho : EqOn Ω I.thick (Ioo I.lo I.hi)) :
    I.D∈Coin.visible P (F.law ha) d (s/r) ∧ I.Z∈Coin.visible P (F.law ha) d (s/r) := by
  apply H.independent hne
  have hm : StrictMonoOn (fun t => W t 1) (Ioo I.lo I.hi) := by
    intro x hx y hy he
    simp only [hw hx,hw hy]
    exact H.arc.strict H.pos hd I.Z ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ he
  intro t ht
  have he := mul_div_cancel₀ t F.pos.ne'
  have h' : r*(t/r)∈Ioo I.lo I.hi := by rwa [he]
  have hh := F.step_mem ha P d (clock_open F.pos hl hu h') (F.subarc ha hl hu hm h')
  simp only [step,he,hw ht,ho ht] at hh
  exact hh
end Roll

end PL01.Family.TwoQuery.Pattern
