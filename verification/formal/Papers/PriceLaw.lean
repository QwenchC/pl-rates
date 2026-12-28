import Papers.PriceCost
import Papers.PriceMatrix
import Papers.PriceSmooth
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}


structure Interior (B : Seed p ℓ β L) (T : ℝ → ℝ) (c : ℝ) : Prop where
  room : ∀ t∈B.arcSet,B.Room T c t
  drop : ∀ t∈B.arcSet,0≤B.drop T c t
  ps : ∀ t∈B.arcSet,B.good T c t
  cont : ContinuousOn (B.out T c) B.arcSet

def integral (B : Seed p ℓ β L) (T : ℝ → ℝ) (k : ℝ) :=
  ∫ t in (-B.z)..B.z,(1-B.S t)*(B.scaleM T k t*B.j T t)

namespace Interior
variable (H : B.Interior T c)
include H
lemma signs (hk : 0<k) (ht : t∈B.arcSet) (hs : 0<B.S t) :
    (B.flow k).Signs (B.book T c k) ℓ c t := by
  have e := H.room t ht
  have hp := (e.pos_scale hk).le
  exact ⟨mul_nonneg hp e.j_pos,mul_nonneg hp (e.pos_out (H.drop t ht)),
    mul_nonneg hp (H.drop t ht),e.incoming k hs,e.outgoing k hs,e.cost k hs,
    e.matrix k hs (H.ps _ ht)⟩

lemma regular (k : ℝ) : (B.flow k).Regular (B.book T c k) (-B.z) B.z := by
  have hc : ContinuousOn (B.scaleM T k) B.arcSet :=
    fun t ht => ((H.room t ht).sc k).continuousWithinAt
  have hj : ContinuousOn (B.j T) B.arcSet :=
    fun t ht => (H.room t ht).jc.continuousWithinAt
  exact ⟨hc.mul H.cont,hc.mul hj,
    fun _ ht => ((H.room _ ht).gamma_cont k).continuousWithinAt⟩

lemma cap (k : ℝ) (h : B.integral T k≤x) :
    (B.flow k).Cap (B.book T c k) (-B.z) B.z x :=
  Modes.cap B.span (fun _ ht => (B.cont_S ht).continuousWithinAt) (H.regular k).cj h

omit H in
lemma tail (k : ℝ) (h : ∀ t∈B.arcSet,B.drop T c t=0) :
    ∀ t∈Ioc (-B.z) B.z,(B.book T c k).D t=0 := by
  intro t ht
  simp only [book,h t (Ioc_subset_Icc_self ht),mul_zero]

lemma mass (k : ℝ) (h : B.S (-B.z)=0) :
    Tendsto (fun t => (B.book T c k).M t*B.S t) (𝓝[>] (-B.z)) (𝓝 k) := by
  have e := H.room _ B.first_mem
  have hc : B.coin T (-B.z)=1 := by
    rw [coin,U,h,zero_mul,add_zero,div_self e.rv_pos.ne']
  have hx := ((B.dflux k B.first_mem).continuousAt.mul e.cc).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (-B.z)))
  simp only [Pi.mul_apply,B.flux_init,hc,mul_one] at hx
  apply hx.congr'
  filter_upwards [Ioc_mem_nhdsGT B.span] with t ht
  have := (B.run.strict t ht).1
  simp only [Pi.mul_apply,book,charge,flow]
  field_simp
end Interior
end Seed
end PL01.Family.PG.Transfer
