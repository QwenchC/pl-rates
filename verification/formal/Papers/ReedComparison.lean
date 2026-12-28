import Papers.ReedBarrier
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

variable (H : Scope B c)
include H

lemma meet (A : Subsolution B c T t) (hn : t<0) (he : target B c t=T t) :
    deriv (target B c) t-deriv T t<0 := by
  have h₁ := H.law A.cell.mem
  rw [U,Seed.back,j,he] at h₁
  have h₂ : Ω p ℓ (target B c) t<Ω p ℓ T t := h₁.trans_lt (A.excess hn)
  rw [Ω,Ω,he] at h₂
  apply neg_of_mul_neg_left _ A.cell.hw.le
  linarith only [h₂]

lemma compare (K : Ready B c T) (ht : t∈Icc (-B.z) 0) : T t< target B c t := by
  have hb := K.1.trans_lt (H.higher (show (0:ℝ)∈Ico 0 B.z from ⟨le_rfl,B.run.hz⟩))
  have hd (s : ℝ) (hs : s∈Icc (-B.z) 0) :=
    (H.active (K.2 _ hs).cell.mem).smooth.hasDerivAt.sub (K.2 _ hs).cell.smooth.hasDerivAt
  apply sub_pos.mp
  refine backward (f:=fun s => target B c s-T s)
    (fun s hs => (hd s hs).continuousAt) (sub_pos.mpr hb) ?_ ht
  intro s hs he
  have h := sub_eq_zero.mp he
  have hn := hs.2.lt_of_ne (by rintro rfl;exact hb.ne h.symm)
  exact ⟨_,meet H (K.2 s hs) hn h,hd s hs⟩

theorem riccati : B.Ric (target B c) c := by
  refine ⟨fun _ ht => (H.active ht).smooth,fun _ ht => (H.active ht).pos,
    fun _ ht => (H.active ht).high,fun _ ht => (H.active ht).low,fun _ ht => H.law ht,?_⟩
  intro t ht
  rcases le_total 0 t with h|h
  · exact sub_nonneg.mp (H.right ht h)
  obtain ⟨T,K⟩ := ready H
  have hx : t∈Icc (-B.z) 0 := ⟨ht.1,h⟩
  have h₁ := K.2 t hx
  have hv := lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos H.cp.le h) B.vp'
  exact h₁.ps.trans (up_total h₁.cell hv (compare H K hx)).le

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
