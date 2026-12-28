import Papers.RadialStops
/-! Inverse parametrizations and the derivative in the inverse stepsize. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

structure Reads (f : ℝ → ℝ) (a b t : ℝ) : Prop where
  inj : InjOn f (Icc 0 t)
  cont : ContinuousOn f (Icc 0 t)
  onto : ∀ x∈Icc a b, ∃ z∈Icc (0:ℝ) t, f z=x

def read (f : ℝ → ℝ) (t x : ℝ) := Function.invFunOn f (Icc 0 t) x

namespace Reads
variable (m : Reads f a b t)
include m
lemma undo (h : z∈Icc (0:ℝ) t) : read f t (f z)=z := m.inj.leftInvOn_invFunOn h

lemma at_point (hx : x∈Icc a b) : read f t x∈Icc (0:ℝ) t ∧ f (read f t x)=x := by
  obtain ⟨z,hz,e⟩ := m.onto x hx
  rw [← e,m.undo hz]
  exact ⟨hz,rfl⟩

lemma continuous : ContinuousOn (read f t) (Icc a b) := by
  rw [continuousOn_iff_isClosed]
  intro B hb
  refine ⟨f '' (Icc 0 t ∩ B),((isCompact_Icc.inter_right hb).image_of_continuousOn
    (m.cont.mono inter_subset_left)).isClosed,?_⟩
  ext x
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨⟨_,⟨(m.at_point hx).1,h⟩,(m.at_point hx).2⟩,hx⟩
  rintro ⟨⟨z,⟨hz,hb⟩,rfl⟩,hx⟩
  exact ⟨by rw [mem_preimage,m.undo hz];exact hb,hx⟩

lemma curve (hc : ContinuousOn g (Icc 0 t)) (e : ∀ x∈Icc a b, X x=g (read f t x)) :
    ContinuousOn X (Icc a b) :=
  (hc.comp m.continuous (fun _ h => (m.at_point h).1)).congr (fun x h => e x h)

lemma derive (hx : x∈Ioo a b) (ez : read f t x=z)
    (hf : HasDerivAt f u z) (hne : u≠0) (hg : HasDerivAt g v z)
    (e : ∀ y∈Icc a b, X y=g (read f t y)) :
    HasDerivAt X (v*u⁻¹) x := by
  have hv := Icc_mem_nhds hx.1 hx.2
  have h := HasDerivAt.of_local_left_inverse (m.continuous.continuousAt hv)
    (by rw [ez];exact hf : HasDerivAt f u (read f t x)) hne
    (eventually_of_mem hv (fun _ h => (m.at_point h).2))
  rw [← ez] at hg
  exact (hg.comp x h).congr_of_eventuallyEq (eventually_of_mem hv e)
end Reads

structure Derivative (L : ℝ → ℝ) (β E Y : ℝ) : Prop where
  der : ∃ d : ℝ, HasDerivAt L d β ∧ 2*E*d=1-Y

lemma Change.derive (H : Change f g z r y) (M : Reads f a b t)
    (hx : x∈Ioo a b) (ez : read f t x=z) (e : ∀ v∈Icc a b,X v=g (read f t v)) :
    Derivative X x r y := by
  obtain ⟨u,v,hf,hg,hu,h⟩ := H.valid
  exact ⟨_,M.derive hx ez hf hu.ne' hg e,by rw [← mul_assoc,h,mul_inv_cancel_right₀ hu.ne']⟩

lemma Change.derive_neg (H : Change (-f) (-g) z r y) (M : Reads f a b t)
    (hx : x∈Ioo a b) (ez : read f t x=z) (e : ∀ v∈Icc a b,X v=g (read f t v)) :
    Derivative X x r y := by
  obtain ⟨u,v,hf,hg,hu,h⟩ := H.valid
  have hf' : HasDerivAt f (-u) z := by simpa using hf.neg
  have hg' : HasDerivAt g (-v) z := by simpa using hg.neg
  refine ⟨_,M.derive hx ez hf' (neg_ne_zero.mpr hu.ne') hg' e,?_⟩
  rw [inv_neg,neg_mul_neg,← mul_assoc,h,mul_inv_cancel_right₀ hu.ne']
end PL01.Family.PG.Transfer
