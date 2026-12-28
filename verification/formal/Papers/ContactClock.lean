import Papers.ContactPeriod
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

lemma close_curve {a b : ℝ} (h : a<b) (hc : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t∈Ioo a b, HasDerivAt f (g t) t) :
    ∀ t∈Icc a b, HasDerivWithinAt f (g t) (Icc a b) t := by
  have hx : DifferentiableOn ℝ f (Ioo a b) :=
    fun _ hu => (hd _ hu).differentiableAt.differentiableWithinAt
  intro t ht
  rcases ht.1.eq_or_lt with e|e
  · subst t
    have h1 := Ioo_mem_nhdsGT h
    have hh := hg _ (left_mem_Icc.mpr h.le)
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hx
      ((hc _ (left_mem_Icc.mpr h.le)).mono Ioo_subset_Icc_self) h1
      ((hh.mono_of_mem_nhdsWithin (mem_of_superset h1 Ioo_subset_Icc_self)).tendsto.congr'
        ((show ∀ᶠ u in 𝓝[>] a, u ∈ Ioo a b from h1).mono fun _ hu => (hd _ hu).deriv.symm))).mono
        Icc_subset_Ici_self
  rcases ht.2.eq_or_lt with rfl|d
  · have h1 := Ioo_mem_nhdsLT h
    have hh := hg _ (right_mem_Icc.mpr h.le)
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv hx
      ((hc _ (right_mem_Icc.mpr h.le)).mono Ioo_subset_Icc_self) h1
      ((hh.mono_of_mem_nhdsWithin (mem_of_superset h1 Ioo_subset_Icc_self)).tendsto.congr'
        ((show ∀ᶠ u in 𝓝[<] t, u ∈ Ioo a t from h1).mono fun _ hu => (hd _ hu).deriv.symm))).mono
        Icc_subset_Iic_self
  exact (hd _ ⟨e,d⟩).hasDerivWithinAt

namespace Seed
variable (B : Seed p ℓ β L)
def clock (u : ℝ) := (B.arc u).time p ℓ
def angle := Function.invFunOn B.clock (Icc (-B.z) B.z)

lemma zle : -B.z ≤ B.z := by linarith [B.run.hz]
lemma undo (h : s∈Icc (-B.z) B.z) : B.angle (B.clock s)=s :=
  B.increasing.injOn.leftInvOn_invFunOn h

lemma read_angle (h : t∈Icc B.A B.M) :
    B.angle t∈Icc (-B.z) B.z ∧ B.clock (B.angle t)=t := by
  have hc : ContinuousOn B.clock (Icc (-B.z) B.z) :=
    fun _ hu => (B.dtime (B.run.inside_arc hu)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc B.zle hc
    (show t∈Icc (B.clock (-B.z)) (B.clock B.z) from h)
  rw [← e,B.undo hu]
  exact ⟨hu,rfl⟩

lemma angle_cont : ContinuousOn B.angle (Icc B.A B.M) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  have hc : ContinuousOn B.clock (Icc (-B.z) B.z) :=
    fun _ hu => (B.dtime (B.run.inside_arc hu)).continuousAt.continuousWithinAt
  refine ⟨B.clock '' (Icc (-B.z) B.z ∩ C),
    ((isCompact_Icc.inter_right hC).image_of_continuousOn (hc.mono inter_subset_left)).isClosed,?_⟩
  ext t
  constructor
  · rintro ⟨h,ht⟩
    exact ⟨⟨_,⟨(B.read_angle ht).1,h⟩,(B.read_angle ht).2⟩,ht⟩
  rintro ⟨⟨u,⟨hu,hc⟩,rfl⟩,ht⟩
  exact ⟨by rw [mem_preimage,B.undo hu];exact hc,ht⟩

lemma inside (ht : t∈Ioo B.A B.M) : B.angle t∈Ioo (-B.z) B.z := by
  obtain ⟨h,e⟩ := B.read_angle (Ioo_subset_Icc_self ht)
  constructor
  · exact h.1.lt_of_ne (fun z => ht.1.ne ((congrArg B.clock z).trans e))
  exact h.2.lt_of_ne (fun z => ht.2.ne (e.symm.trans (congrArg B.clock z)))

lemma angle_deriv (h : t∈Ioo B.A B.M) :
    HasDerivAt B.angle (B.S (B.angle t)/w (B.angle t))⁻¹ t :=
  HasDerivAt.of_local_left_inverse (B.angle_cont.continuousAt (Icc_mem_nhds h.1 h.2))
    (B.dtime (B.run.inside_arc (Ioo_subset_Icc_self (B.inside h)))) (B.faster (B.inside h)).ne'
    (eventually_of_mem (Icc_mem_nhds h.1 h.2) (fun _ hv => (B.read_angle hv).2))
end Seed
end PL01.Family.PG.Transfer
