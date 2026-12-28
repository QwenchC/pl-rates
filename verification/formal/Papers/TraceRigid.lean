import Papers.ArcForm
/-! One constant orthonormal frame throughout a contact interval. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
namespace Trace
variable (H : Trace P δ)
variable {A B : E × ℝ}
open scoped Classical
variable {Λ : Finset (E × ℝ)}
open Anchor (bar)
namespace Slide
variable {H : Trace P δ} (G : H.Slide A a b)
include G
variable [FiniteDimensional ℝ E]


omit [FiniteDimensional ℝ E] in
lemma preimage (ht : t ∈ Ioo (H.τ a) (H.τ b)) : ∃ s ∈ Ioo a b, H.τ s=t := by
  obtain ⟨s,⟨hs,hv⟩,e⟩ := H.onto (G.sub (left_mem_Icc.mpr G.ord)) (G.sub (right_mem_Icc.mpr G.ord))
    G.ord (Ioo_subset_Icc_self ht)
  exact ⟨s,⟨hs.lt_of_ne (fun h => ht.1.ne ((congrArg H.τ h).trans e)),
    hv.lt_of_ne (fun h => ht.2.ne (e.symm.trans (congrArg H.τ h)))⟩,e⟩

lemma agree (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (ht : H.τ u < H.τ b)
    (hq : H.τ v < H.τ b) : H.first A u=H.first A v ∧ H.second A u=H.second A v := by
  wlog huv : u ≤ v generalizing u v
  · obtain ⟨e,f⟩ := this hv hu hq ht (le_of_not_ge huv)
    exact ⟨e.symm,f.symm⟩
  obtain ⟨h1,h2⟩ := G.regular hu.1 hv.2 hq
  have h : ∀ᵐ s : ℝ, s ∈ Ioo u v → H.Turn A s := by
    filter_upwards [G.turn] with s hs hi
    have h' := Ioo_subset_Ioo hu.1.le hv.2.le hi
    exact hs h' ((H.increasing (G.sub (Ioo_subset_Icc_self h')) (G.sub (Ioo_subset_Icc_self hv))
      hi.2.le).trans_lt hq)
  exact ⟨h1.constant huv (h.mono fun _ e f => (e f).rigid.1),
    h2.constant huv (h.mono fun _ e f => (e f).rigid.2)⟩

lemma axis : ∃ x y : E, Ortho x y ∧ ∀ s ∈ Ioo a b, H.τ s < H.τ b →
    H.V s=velocity P.a P.l (H.D A) x y (H.τ s) := by
  obtain ⟨t,ht⟩ := exists_between G.dur
  obtain ⟨u,hu,rfl⟩ := G.preimage ht
  refine ⟨H.first A u,H.second A u,(G.frame hu ht.2).spin_pair _,?_⟩
  intro s hs hq
  obtain ⟨e,f⟩ := G.agree hu hs ht.2 hq
  rw [e,f]
  exact (undo (H.phase A s) (H.Mdir A s) (H.V s)).2.symm

lemma reg_curve (ho : Ortho x y) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b)
    (ht : H.τ v < H.τ b) :
    Regular (fun s => H.Y s-stroke P.a P.l (H.D A) x y (H.τ s)) u v := by
  have hl : LipschitzOnWith 1 (stroke P.a P.l (H.D A) x y) (Icc (H.τ u) (H.τ v)) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := velocity P.a P.l (H.D A) x y)
    · intro t h
      have hp := (H.positive_time (G.toMoving.open_in hu)).trans_le h.1
      exact (d_stroke (show Interior P.a P.l (H.D A) t from
        ⟨P.hl,P.ha,hp,(mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ (h.2.trans_lt ht) hp.le (by decide : 2≠0))
          (mul_pos (P.hl.trans_lt P.ha) (sub_pos.mpr P.ha))).trans_le G.bound⟩) x y).hasDerivWithinAt
    intro t _
    exact show ‖velocity P.a P.l (H.D A) x y t‖ ≤ (1:ℝ) from (velocity_unit ho _ _ _ _).le
  have hi : Icc u v ⊆ H.I := (Icc_subset_Icc hu.1.le hv.2.le).trans G.sub
  refine ⟨_,(H.ly.mono hi).sub (hl.comp (H.ltau.mono hi) ?_)⟩
  exact fun _ h => ⟨H.increasing (G.sub (Ioo_subset_Icc_self hu)) (hi h) h.1,
    H.increasing (hi h) (G.sub (Ioo_subset_Icc_self hv)) h.2⟩

end Slide

end Trace

end PL01.Family.Interp.Billiard
