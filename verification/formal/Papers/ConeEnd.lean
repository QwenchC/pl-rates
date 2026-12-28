import Family.Zigzag
/-! Comparison of every remaining secant with the tangent sector. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}

lemma last_align (D : Tail E κ r) (hn : D.N=1) {u : E × ℝ} (hu : u ∈ D.K) :
    Aligned κ D.C.V u (D.endPt,0) := by
  have hE : (D.endPt,0) ∈ D.edge.graph := D.edge_end ▸ D.edge.right
  by_cases h : u ∈ D.edge.graph
  · exact D.edge.align h hE (D.nonneg hu)
  have hf := hu.resolve_right h
  have hw := D.front hf h
  obtain ⟨i,hi,_⟩ := D.C.pos_block hf.1 (D.wpos.trans hw)
  have h0 : i=0 := by
    by_contra h0
    have hN : D.N ≤ i := hn ▸ Nat.one_le_iff_ne_zero.mpr h0
    exact hw.not_ge ((D.C.interval _ _ hi).2.trans
      (pow_le_pow_of_le_one D.C.ratio.le D.C.ratio'.le hN))
  subst i
  have ht : D.C.data D.N ∈ D.C.block 0 := by rw [hn];exact D.C.right 0
  have he : (D.C.data D.N).2=D.w := D.C.scale D.N
  exact (D.C.align 0 u hi _ ht (he.le.trans hw.le)).trans D.C.pos
    (D.edge.align D.start_mem hE (by rw [he];exact D.wpos.le))

lemma secant (C : Pattern κ d r) (A : Axes E)
    {u : E × ℝ} (hu : u ∈ (C.cutTail A 1).K) {T : E} (ht : T ∈ C.sector A) :
    cos C.turn * ‖(C.cutTail A 1).endPt-u.1‖ ≤ ⟪T,(C.cutTail A 1).endPt-u.1⟫ := by
  let z := (C.cutTail A 1).endPt-u.1
  have hc : 0 ≤ cos C.turn := (cos_pos_of_mem_Ioo
    ⟨by linarith [C.turn_pos,pi_pos],C.turn_lt⟩).le
  have hf : Forward (C.sector A) (‖z‖ • T-cos C.turn • z) := by
    intro t h
    have hn : ‖t‖=1 := by obtain ⟨w,_,rfl⟩ := h;exact A.Tnorm w
    have he := real_inner_le_norm z t
    rw [hn,mul_one] at he
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left he hc,
      mul_le_mul_of_nonneg_left (C.sector_cos A ht h) (norm_nonneg z)]
  have h := (last_align (C.cutTail A 1) rfl hu).2 _ hf
  change 0 ≤ ⟪‖z‖ • T-cos C.turn • z,z⟫ at h
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  change cos C.turn * ‖z‖ ≤ ⟪T,z⟫
  rcases eq_or_ne z 0 with he|he
  · rw [he]; simp
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  linarith only [h]

end PL01.Family.Ties
