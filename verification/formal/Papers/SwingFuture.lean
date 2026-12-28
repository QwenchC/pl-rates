import Papers.SwingPast
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

variable {i j : ℕ} {u : E × ℝ}

lemma aheadSigns (hu : u∈(O.C.chain D).block j) (hij : i≤j) :
    O.X D i u.1≤0 ∧ O.Y D i u.1≤0 := by
  let S := O.C.chain D
  let A := O.C.basis D i
  have ha : Family.Aligned κ' (O.C.sector D) (S.data i) u :=
    Family.Aligned.trans κ'.ha (S.span hij) (S.around hu).1
  have h1 : Forward (O.C.sector D) A.u := by
    rw [← O.C.basis_sector D i]
    rintro _ ⟨t,ht,rfl⟩
    change 0≤⟪A.u,A.T t⟫
    rw [Axes.T,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,A.un,real_inner_comm,A.eu]
    have hs := sin_pos_of_pos_of_lt_pi ((arctan_pos.mpr O.hz).trans_le ht.1)
      (ht.2.trans_lt (O.C.angle'.trans (by linarith [pi_pos])))
    linarith only [hs]
  have h2 : Forward (O.C.sector D) (-A.e) := by
    rw [← O.C.basis_sector D i]
    rintro _ ⟨t,ht,rfl⟩
    change 0≤⟪-A.e,A.T t⟫
    rw [inner_neg_left,Axes.T,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,A.en,A.eu]
    linarith only [(O.angle_range ht).1]
  have h3 := ha.2 _ h1
  have h4 := ha.2 _ h2
  change ⟪u.1-(S.data i).1,-A.u⟫≤0 ∧ ⟪u.1-(S.data i).1,A.e⟫≤0
  rw [inner_neg_right,real_inner_comm,neg_nonpos,real_inner_comm A.e]
  rw [inner_neg_left,neg_nonneg] at h4
  exact ⟨h3,h4⟩

lemma minimum_forward (hu : u ∈ (O.C.chain D).block (i+1)) :
    O.δ D i u.1 ≤ 0 ∨
      O.B*O.δ D i u.1^2 ≤ (O.front)^2*O.gain D i u := by
  obtain ⟨t,ht,hx,hy⟩ := O.onChart D hu
  let F := O.C.basis D (i+1)
  let w := r^(i+1)
  let P := O.ξ F w t
  let U := O.υ F w t
  change O.X D (i+1) u.1= -U at hx
  change O.Y D (i+1) u.1= -P at hy
  have hw : 0 < w := pow_pos O.C.rpos (i+1)
  have hb : O.curv w*P^2 ≤ 2*(U-O.C.z*P) := O.fBend F hw ht
  have hg : O.gain D i u=2*(k κ' d*O.σ*O.mag i)*(U-O.C.z*P) := by
    have h := O.gainChange D i u
    rw [O.samePlane D hu,hx,hy] at h
    linarith only [h]
  have hd : O.δ D i u.1=(O.σ-e*O.c)*P-(e+O.σ*O.c)*U := by rw [step_balance,hx,hy];ring
  have h1 : O.B ≤ k κ' d*O.σ*O.mag i*O.curv w := by
    rw [← O.B_alt hw]
    change k κ' d*O.σ*O.mag (i+1)*O.curv w ≤ _
    rw [magSucc,mul_left_comm (k κ' d*O.σ)]
    apply mul_le_mul_of_nonneg_right _ (O.curv_pos hw).le
    exact mul_le_of_le_one_left (O.scalePos i).le O.C.rlt.le
  have h2 : O.B*P^2 ≤ O.gain D i u := by
    rw [hg]
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg P),
      mul_le_mul_of_nonneg_left hb (O.scalePos i).le]
  have h3 : O.C.z*P ≤ U := by
    linarith only [hb,mul_nonneg (O.curv_pos hw).le (sq_nonneg P)]
  rw [hd]
  exact O.future_bound h2 h3

lemma aheadBound (hu : u ∈ (O.C.chain D).block j) (h : i ≤ j) (hd : 0 < O.δ D i u.1) :
    O.B*O.δ D i u.1^2 ≤ (O.front)^2*O.gain D i u := by
  generalize he : j-i=b
  induction b using Nat.strong_induction_on generalizing i with
  | h b ih =>
    rcases (show j=i ∨ j=i+1 ∨ i+2 ≤ j by omega) with h1|h1|h1
    · subst j
      exact False.elim (hd.not_ge (O.δArc D hu))
    · subst j
      exact (O.minimum_forward D hu).resolve_left hd.not_ge
    have hδ := O.δMono D i u.1
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hδ 2) O.B_pos.le)
    exact (ih (j-(i+2)) (by omega) h1 (hd.trans_le hδ) rfl).trans
      (mul_le_mul_of_nonneg_left (O.heightOrder D (by omega : i ≤ i+2) h1 hu) (sq_nonneg _))

lemma futureClosed (i : ℕ) (hu : u ∈ (O.C.chain D).K) (hw : u.2 < r^i) :
    O.X D i u.1 ≤ 0 ∧ (O.δ D i u.1 ≤ 0 ∨
      O.B*O.δ D i u.1^2 ≤ (O.front)^2*O.gain D i u) := by
  let S : Set (E × ℝ) := {v | r^i ≤ v.2 ∨
    (O.X D i v.1 ≤ 0 ∧ (O.δ D i v.1 ≤ 0 ∨
      O.B*O.δ D i v.1^2 ≤ (O.front)^2*O.gain D i v))}
  have hc : Continuous (O.X D i) := by unfold X;fun_prop
  have he : Continuous (O.δ D i) := by unfold δ deficit Y;fun_prop
  have hg : Continuous (O.gain D i) :=
    continuous_const.mul ((score_cont _ _).sub continuous_const)
  have hs : IsClosed S :=
    (isClosed_le continuous_const continuous_snd).union
      ((isClosed_le (hc.comp continuous_fst) continuous_const).inter
      ((isClosed_le (he.comp continuous_fst) continuous_const).union
        (isClosed_le (continuous_const.mul ((he.comp continuous_fst).pow 2))
          (continuous_const.mul hg))))
  have hr : (O.C.chain D).raw ⊆ S := by
    intro v hv
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    rcases lt_or_ge j i with h|h
    · exact Or.inl (O.pastRaw D hj h).2
    refine Or.inr ⟨(O.aheadSigns D hj h).1,?_⟩
    exact or_iff_not_imp_left.mpr (fun hn => O.aheadBound D hj h (lt_of_not_ge hn))
  have hu' := closure_minimal hr hs hu
  exact Or.resolve_left hu' hw.not_ge

lemma generators (hm : 0<κ.m) (i : ℕ) (hu : u ∈ (O.C.chain D).K) :
    (0 < O.X D i u.1 → κ'.m*O.X D i u.1^2 < O.gain D i u) ∧
    (0 < O.δ D i u.1 →
      O.B*O.δ D i u.1^2 < (O.c-O.C.z)^2*O.gain D i u) := by
  rcases le_or_gt (r^i) u.2 with hw|hw
  · refine ⟨(O.pastXY D i hu hw).2,?_⟩
    obtain ⟨j,hj,_⟩ := (O.C.chain D).pos_block hu ((pow_pos O.C.rpos i).trans_le hw)
    rcases lt_or_ge j i with h|h
    · exact O.pastStrict D hm hj h
    intro hd
    exact False.elim (hd.not_ge (by
      unfold δ deficit
      exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos O.cpos.le
        (O.aheadSigns D hj h).2).trans
        ((mul_nonneg O.C.base (O.pastAlign D i hu hw).1).trans
          (O.pastAlign D i hu hw).2))))
  obtain ⟨hx,hf⟩ := O.futureClosed D i hu hw
  refine ⟨fun h => False.elim (h.not_ge hx),fun hd => ?_⟩
  have hh := hf.resolve_left hd.not_ge
  have h0 := mul_pos O.B_pos (pow_pos hd 2)
  have h1 : 0 < O.gain D i u := pos_of_mul_pos_right (h0.trans_le hh) (sq_nonneg _)
  exact hh.trans_lt (mul_lt_mul_of_pos_right
    ((sq_lt_sq₀ O.front_pos.le (O.widthPos).le).mpr (O.front_lt)) h1)


end Orbit

end Relative.ScalePath
end PL01.Family
