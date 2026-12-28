import Papers.Rigid
/-! Location and tangent of every exact PL contact of a finite trace. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}

variable [FiniteDimensional ℝ E]

lemma identify (D₀ : Tail E κ r) (hm : 0 < κ.m) {u : E × ℝ} {g : E}
    (hu : u ∈ hull D₀.trace.S) (hs : Support (hull D₀.trace.S) κ.m u g)
    (hineq : ‖g‖^2 ≤ 2*κ.a*energy κ.m u) :
    ∃ k ∈ D₀.K, ∃ T ∈ D₀.C.V, ‖T‖=1 ∧ u.1=k.1 ∧ g=-(k.2 • T) := by
  let C := D₀.trace
  let q := g+κ.m • u.1
  let L := Form.slack u q
  have h0 : L.f u = 0 := by simp [L,Form.slack]
  have h1 : ∀ v ∈ C.S, 0 ≤ L.f v := by
    intro v hv
    change 0 ≤ v.2-u.2-⟪q,v.1-u.1⟫
    have hh : u.2+⟪q,v.1-u.1⟫ ≤ v.2 := hs v (in_hull hv)
    linarith only [hh]
  obtain ⟨_,⟨k,hk,rfl⟩,he⟩ := L.exists_contact C.Kcompact C.Sne h1 hu h0
  let J := C.K ∩ {k | L.f (tag κ k) = 0}
  have hJ : IsCompact J := C.compact.inter_right
    (isClosed_eq (L.cont.comp (tag_cont _)) continuous_const)
  obtain ⟨k₀,hm₀,hmax⟩ := hJ.exists_isMaxOn (f:=Prod.snd) ⟨k,hk,he⟩ continuous_snd.continuousOn
  have heq : L.f (tag κ k₀) = 0 := hm₀.2
  have hmin : IsMinOn (score κ q) C.K k₀ := by
    apply isMinOn_iff.mpr
    intro x hx
    have h := h1 (tag κ x) (mem_image_of_mem _ hx)
    have h' := heq
    simp only [L,Form.slack,tag,inner_sub_right] at h h'
    unfold score
    linarith only [h,h']
  have hex : ∃ T ∈ D₀.C.V, ‖T‖=1 ∧ k₀.2*⟪q-κ.m • k₀.1,T⟫ ≤ -(k₀.2^2) := by
    rcases (D₀.nonneg hm₀.1).eq_or_lt with h|h
    · exact ⟨D₀.T,D₀.inV,D₀.unit,by rw [← h];norm_num⟩
    obtain ⟨T,ht,hn,h'⟩ := D₀.tangent hm₀.1 h hmin
    exact ⟨T,ht,hn,by linarith only [mul_le_mul_of_nonneg_left h' h.le]⟩
  obtain ⟨T,hV,hT,hp⟩ := hex
  have scoreEq (v : E × ℝ) (he' : L.f (tag κ v) = 0) : score κ q k₀ = score κ q v := by
    have h' := heq
    simp only [L,Form.slack,tag,inner_sub_right] at he' h'
    unfold score
    linarith only [h',he']
  let D := u.1-k₀.1
  let p := q-κ.m • k₀.1
  have pos : κ.a*⟪p,D⟫ ≤ 2*κ.m*k₀.2*⟪T,D⟫ := by
    have hh : 0 ≤ (testForm ((2*κ.m*k₀.2) • T-κ.a • p) k₀.1 0).f u := by
      apply L.face _ C.Kcompact h1 hu h0
      rintro _ ⟨v,hv',rfl⟩ he'
      have hy : v.2 ≤ k₀.2 := isMaxOn_iff.mp hmax v ⟨hv',he'⟩
      exact face_pos hm (C.nonneg v hv') hy (D₀.chord hV hm₀.1 hv' hy) (scoreEq v he')
    simp only [testForm,inner_sub_left,real_inner_smul_left,sub_zero] at hh
    exact sub_nonneg.mp hh
  have hpg : p-κ.m • D=g := by unfold p q D;module
  have eq : 2*κ.a*energy κ.m u=k₀.2^2+2*κ.a*⟪p,D⟫-κ.a*κ.m*‖D‖^2 := by
    have h : ⟪p,D⟫ = u.2-height κ k₀.1 k₀.2-κ.m*⟪k₀.1,D⟫ := by
      simp only [L,Form.slack,tag,show k₀.1-u.1 = -D by unfold D;abel,inner_neg_right] at heq
      rw [show p = q-κ.m • k₀.1 from rfl,inner_sub_left,real_inner_smul_left]
      linarith only [heq]
    rw [h]
    unfold D height energy
    rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm u.1 k₀.1]
    have := κ.ha
    field_simp
    ring
  
  obtain ⟨hd,he'⟩ := rigid hm hT hp pos (by rw [hpg,← eq];exact hineq)
  exact ⟨k₀,hm₀.1,T,hV,hT,sub_eq_zero.mp hd,by rw [← hpg,hd,smul_zero,sub_zero];exact he'⟩

end PL01.Family.Ties
