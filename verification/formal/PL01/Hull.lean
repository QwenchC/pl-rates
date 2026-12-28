import PL01.Upper
import PL01.Envelope
/-! Closed convex hulls of lifted compact data.
An affine inequality on an exposed face transfers to the closed hull by a
compactness and penalty argument, without using a representation theorem. -/
open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def hull (S : Set (E × ℝ)) := closure (convexHull ℝ S)

lemma in_hull {S : Set (E × ℝ)} {u : E × ℝ} (hu : u ∈ S) : u ∈ hull S :=
  subset_closure (subset_convexHull ℝ S hu)

lemma compact_hull [CompleteSpace E] {S : Set (E × ℝ)} (hs : IsCompact S) :
    IsCompact (hull S) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨hs.totallyBounded.convexHull.closure,isClosed_closure.isComplete⟩

/-- Continuous affine forms on the lifted space. -/
structure Form (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : E × ℝ → ℝ
  cont : Continuous f
  aff : ∀ u v : E × ℝ, ∀ α β : ℝ, α+β=1 →
    f (α • u+β • v) = α*f u+β*f v

namespace Form
variable {S : Set (E × ℝ)} {u : E × ℝ}

lemma extend (L : Form E) {z : ℝ} (h : ∀ v ∈ S, z ≤ L.f v) (hu : u ∈ hull S) :
    z ≤ L.f u := by
  have hconv : Convex ℝ {v | z ≤ L.f v} := by
    intro x hx y hy α β hα hβ he
    change z ≤ L.f (α • x+β • y)
    rw [L.aff x y α β he]
    exact (show z = α*z+β*z by rw [← add_mul,he,one_mul]).le.trans
      (add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ))
  exact closure_minimal (convexHull_min (fun v hv => h v hv) hconv)
    (isClosed_le continuous_const L.cont) hu

lemma exists_contact (L : Form E) (hs : IsCompact S) (hn : S.Nonempty)
    (h : ∀ v ∈ S, 0 ≤ L.f v) (hu : u ∈ hull S) (hzero : L.f u = 0) :
    ∃ v ∈ S, L.f v = 0 := by
  obtain ⟨v,hv,hm⟩ := hs.exists_isMinOn hn L.cont.continuousOn
  exact ⟨v,hv,le_antisymm ((L.extend (isMinOn_iff.mp hm) hu).trans hzero.le) (h _ hv)⟩

def combine (F L : Form E) (c : ℝ) : Form E where
  f v := F.f v + c*L.f v
  cont := F.cont.add (continuous_const.mul L.cont)
  aff x y α β h := by rw [F.aff _ _ _ _ h,L.aff _ _ _ _ h];ring

theorem face (L F : Form E) (hs : IsCompact S)
    (h : ∀ v ∈ S, 0 ≤ L.f v) (hu : u ∈ hull S) (hzero : L.f u = 0)
    (hF : ∀ v ∈ S, L.f v = 0 → 0 ≤ F.f v) : 0 ≤ F.f u := by
  apply le_of_forall_pos_le_add
  intro ε he
  let K := S ∩ {v | F.f v ≤ -ε}
  by_cases hn : K.Nonempty
  · have hk : IsCompact K := hs.inter_right (isClosed_le F.cont continuous_const)
    obtain ⟨v,hv,hmin⟩ := hk.exists_isMinOn hn L.cont.continuousOn
    have hl : 0 < L.f v := by
      rcases (h v hv.1).eq_or_lt with hh|hh
      · have hf := hF v hv.1 hh.symm
        have hv' : F.f v ≤ -ε := hv.2
        linarith
      · exact hh
    obtain ⟨z,hz⟩ := hs.bddBelow_image F.cont.continuousOn
    let c := |z|/L.f v
    have hc : 0 ≤ c := div_nonneg (abs_nonneg _) hl.le
    have h1 : ∀ x ∈ S, -ε ≤ (F.combine L c).f x := by
      intro x hx
      change -ε ≤ F.f x + c*L.f x
      rcases le_or_gt (F.f x) (-ε) with hf|hf
      · have h2 := mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin x ⟨hx,hf⟩) hc
        rw [show c*L.f v = |z| from div_mul_cancel₀ _ hl.ne'] at h2
        have h3 : z ≤ F.f x := hz (mem_image_of_mem _ hx)
        linarith only [h2,h3,neg_le_abs z,he]
      · exact hf.le.trans (le_add_of_nonneg_right (mul_nonneg hc (h x hx)))
    have h2 := (F.combine L c).extend h1 hu
    simp only [combine,hzero,mul_zero,add_zero] at h2
    linarith
  · have h1 : ∀ x ∈ S, -ε ≤ F.f x := fun x hx => le_of_not_ge (fun hh => hn ⟨x,hx,hh⟩)
    linarith only [F.extend h1 hu]

def slack (u : E × ℝ) (q : E) : Form E where
  f x := x.2-u.2-⟪q,x.1-u.1⟫
  cont := by fun_prop
  aff x y α β he := by
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.smul_fst,
      inner_sub_right,inner_add_right,real_inner_smul_right]
    linear_combination (u.2-⟪q,u.1⟫)*he

def faceBound (u : E × ℝ) (T : E) (w a : ℝ) : Form E where
  f x := 2*w*⟪T,x.1-u.1⟫ - 2*a*(x.2-u.2-(1/2)*⟪u.1,x.1-u.1⟫)
  cont := by fun_prop
  aff x y α β he := by
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.smul_fst,
      inner_sub_right,inner_add_right,real_inner_smul_right]
    linear_combination (2*w*⟪T,u.1⟫-2*a*(u.2-(1/2)*⟪u.1,u.1⟫))*he
end Form

lemma hull_support {S : Set (E × ℝ)} {u : E × ℝ} {g : E} {m : ℝ}
    (h : Support S m u g) : Support (hull S) m u g := by
  intro v hv
  have hx : 0 ≤ (Form.slack u (g+m • u.1)).f v := by
    apply Form.extend _ _ hv
    intro x hx
    change 0 ≤ x.2-u.2-⟪g+m • u.1,x.1-u.1⟫
    linarith only [h x hx]
  simp only [Form.slack] at hx
  linarith only [hx]

lemma hull_nonneg {S : Set (E × ℝ)} (hs : ∀ v ∈ S, 0 ≤ energy (1/2) v)
    (u : E × ℝ) (hu : u ∈ hull S) : 0 ≤ energy (1/2) u := by
  have hh : ∀ v ∈ S, 0 ≤ (Form.slack (u.1,(1/4)*‖u.1‖^2) ((1/2:ℝ) • u.1)).f v := by
    intro v hv
    simp only [Form.slack,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq]
    have h := hs v hv
    unfold energy at h
    have h' := sq_nonneg ‖u.1-v.1‖
    rw [norm_sub_sq_real] at h'
    linarith only [h,h']
  have he := Form.extend _ hh hu
  simp only [Form.slack,sub_self,inner_zero_right,sub_zero] at he
  unfold energy
  linarith only [he]
end PL01
