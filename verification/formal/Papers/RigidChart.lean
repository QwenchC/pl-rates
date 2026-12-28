import Papers.ScalarRegion
/-! An isolated vertical section must touch a nonzero polynomial of the sign test. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}

variable {P' : α → ℝ → Prop}

def point_at (d : ℝ) : Unit × ℝ := ((),d)

lemma isolated (h : Good poly (grow R) (fun z => P' z.1 z.2)) :
    ∃ S : Finset R[X], ∀ s y, P' s y → (∀ w, P' s w → y=w) →
      ∃ A∈S, atVar s A≠0 ∧ eval y (atVar s A)=0 := by
  obtain ⟨S,H⟩ := tests.mp (show DiscreteTest (grow R) (fun z => P' z.1 z.2) from h)
  have he (f : grow R) : ∃ A : R[X], ∀ z : α × ℝ, eval z.2 (atVar z.1 A)=f.val z := by
    obtain ⟨A,hA⟩ := grow_def.mp f.property
    exact ⟨A,congrFun hA⟩
  choose A hA using he
  refine ⟨S.image A,?_⟩
  intro s y hy hu
  by_contra! ht
  have hs : ∀ᶠ w in 𝓝[>] y, sees S (s,w) (s,y) := by
    apply (eventually_all_finset _).mpr
    intro f hf
    have eq (x : ℝ) : tint (f.val (s,x))=hue (atVar s (A f)) x := by rw [← hA];rfl
    simp only [eq]
    by_cases hp : atVar s (A f)=0
    · simp [hp,hue]
    exact (steady (ht (A f) (Finset.mem_image.mpr ⟨f,hf,rfl⟩) hp)).filter_mono nhdsWithin_le_nhds
  obtain ⟨w,hw,he⟩ := (hs.and (show ∀ᶠ w in 𝓝[>] y, y<w from self_mem_nhdsWithin)).exists
  exact he.ne (hu w ((H _ _ hw).mpr hy))

lemma analytic_line {V : ℝ → ℝ} (h : ∀ x, AnalyticAt ℝ V x) (f : line) (x : ℝ) :
    AnalyticAt ℝ (fun t => f.val (point_at (V t))) x := by
  obtain ⟨A,e⟩ := grow_def.mp f.property
  rw [← e];clear e
  change AnalyticAt ℝ (fun t => eval (V t) (atVar () A)) x
  induction A using Polynomial.induction_on' with
  | add A B ha hb =>
    simp only [map_add,eval_add]
    exact ha.add hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    change AnalyticAt ℝ (fun t => eval (V t) (Polynomial.map (atPoint plain ()) _)) x
    simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,eval_mul,
      eval_C,eval_pow,eval_X]
    exact analyticAt_const.mul ((h x).pow _)

lemma analytic_plane {V W : ℝ → ℝ} (h : ∀ x, AnalyticAt ℝ V x) (k : ∀ x, AnalyticAt ℝ W x)
    (A : Polynomial line) (x : ℝ) : AnalyticAt ℝ (fun t => eval (W t) (atVar (point_at (V t)) A)) x := by
  induction A using Polynomial.induction_on' with
  | add A B ha hb =>
    simp only [map_add,eval_add]
    exact ha.add hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    change AnalyticAt ℝ (fun t => eval (W t) (Polynomial.map (atPoint line (point_at (V t))) _)) x
    simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,eval_mul,
      eval_C,eval_pow,eval_X]
    exact (analytic_line h a x).mul ((k x).pow _)

end PL01.Family.RealSigns
