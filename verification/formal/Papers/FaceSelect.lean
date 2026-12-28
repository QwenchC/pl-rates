import Papers.SignedWalk
/-! A continuous linear lower bound on the exposed generators propagates
to a point of the exposed face in the closed convex hull. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.CurveHull
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c p T K : ℝ} {S : Set (E × ℝ)} {P g x y z : E}
variable {w r : E × ℝ} {X : ℝ → E}

def form (c : ℝ) (P : E) (w : E × ℝ) := c*w.2+⟪P,w.1⟫

lemma linear_bound (hc : ∀ v ∈ S, b ≤ form c P v)
    (hw : w ∈ closure (convexHull ℝ S)) : b ≤ form c P w := by
  have hh : Convex ℝ {v | b ≤ form c P v} := by
    intro x hx y hy a d ha hd e
    change b ≤ form c P (a • x + d • y)
    change b ≤ form c P x at hx
    change b ≤ form c P y at hy
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hd
    simp only [form,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,
      inner_add_right,real_inner_smul_right] at h1 h2 ⊢
    linarith only [h1,h2,congrArg (fun q : ℝ => q*b) e]
  exact closure_minimal (convexHull_min (fun _ h => hc _ h) hh)
    (isClosed_le (continuous_const (y:=b)) (show Continuous (form c P) by unfold form;fun_prop)) hw

lemma select (hS : IsCompact S) (hw : w ∈ closure (convexHull ℝ S))
    (hmin : ∀ v ∈ S, form 1 P w ≤ form 1 P v) (c : ℝ) (g : E) :
    ∃ v ∈ S, form 1 P v=form 1 P w ∧ form c g v ≤ form c g w := by
  by_contra! hn
  let F := form 1 P
  let G := form c g
  have hf : Continuous F := by unfold F form;fun_prop
  have hg : Continuous G := by unfold G form;fun_prop
  have h : ∀ᶠ s in 𝓝 (0:ℝ), ∀ v ∈ S,
      F w+s*(G w+s) ≤ F v+s*G v ∨ G w+s ≤ G v := by
    apply hS.eventually_forall_of_forall_eventually
    intro v hv
    rcases (hmin v hv).eq_or_lt with e|e
    · have hi : G w+0<G v := by rw [add_zero];exact hn v hv e.symm
      have hd : Continuous (fun z : ℝ × (E × ℝ) => G w+z.1) := by fun_prop
      filter_upwards [(hd.tendsto (0,v)).eventually_lt ((hg.comp continuous_snd).tendsto _) hi]
        with z hz
      exact .inr hz.le
    have hi : F w+0*(G w+0) < F v+0*G v := by simpa only [zero_mul,add_zero] using e
    have h1 : Continuous (fun z : ℝ × (E × ℝ) => F w+z.1*(G w+z.1)) := by fun_prop
    have h2 : Continuous (fun z : ℝ × (E × ℝ) => F z.2+z.1*G z.2) := by fun_prop
    filter_upwards [(h1.tendsto (0,v)).eventually_lt (h2.tendsto _) hi] with z hz
    exact .inl hz.le
  obtain ⟨s,hs,he⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0<s from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  have hi (v) (hv : v ∈ S) : F w+s*(G w+s) ≤ form (1+s*c) (P+s • g) v := by
    have hl : F w+s*(G w+s) ≤ F v+s*G v := (he v hv).elim id fun e =>
      add_le_add (hmin v hv) (mul_le_mul_of_nonneg_left e hs.le)
    apply hl.trans_eq
    unfold F G form
    rw [inner_add_left,real_inner_smul_left];ring
  have hu := linear_bound hi hw
  unfold F G form at hu
  rw [inner_add_left,real_inner_smul_left] at hu
  nlinarith
end PL01.Family.Interp.CurveHull
