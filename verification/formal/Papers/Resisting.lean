import Papers.Pullback
/-! Paper III §5. Scalar coverage by feasible paths implies a deterministic
lower bound against arbitrary queries and arbitrary outputs. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace TwoQuery
open Oracle Module Submodule Interp
variable {p H k Q : ℝ}

/-- The first reply is fixed. At scalar coordinate t the second gradient
may depend on t but belongs to the first two coordinates. -/
def Covered (p H k Q : ℝ) : Prop :=
  ∀ t : ℝ, ∃ (F : Smooth Space) (a b : ℝ),
    Lift.convexPL p F ∧ F.f 0 = H ∧ F.g 0 = k • ax 0 ∧
    F.g (t • ax 0) = a • ax 0 + b • ax 1 ∧
    ∀ u : Space, u 2 = 0 → Q * H ≤ F.f u

/-- Each real coordinate requires only three sites and three feasible
Lipschitz paths. This is a witness condition, not a numerical root test. -/
def Certificates (p H k Q : ℝ) : Prop :=
  ∀ t : ℝ, ∃ (s : Fin 3 → Site Space) (X : Fin 3 → ℝ → Space) (a b c : ℝ),
    Paths (p/(1-p)) s X ∧
    (s 0).x = 0 ∧ (s 0).val = H ∧ (s 0).g = k • ax 0 ∧
    (s 1).x = t • ax 0 ∧ (s 1).g = a • ax 0 + b • ax 1 ∧
    (s 2).x 2 = 0 ∧ (s 2).g = c • ax 2 ∧ Q * H ≤ (s 2).val

theorem Certificates.cover (hp : 0 < p) (hp' : p < 1) (D : Certificates p H k Q) :
    Covered p H k Q := by
  intro t
  obtain ⟨s,X,a,b,c,hw,hx,hf,hg,hy,hh,hz,hk,hq⟩ := D t
  obtain ⟨F,hr⟩ := (TwoQuery.interpolation hp hp' s).mpr ⟨X,hw⟩
  have h (i : Fin 3) := hr.2.2.2 _ (mem_range_self i)
  have s0 := h 0
  have s1 := h 1
  rw [hx,hf,hg] at s0
  rw [hy,hh] at s1
  refine ⟨F,a,b,⟨hr.1,hr.2.1,hr.2.2.1⟩,s0.1,s0.2,s1.2,?_⟩
  intro u hu
  have ht := hr.1 (s 2).x u
  rw [(h 2).1,(h 2).2,hk,real_inner_smul_left] at ht
  have ht' : ⟪ax 2,u-(s 2).x⟫=0 := by
    rw [EuclideanSpace.basisFun_inner]
    simp [hu,hz]
  rw [ht'] at ht
  exact hq.trans (by simpa only [mul_zero,add_zero,zero_div,zero_mul] using ht)

/-- A hard function is selected after the geometric construction. Once
selected it reproduces the entire transcript of the deterministic method. -/
lemma answer (M : Alg E) (J : Space →ₗᵢ[ℝ] E)
    (F : Smooth Space) {a b t : ℝ}
    (hf : Lift.convexPL p F) (hf0 : F.f 0 = H) (hg0 : F.g 0 = k • ax 0)
    (hg1 : F.g (t • ax 0) = a • ax 0 + b • ax 1)
    (hq : ∀ u : Space, u 2 = 0 → Q * H ≤ F.f u)
    (hx : Lift.project J (M []) = 0)
    (hy : Lift.project J (M [(H,k • J (ax 0))]) = t • ax 0)
    (hz : ⟪J (ax 2), M [(H,k • J (ax 0)),
      (F.f (t • ax 0),a • J (ax 0)+b • J (ax 1))]⟫ = 0) :
    ∃ G : Smooth E, Lift.convexPL p G ∧ G.f 0=H ∧ Q*H ≤ G.f (query G M 2) := by
  let G := Lift.flat J F
  have x0 : response G (M []) = (H,k • J (ax 0)) := by
    simp only [G,response,Lift.flat,hx,hf0,hg0,map_smul]
  have x1 : response G (M [(H,k • J (ax 0))]) =
      (F.f (t • ax 0),a • J (ax 0)+b • J (ax 1)) := by
    simp only [G,response,Lift.flat,hy,hg1,map_smul,map_add]
  refine ⟨G,Lift.flat_convex J hf,by simp [G,Lift.flat,hf0],?_⟩
  apply hq (Lift.project J (query G M 2))
  change Lift.project J (M [response G (M []),response G (M [response G (M [])])]) 2 = 0
  rw [x0,x1,coordinate]
  exact hz

variable [FiniteDimensional ℝ E]

theorem Covered.arbitrary (C : Covered p H k Q) (M : Alg E)
    (hd : finrank ℝ (ℝ ∙ M []) + 5 ≤ finrank ℝ E) :
    ∃ G : Smooth E, Lift.convexPL p G ∧ G.f 0=H ∧ Q*H ≤ G.f (query G M 2) := by
  obtain ⟨A,hA,hx⟩ := fresh (ℝ ∙ M []) (by omega)
  have hm := mem_span_singleton_self (R:=ℝ) (M [])
  obtain ⟨U,hu,ha,hu'⟩ := enlarge (ℝ ∙ M []) A
  let u : ℝ × E := (H,k • A)
  let Y := M [u]
  let t := ⟪A,Y⟫
  obtain ⟨F,a,b,hf,hi,hg,hg',hq⟩ := C t
  obtain ⟨V,hv,hy,hv'⟩ := enlarge U Y
  obtain ⟨B,hB,ho⟩ := fresh V (by omega)
  obtain ⟨W,hw,hb,hw'⟩ := enlarge V B
  let Z := M [u,(F.f (t • ax 0),a • A+b • B)]
  obtain ⟨T,ht,hz,ht'⟩ := enlarge W Z
  obtain ⟨D,hD,hc⟩ := fresh T (by omega)
  obtain ⟨J,ja,jb,jc⟩ := embed3 hA hB hD (ho _ (hv ha)) (hc _ (ht (hw (hv ha)))) (hc _ (ht hb))
  refine answer M J F hf hi hg hg' hq ?_ ?_ ?_
  · ext i
    rw [coordinate]
    fin_cases i
    · change ⟪J (ax 0),M []⟫ = 0
      rw [ja];exact hx _ hm
    · change ⟪J (ax 1),M []⟫ = 0
      rw [jb];exact ho _ (hv (hu hm))
    · change ⟪J (ax 2),M []⟫ = 0
      rw [jc];exact hc _ (ht (hw (hv (hu hm))))
  · rw [ja]
    change Lift.project J Y = t • ax 0
    ext i
    rw [coordinate]
    fin_cases i
    · change ⟪J (ax 0),Y⟫ = (t • ax 0) 0
      rw [ja]
      simp [t,ax]
    · change ⟪J (ax 1),Y⟫ = (t • ax 0) 1
      rw [jb,ho _ hy]
      simp [ax]
    · change ⟪J (ax 2),Y⟫ = (t • ax 0) 2
      rw [jc,hc _ (ht (hw hy))]
      simp [ax]
  · rw [jc,ja,jb]
    exact hc _ hz

theorem Covered.six (C : Covered p H k Q) (M : Alg E)
    (hd : 6 ≤ finrank ℝ E) :
    ∃ G : Smooth E, Lift.convexPL p G ∧ G.f 0=H ∧ Q*H ≤ G.f (query G M 2) :=
  C.arbitrary M (by have := one_dim (M []);omega)

theorem Covered.five (C : Covered p H k Q) (M : Alg E) (h0 : M [] = 0)
    (hd : 5 ≤ finrank ℝ E) :
    ∃ G : Smooth E, Lift.convexPL p G ∧ G.f 0=H ∧ Q*H ≤ G.f (query G M 2) :=
  C.arbitrary M (by rw [h0, span_zero_singleton,finrank_bot,zero_add];exact hd)

end TwoQuery
end PL01.Family
