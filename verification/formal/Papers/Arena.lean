import Papers.Anchored
import Family.AProject
/-! Paper II §6. Convex walls and an accumulated length coordinate.
The pair (X,L) is compact in the topology of pointwise convergence. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}

structure Arena (E : Type*) (ι : Type*) where
  a : ℝ
  l : ℝ
  T : ℝ
  x : E
  y : E
  c : ι → E
  d : ι → ℝ
  hl : 0 ≤ l
  ha : l < a
  ht : 0 < T

variable {P : Arena E ι}
def Arena.slack (P : Arena E ι) (i : ι) (t : ℝ) (z : E) :=
  P.l/2*‖z‖^2+⟪P.c i,z⟫+P.d i-P.a*t^2/2
def Arena.normal (P : Arena E ι) (i : ι) (z : E) := P.l • z+P.c i

def Arena.Clear (P : Arena E ι) (X : ℝ → E) (δ : ℝ) :=
  ∀ i, ∀ t ∈ Icc 0 P.T, P.slack i t (X t) ≤ δ

def Arena.Route (P : Arena E ι) (X : ℝ → E) (δ : ℝ) :=
  X 0=P.x ∧ X P.T=P.y ∧
  (∀ s ∈ Icc 0 P.T, ∀ t ∈ Icc 0 P.T, ‖X t-X s‖ ≤ |t-s|) ∧ P.Clear X δ

structure Pilot (T : ℝ) (x : E) (X : ℝ → E) (L : ℝ → ℝ) : Prop where
  start : X 0=x
  init : L 0=0
  steps : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ‖X t-X s‖ ≤ L t-L s ∧ L t-L s ≤ t-s

omit [Fintype ι] in
lemma Arena.tangent (P : Arena E ι) (i : ι) (t : ℝ) (x y : E) :
    P.slack i t y=P.slack i t x+⟪P.normal i x,y-x⟫+P.l/2*‖y-x‖^2 := by
  unfold slack normal
  rw [inner_add_left,real_inner_smul_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    norm_sub_sq_real,real_inner_comm x y]
  ring

omit [Fintype ι] in
lemma Arena.normals (P : Arena E ι) (i : ι) (x y : E) :
    ‖P.normal i x-P.normal i y‖=P.l*‖x-y‖ := by
  rw [normal,normal,add_sub_add_right_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg P.hl]

namespace Pilot
omit [InnerProductSpace ℝ E]
variable (H : Pilot T x X L)
include H

lemma cost (ht : t ∈ Icc (0:ℝ) T) : ‖X t-x‖ ≤ L t ∧ L t ≤ t := by
  simpa only [H.start,H.init,sub_zero] using H.steps 0 (left_mem_Icc.mpr (ht.1.trans ht.2)) t ht ht.1

lemma bound (ht : t ∈ Icc (0:ℝ) T) : ‖X t‖ ≤ ‖x‖+T := by
  linarith [(H.cost ht).1,(H.cost ht).2,ht.2,norm_sub_norm_le (X t) x]

lemma short (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) : ‖X t-X s‖ ≤ |t-s| := by
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (H.steps _ hs _ ht h).1.trans (H.steps _ hs _ ht h).2
  rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (H.steps _ ht _ hs h).1.trans (H.steps _ ht _ hs h).2

lemma cont : ContinuousOn X (Icc 0 T) := by
  have h : LipschitzOnWith 1 X (Icc 0 T) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro t ht s hs
    simpa using H.short hs ht
  exact h.continuousOn
end Pilot

lemma chord (ht : 0 < T) (h : ‖y-x‖ ≤ T) :
    ∃ X L, Pilot T x X L ∧ X T=y := by
  refine ⟨fun s => x+(s/T) • (y-x),id,⟨by simp,rfl,?_⟩,by simp [ht.ne']⟩
  intro s _ t _ hst
  refine ⟨?_,le_rfl⟩
  rw [add_sub_add_left_eq_sub,← sub_smul,← sub_div,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) ht.le)]
  exact (mul_le_mul_of_nonneg_left h (div_nonneg (sub_nonneg.mpr hst) ht.le)).trans_eq
    (div_mul_cancel₀ _ ht.ne')

lemma Pilot.mix (h : Pilot T x X L) (g : Pilot T x Y M) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : u+v=1) :
    Pilot T x (fun t => u • X t + v • Y t) (fun t => u*L t+v*M t) := by
  refine ⟨by rw [h.start,g.start,← add_smul,he,one_smul],by simp [h.init,g.init],?_⟩
  intro s hs t ht hst
  obtain ⟨h₁,h₂⟩ := h.steps _ hs _ ht hst
  obtain ⟨g₁,g₂⟩ := g.steps _ hs _ ht hst
  constructor
  · rw [add_sub_add_comm,← smul_sub,← smul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv]
    linarith only [mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left g₁ hv]
  linarith only [mul_le_mul_of_nonneg_left h₂ hu,mul_le_mul_of_nonneg_left g₂ hv,
    congrArg (fun w => w*(t-s)) he]

end PL01.Family.Interp.Billiard
