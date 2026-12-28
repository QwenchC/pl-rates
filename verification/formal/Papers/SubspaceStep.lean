import Papers.Residual
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

variable {K H J : Submodule ℝ E} {T S : Rot E}

open scoped Classical
variable {a s l : E} {t : ℝ}


def nextRank (one : Bool) (d : ℕ) := if one=true ∨ d≤2 then d-1 else d-2
def nextProj (one : Bool) (d : ℕ) (P : Proj E) (v : E) :=
  if one=true ∨ d≤2 then P else dropAxis P v

def auxiliary (P : Proj E) (b : E) := pick (dropAxis P (ray b))

lemma axis_on (hb : b ∈ H) (hb' : b≠0) (hd : 2≤finrank ℝ H) :
    auxiliary H.starProjection b ∈ H ∧
    ⟪auxiliary H.starProjection b,b⟫=0 ∧ ‖auxiliary H.starProjection b‖=1 := by
  obtain ⟨hv,ho,h1⟩ := extra_axis (ray_mem hb) (ray_unit hb') hd
  have he := congrArg (fun z : ℝ => ‖b‖*z) ho
  rw [← real_inner_smul_right,ray_restore,mul_zero] at he
  exact ⟨hv,he,h1⟩

lemma shrink_step (one : Bool) (hb : b ∈ H) (hd : finrank ℝ H=k+1)
    (hr : 0<r) (hr' : r≤‖b‖^2) (hfull : one=true ∨ k=0 → r=‖b‖^2) :
    let v := auxiliary H.starProjection b
    let c := remain b v r
    let P := nextProj one (k+2) H.starProjection (announce b v c)
    ‖c‖^2=r ∧ ∃ J : Submodule ℝ E, J≤H ∧ finrank ℝ J=nextRank one (k+2) ∧
      P=J.starProjection ∧ c ∈ J ∧ b-c ∈ Jᗮ := by
  dsimp only
  by_cases h : one=true ∨ k+2≤2
  · have he := hfull (h.imp_right (fun hh => by omega))
    rw [remain,ite_eq_left he,nextProj,ite_eq_left h,nextRank,ite_eq_left h]
    exact ⟨he.symm,H,le_rfl,by omega,rfl,hb,by rw [sub_self];exact zero_mem _⟩
  have hb' : b≠0 := by
    intro h0; rw [h0,norm_zero] at hr';nlinarith
  obtain ⟨hv,ho,hv'⟩ := axis_on hb hb' (by omega)
  let v := auxiliary H.starProjection b
  let c := remain b v r
  let m := announce b v c
  obtain ⟨hm,hm',hc,hc'⟩ := announce_ok hb hv hv' ho hr hr'
  have ht := trim_rank hm (by intro he;rw [he,norm_zero] at hm';norm_num at hm')
  change finrank ℝ (trim H m)+1=finrank ℝ H at ht
  rw [nextRank,ite_eq_right h,nextProj,ite_eq_right h,drop_eq hm hm']
  exact ⟨(remain_geometry hv' ho hr hr').1,trim H m,trim_le _ _,by omega,rfl,hc,hc'⟩

abbrev Memory (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ℕ × E × Proj E

def init (g : E) : Memory E := (finrank ℝ E,g,ContinuousLinearMap.id ℝ E)

def chargeAt (e : ℝ) (Z : Memory E) (x : E) :=
  charge (Z.1-2) e (‖Z.2.2 x‖/‖Z.2.1‖) ⟪ray Z.2.1,dir e Z.2.2 (ray Z.2.1) x⟫

def update (one : Bool) (e : ℝ) (Z : Memory E) (x : E) : Memory E :=
  let a := ray Z.2.1
  let u := dir e Z.2.2 a x
  let b := strip u a
  let H := dropAxis Z.2.2 u
  let v := auxiliary H b
  let c := remain b v (chargeAt e Z x)
  (nextRank one Z.1,‖Z.2.1‖ • c,nextProj one Z.1 H (announce b v c))

structure Sound (g : E) (K : Submodule ℝ E) (Z : Memory E) : Prop where
  dims : Z.1=finrank ℝ K
  hidden : Z.2.1 ∈ K
  known : g-Z.2.1 ∈ Kᗮ
  proj : Z.2.2=K.starProjection

omit [MeasurableSpace E] [BorelSpace E] in
lemma init_ok (g : E) : Sound g ⊤ (init g) := by
  refine ⟨by simp [init],mem_top,by simp [init],?_⟩
  ext x
  exact (starProjection_eq_self_iff.mpr (mem_top : x ∈ (⊤:Submodule ℝ E))).symm

end PL01.Family.Relative.OneQuery.Haar.Many
