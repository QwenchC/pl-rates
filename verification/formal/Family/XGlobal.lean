import Family.XContract
/-! Worst-case ratios on arbitrary Hilbert spaces in the original units. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

variable {L μ ν γ f₀ : ℝ} {f : E → ℝ} {g : E → E}

def Reading (g : E → E) (γ e : ℝ) (x y : E) :=
  ∃ v, ‖v-g x‖ ≤ e*‖g x‖ ∧ y=x-γ • v

omit [CompleteSpace E] in
lemma scale_step (he : 0 ≤ e) (hL : 0<L) (g : E → E) :
    Reading (fun y => L • g y) γ e x y ↔ Step g (γ*L) e x y := by
  rw [Reading,← step_iff (fun y => L • g y) he,Step,Step,smul_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hL,
    abs_mul,abs_of_pos hL]
  ring_nf

theorem global_upper (H : Range L μ ν) (B : Objective f g L μ f₀)
    (hl : Lower f g ν) (he : 0 ≤ e) (v : ℕ → E) (N : ℕ)
    (hv : ∀ i<N, Reading g γ e (v i) (v (i+1))) :
    f (v N)-f₀ ≤ factorSq (μ/L) (ν/L) (γ*L) e ^ N*(f (v 0)-f₀) := by
  let F := B.normalize H.pos
  have hs : (fun u => L • F.g u)=g := by
    funext u
    exact smul_inv_smul₀ H.pos.ne' _
  have hh := iterate (sharp H.valid he (γ*L)).1 (factor_nonneg H.valid he _)
    (B.normalized_pl H.pos) (normalize_lower B H.pos hl) (B.normalized_nn H.pos) v N
    (fun i hi => (scale_step he H.pos F.g).mp (by rw [hs];exact hv i hi))
  change L⁻¹*(f (v N)-f₀) ≤ factorSq (μ/L) (ν/L) (γ*L) e^N*(L⁻¹*(f (v 0)-f₀)) at hh
  rw [mul_left_comm _ L⁻¹] at hh
  exact le_of_mul_le_mul_left hh (inv_pos.mpr H.pos)

theorem global_sharp (H : Range L μ ν) (γ : ℝ) (he : 0 ≤ e) :
    ∃ (f : Plane → ℝ) (g : Plane → Plane) (v : ℕ → Plane),
      Objective f g L μ 0 ∧ Lower f g ν ∧ (∃ u, f u=0) ∧ 0 < f (v 0) ∧
        (∀ i, Reading g γ e (v i) (v (i+1))) ∧
        ∀ N, f (v N) = factorSq (μ/L) (ν/L) (γ*L) e^N*f (v 0) := by
  obtain ⟨F,v,hp,hl,hn,⟨u,hu⟩,hx,hN⟩ := (sharp (E:=Plane) H.valid he (γ*L)).2
  refine ⟨_,_,v,scale_obj H.pos hp hn,scale_lower H.pos hl,
    ⟨u,by rw [hu,mul_zero]⟩,mul_pos H.pos hx,
    fun i => (scale_step he H.pos _).mpr (hN i).1,?_⟩
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [(hN n).2,pow_succ',mul_assoc,mul_left_comm L,ih]

def results (L μ ν γ e : ℝ) (N : ℕ) : Set ℝ :=
  { y | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (f : E → ℝ) (g : E → E) (f₀ : ℝ) (v : ℕ → E),
    Objective f g L μ f₀ ∧ Lower f g ν ∧ IsGLB (Set.range f) f₀ ∧ f₀ < f (v 0) ∧
    (∀ i<N, Reading g γ e (v i) (v (i+1))) ∧ y = (f (v N)-f₀)/(f (v 0)-f₀) }

theorem worst_case (H : Range L μ ν) (γ : ℝ) (he : 0 ≤ e) (N : ℕ) :
    IsGreatest (results L μ ν γ e N) (factorSq (μ/L) (ν/L) (γ*L) e ^ N) := by
  constructor
  · obtain ⟨f,g,v,B,hL,⟨u,hu⟩,hx,hv,hN⟩ := global_sharp H γ he
    refine ⟨Plane,inferInstance,inferInstance,inferInstance,f,g,0,v,B,hL,?_,hx,fun i _ => hv i,?_⟩
    · exact IsLeast.isGLB ⟨⟨u,hu⟩,by rintro _ ⟨w,rfl⟩;exact B.lower w⟩
    · rw [hN,sub_zero,sub_zero,mul_div_cancel_right₀ _ hx.ne']
  · rintro _ ⟨E,instE,instI,instC,f,g,f₀,v,B,hl,_,hx,hv,rfl⟩
    exact (div_le_iff₀ (sub_pos.mpr hx)).mpr (global_upper H B hl he v N hv)
end Relative
end PL01.Family
