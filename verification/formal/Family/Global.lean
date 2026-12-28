import Family.Convex
import Family.Gap
/-! Original scales, arbitrary real steps and finite horizons. -/
open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L μ ν γ f₀ p ℓ h : ℝ} {f : E → ℝ} {g : E → E}

def Lower (f : E → ℝ) (g : E → E) (ν : ℝ) : Prop :=
  ∀ x y, f x+⟪g x,y-x⟫+ν/2*‖y-x‖^2 ≤ f y

structure Range (L μ ν : ℝ) : Prop where
  hp : 0 < μ
  hp' : μ ≤ L
  hl : -L ≤ ν
  hl' : ν ≤ μ

lemma Range.pos (H : Range L μ ν) : 0 < L := H.hp.trans_le H.hp'
lemma Range.valid (H : Range L μ ν) : Valid (μ/L) (ν/L) := by
  have hL := H.pos
  refine ⟨div_pos H.hp hL,(div_le_one hL).mpr H.hp',?_,div_le_div_of_nonneg_right H.hl' hL.le⟩
  rw [le_div_iff₀ hL,neg_one_mul]
  exact H.hl

lemma normalize_lower (B : Objective f g L μ f₀) (hL : 0 < L) (h : Lower f g ν) :
    Strong (B.normalize hL) (ν/L) := by
  intro x y
  change L⁻¹*(f x-f₀)+⟪L⁻¹ • g x,y-x⟫+ν/L/2*‖y-x‖^2 ≤ L⁻¹*(f y-f₀)
  rw [real_inner_smul_left]
  field_simp
  linarith only [h x y]

lemma scale_lower {F : Smooth E} (hL : 0 < L) (h : Strong F (ν/L)) :
    Lower (fun x => L*F.f x) (fun x => L • F.g x) ν := by
  intro x y
  rw [real_inner_smul_left]
  have hh := h x y
  field_simp at hh
  linarith only [hh]

theorem global_upper (H : Range L μ ν) (B : Objective f g L μ f₀)
    (hl : Lower f g ν) (γ : ℝ) (x : E) (N : ℕ) :
    f ((gd γ g)^[N] x)-f₀ ≤ rate (μ/L) (ν/L) (γ*L)^N*(f x-f₀) := by
  have hh := (exact_rate H.valid (γ*L)).upper (B.normalize H.pos)
    (B.normalized_pl H.pos) (normalize_lower B H.pos hl) (B.normalized_nn H.pos) x N
  rw [B.step_eq] at hh
  change L⁻¹*(f ((gd γ g)^[N] x)-f₀) ≤ rate (μ/L) (ν/L) (γ*L)^N*(L⁻¹*(f x-f₀)) at hh
  rw [mul_left_comm _ L⁻¹] at hh
  exact le_of_mul_le_mul_left hh (inv_pos.mpr H.pos)

theorem global_sharp (H : Range L μ ν) (γ : ℝ) :
    ∃ (f : Plane → ℝ) (g : Plane → Plane) (x : Plane),
      Objective f g L μ 0 ∧ Lower f g ν ∧ (∃ u, f u = 0) ∧ 0 < f x ∧
        ∀ N : ℕ, f ((gd γ g)^[N] x) = rate (μ/L) (ν/L) (γ*L)^N * f x := by
  obtain ⟨F,x,hp,hl,hn,⟨u,hu⟩,hx,hN⟩ := (exact_rate.{0} H.valid (γ*L)).sharp
  refine ⟨_,_,x,scale_obj H.pos hp hn,scale_lower H.pos hl,
    ⟨u,by rw [hu,mul_zero]⟩,mul_pos H.pos hx,?_⟩
  have he : gd γ (fun y => L • F.g y) = step F (γ*L) := by
    ext y
    rw [gd,step,smul_smul]
  intro N
  rw [he,hN]
  ring

def results (L μ ν γ : ℝ) (N : ℕ) : Set ℝ :=
  { y | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (f : E → ℝ) (g : E → E) (f₀ : ℝ) (x : E),
    Objective f g L μ f₀ ∧ Lower f g ν ∧ IsGLB (Set.range f) f₀ ∧ f₀ < f x ∧
      y = (f ((gd γ g)^[N] x)-f₀)/(f x-f₀) }

theorem worst_case (H : Range L μ ν) (γ : ℝ) (N : ℕ) :
    IsGreatest (results L μ ν γ N) (rate (μ/L) (ν/L) (γ*L)^N) := by
  constructor
  · obtain ⟨f,g,x,B,hL,⟨u,hu⟩,hx,hN⟩ := global_sharp H γ
    refine ⟨Plane,inferInstance,inferInstance,inferInstance,f,g,0,x,B,hL,?_,hx,?_⟩
    · exact IsLeast.isGLB ⟨⟨u,hu⟩,by rintro _ ⟨w,rfl⟩;exact B.lower w⟩
    · rw [hN,sub_zero,sub_zero,mul_div_cancel_right₀ _ hx.ne']
  · rintro _ ⟨E,instE,instI,instC,f,g,f₀,x,B,hl,_,hx,rfl⟩
    exact (div_le_iff₀ (sub_pos.mpr hx)).mpr (global_upper H B hl γ x N)

def optimal (L μ ν : ℝ) := bestStep (μ/L) (ν/L)/L

theorem best_global (H : Range L μ ν) {N : ℕ} (hN : 0 < N)
    (hγ : γ ≠ optimal L μ ν) :
    sSup (results L μ ν (optimal L μ ν) N) < sSup (results L μ ν γ N) := by
  rw [(worst_case H _ _).csSup_eq,(worst_case H _ _).csSup_eq,optimal,div_mul_cancel₀ _ H.pos.ne']
  exact optimal_N H.valid (mt (eq_div_iff H.pos.ne').2 hγ) hN

#print axioms worst_case
#print axioms best_global
end PL01.Family
