import Family.RExpect
/-! Normalization of the hard function while preserving the adaptive protocol. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle


variable {D δ : ℝ} {F : Smooth E}

def fzoom (δ : ℝ) (F : Smooth E) (x : E) := δ^2 * F.f (δ⁻¹ • x)
def gzoom (δ : ℝ) (F : Smooth E) (x : E) := δ • F.g (δ⁻¹ • x)

lemma zoom_lip (h : 0 < δ) (F : Smooth E) (x y : E) :
    ‖gzoom δ F x-gzoom δ F y‖ ≤ ‖x-y‖ := by
  rw [gzoom,gzoom,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos h]
  refine (mul_le_mul_of_nonneg_left (F.lip _ _) h.le).trans ?_
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < δ⁻¹),
    ←mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

lemma zoom_strong (h : 0 < δ) (hf : Strong F 0) (x y : E) :
    fzoom δ F x+⟪gzoom δ F x,y-x⟫ ≤ fzoom δ F y := by
  have ht := hf (δ⁻¹ • x) (δ⁻¹ • y)
  simp only [zero_div,zero_mul,add_zero,←smul_sub,real_inner_smul_right] at ht
  have hg := mul_le_mul_of_nonneg_left ht (sq_nonneg δ)
  rw [mul_add,←mul_assoc,sq,mul_assoc δ δ δ⁻¹,mul_inv_cancel₀ h.ne',mul_one] at hg
  simpa only [fzoom,gzoom,real_inner_smul_left,sq] using hg

def zoom (h : 0 < δ) (hf : Strong F 0) : Smooth E where
  f := fzoom δ F
  g := gzoom δ F
  grad := by
    refine grad_of_lower (c:=0) le_rfl (L:=1) one_pos
      (fun x y => by simpa only [one_mul] using zoom_lip h F x y) ?_
    intro x v
    simpa only [zero_mul,sub_zero,add_sub_cancel_left] using zoom_strong h hf x (x+v)
  lip := zoom_lip h F

lemma Model.zoom (m : Model D F) (h : 0 < δ) : Model D (Coin.zoom h m.1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    simpa only [Coin.zoom,zero_div,zero_mul,add_zero] using zoom_strong h m.1 x y
  · intro x
    simp only [Coin.zoom,fzoom,gzoom,norm_smul,Real.norm_eq_abs,abs_of_pos h,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (m.2.1 (δ⁻¹ • x)) (sq_nonneg δ)]
  · rintro _ ⟨x,rfl⟩
    exact mul_nonneg (sq_nonneg δ) (m.2.2.1 (mem_range_self _))
  · intro u hu
    have he : u/δ^2 ≤ 0 := by
      apply m.2.2.2
      rintro _ ⟨x,rfl⟩
      have ht := hu (mem_range_self (δ • x))
      simp only [Coin.zoom,fzoom,inv_smul_smul₀ h.ne'] at ht
      rw [div_le_iff₀' (by positivity)]
      exact ht
    rwa [div_le_iff₀ (by positivity),zero_mul] at he

def rescale (δ : ℝ) (M : Alg E) : Alg E := fun h =>
  δ⁻¹ • M (h.map (fun p => (δ^2*p.1,δ • p.2)))

lemma output (h : 0 < δ) (hf : Strong F 0) (M : Alg E) :
    (zoom h hf).f (query (zoom h hf) M 2) = δ^2*F.f (query F (rescale δ M) 2) := by
  rfl

theorem unit_lower [FiniteDimensional ℝ E] {a : ℝ} (M : Alg E) (t : Small a δ)
    (hd : Module.finrank ℝ (Submodule.span ℝ {M []}) + 5 ≤ Module.finrank ℝ E) :
    ∃ F : Smooth E, Model (δ^2) F ∧ F.f 0=1 ∧
      1-loss a δ*δ^2 ≤ F.f (query F M 2) := by
  have hz := t.pos
  have he : Submodule.span ℝ {rescale δ M []} ≤ Submodule.span ℝ {M []} := by
    apply Submodule.span_le.mpr
    rintro x (rfl : x=rescale δ M [])
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hn := Submodule.finrank_mono he
  obtain ⟨F,hF,h0,h1⟩ := deterministic (H:=(δ^2)⁻¹) (rescale δ M) t
    (inv_mul_cancel₀ (by positivity)) (by omega)
  refine ⟨_,hF.zoom hz,?_,?_⟩
  · simp only [zoom,fzoom,smul_zero,h0,mul_inv_cancel₀ (by positivity : δ^2≠0)]
  · rw [output]
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg δ),
      mul_inv_cancel₀ (by positivity : δ^2≠0)]


