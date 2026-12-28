import Papers.RillGram
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {F : Smooth E}

variable {D : Ref E} {P U : E}
def budget (N : ℝ) := N+N^2/2+400*N+W*200^2

lemma approx (H : Control D c) (hu : ‖U‖≤200*D.r^2)
    (h : D.h≤D.F.f (D.out+W • (P+U))) :
    ⟪D.C,P⟫≤(1/2+W)*‖P‖^2+budget c*D.r^2 := by
  have hh := (le_abs_self _).trans (D.F.quadratic D.out (W • (P+U)))
  have x := H.np
  have y := H.rn
  have w := wp
  have hm := (real_inner_le_norm (D.C-negGrad D.F D.out) P).trans
    (mul_le_mul_of_nonneg_right H.near (norm_nonneg _))
  rw [inner_sub_left] at hm
  have hc := real_inner_le_norm (-(negGrad D.F D.out)) U
  rw [norm_neg,inner_neg_left] at hc
  have ht := hc.trans (mul_le_mul H.no hu (norm_nonneg _) (by positivity))
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hu.trans
    (mul_le_mul_of_nonneg_left H.rs (by norm_num))) 2
  have he : ‖P+U‖^2≤2*‖P‖^2+2*(200*D.r)^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le P U) 2,hb,
      sq_nonneg (‖P‖-‖U‖)]
  rw [real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    show D.F.g D.out= -negGrad D.F D.out by simp [negGrad],inner_neg_left,
    inner_add_right] at hh
  have hl : 1≤W := by linarith only [Wl]
  rw [budget]
  apply le_of_mul_le_mul_left _ w
  linear_combination hh+H.value+h+W*ht+W*hm+W/2*sq_nonneg (‖P‖-c*D.r)+
    W^2/2*he+c*D.r^2*hl

lemma extra (H : Live D η ε) (hb : b∈Icc (0:ℝ) 1) :
    let P := negGrad D.F (D.x+(b*a) • D.gen)-D.B
    ⟪D.C,P⟫ ≤ (1/2+W)*‖P‖^2+budget referenceCost*D.r^2 := by
  let Y := D.x+(b*a) • D.gen
  have hx : (W+b*a) • D.gen=Y := add_smul _ _ _
  obtain ⟨g,hg,he⟩ := H.every (W+b*a)
  rw [hx] at hg he
  have hv : ‖Y‖≤64 := by
    rw [←hx,norm_smul,Real.norm_eq_abs,abs_of_pos
      (add_pos_of_pos_of_nonneg wp (mul_nonneg hb.1 ap.le))]
    have hh : W+b*a≤4 := by
      linarith only [Wu,mul_le_of_le_one_left ap.le hb.2,au]
    exact (mul_le_mul hh H.gen_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h₁ : ‖negGrad D.F Y‖≤72 := by linarith! only [grow_at D.F Y,H.first,hv]
  have h₂ : ‖D.B‖≤56 := by
    have h₃ := mul_le_mul Wu H.gen_norm (norm_nonneg _) (by norm_num)
    rw [Ref.B]
    have h₄ := grow_at D.F D.x
    rw [Ref.x,norm_smul,Real.norm_eq_abs,abs_of_pos wp] at h₄
    linarith! only [h₄,H.first,h₃]
  have heps : ε≤D.r^2 := by
    have := H.nn
    rw [H.mag,sq_sqrt (by positivity)]
    linarith only [sq_nonneg η]
  have hu : ‖g-D.f‖≤200*D.r^2 := by
    linarith only [norm_sub_le g D.f,hg,H.next,mul_le_mul_of_nonneg_left h₁ H.nn,
      mul_le_mul_of_nonneg_left h₂ H.nn,heps,sq_nonneg D.r]
  apply approx H.toShared.control hu
  apply he
  rw [Submodule.mem_span_pair]
  refine ⟨1+W,W,?_⟩
  change _=D.out+W • (negGrad D.F Y-D.B+(g-D.f))
  rw [Ref.out,Ref.readB]
  module

end PL01.Family.Coin.Noise.OracleGame.Micro
