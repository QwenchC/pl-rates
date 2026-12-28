import Papers.TrailMotion
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

variable {Z : Set E} {L : Set (E × ℝ)} {χ : ℝ → E} {F : Smooth E}

def Perp (Z : Set E) (Y : E) := ∀ x ∈ Z, ⟪x,Y⟫=0
def Pays (Y v B : E) (e : ℝ) (w : E × ℝ) :=
  1 ≤ ⟪w.1,v⟫ ∧ w.2-⟪w.1,Y⟫ ≤ e ∧ ⟪w.1,B⟫ ≤ e-(w.2-⟪w.1,Y⟫)

omit [CompleteSpace E]
lemma Pays.lo {w : E × ℝ} (h : Pays Y v B e w) (hs : r ∈ Icc (0:ℝ) 1) :
    w.2-⟪w.1,Y⟫+r*⟪w.1,B⟫ ≤ e := by
  have hw := sub_nonneg.mpr h.2.1
  linarith only [mul_le_mul_of_nonneg_left h.2.2 hs.1,
    mul_le_mul_of_nonneg_right hs.2 hw]

lemma Motion.fits (h : Motion a d (level a e) A v B)
    (hy : ⟪A,A⟫ ≤ ⟪A,Y⟫) (yo : Perp Z Y) (vo : Perp Z v) (bo : Perp Z B)
    (p : ∀ w ∈ L, Pays Y v B e w) : fits a A Z L Y e := by
  refine ⟨line a d (level a e) Y v B,⟨h.nn,fun u hu t ht => h.travel u hu t ht Y,
    fun _ hu => h.side hy hu,?_,?_⟩,line_end h.time.1 _ _ _⟩
  · intro u hu x hx
    simp only [line,inner_add_right,inner_sub_right,real_inner_smul_right,yo _ hx,vo _ hx,bo _ hx]
    ring
  · intro u hu U b hw
    have hh := p _ hw
    have hi : b-⟪U,Y⟫+share d u*⟪U,B⟫ ≤ e := hh.lo (share_mem h.time.1 hu)
    have hs : 0 ≤ 1-u^2 :=
      sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hu.1 hu.2 2)
    have hx : 1 ≤ ⟪U,v⟫ := hh.1
    have hg := mul_le_mul_of_nonneg_left hx (mul_nonneg h.nn hs)
    rw [line,inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have hz := div_mul_cancel₀ (level a e*(1-u^2)) h.pos.ne'
    have he : level a e=1+a*e := rfl
    linarith only [hg,mul_le_mul_of_nonneg_left hi h.pos.le,he,
      congrArg (fun r => r*⟪U,v⟫) hz]

lemma flat (ha : 0<a) (he : level a e ∈ Icc (0:ℝ) 1)
    (hv : ‖v‖^2 ≤ 1/2) (hA : 0 ≤ ⟪A,v⟫) :
    Motion a 1 (level a e) A v (0:E) := by
  refine ⟨ha,⟨zero_lt_one,le_rfl⟩,he.1,?_,?_,hA,?_⟩
  · simp [he.1]
  · simp only [tipVel,smul_zero,sub_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (2*level a e)),
      mul_le_mul_of_nonneg_left he.2 he.1]
  · simp only [tipVel,smul_zero,sub_zero,real_inner_smul_right]
    exact mul_nonneg (mul_nonneg (by norm_num) he.1) hA

end Coin.Trails
end PL01.Family
