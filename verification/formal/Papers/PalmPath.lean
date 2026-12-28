import Papers.PalmArena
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

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}

namespace Haven
variable (f : Haven E q ε ξ ω R)
def Legal (Y : E) (e : ℝ) :=
  ∃ χ, Path ε f.A {(0:E)} f.menu e χ ∧ (∀ u ∈ Icc (0:ℝ) 1, ‖χ u-f.A‖ ≤ R) ∧ χ 1=Y
def vault (δ : ℝ) : Set (E × ℝ) :=
  {v | ∃ e χ u, Path ε f.A {(0:E)} f.menu e χ ∧ (∀ t ∈ Icc (0:ℝ) 1, ‖χ t-f.A‖ ≤ R) ∧
    u ∈ Icc (0:ℝ) 1 ∧ v=(δ • χ u,u^2*level ε e)}

lemma path (h : Motion ε d (level ε e) f.A v B) (hy : ⟪f.A,f.A⟫ ≤ ⟪f.A,Y⟫)
    (p : ∀ w ∈ f.menu, Pays Y v B e w)
    (bnd : ∀ u ∈ Icc (0:ℝ) 1, ‖line ε d (level ε e) Y v B u-f.A‖ ≤ R) : f.Legal Y e := by
  refine ⟨line ε d (level ε e) Y v B,⟨h.nn,fun u hu t ht => h.travel u hu t ht Y,
    fun _ hu => h.side hy hu,?_,?_⟩,bnd,line_end h.time.1 _ _ _⟩
  · rintro u hu x hx
    rw [mem_singleton_iff.mp hx,inner_zero_left]
  · intro u hu U b hw
    have hh := p _ hw
    have hi : b-⟪U,Y⟫+share d u*⟪U,B⟫ ≤ e := hh.lo (share_mem h.time.1 hu)
    have hs : 0 ≤ 1-u^2 :=
      sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hu.1 hu.2 2)
    have hx : 1 ≤ ⟪U,v⟫ := hh.1
    have hg := mul_le_mul_of_nonneg_left hx (mul_nonneg h.nn hs)
    rw [line,inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have hz := div_mul_cancel₀ (level ε e*(1-u^2)) h.pos.ne'
    have he : level ε e=1+ε*e := rfl
    linarith only [hg,mul_le_mul_of_nonneg_left hi h.pos.le,he,
      congrArg (fun r => r*⟪U,v⟫) hz]

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family
