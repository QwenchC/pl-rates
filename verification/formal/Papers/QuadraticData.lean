import Papers.NoisyAnalytic
import Family.Growth
import Papers.Pullback
import Family.XStrong
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Quadratic
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

open Metric Submodule
variable {A : E →ₗ[ℝ] E}
variable {q : ℝ} {o : E} {N : ℕ}

def Hessian (F : Smooth E) (A : E →ₗ[ℝ] E) :=
  ∀ x z, F.g (x+z) = F.g x+A z

lemma taylor (Q : Hessian F A) (x v : E) :
    F.f (x+v) = F.f x+⟪F.g x,v⟫+⟪A v,v⟫/2 := by
  let f := fun t : ℝ => F.f (x+t • v) - t*⟪F.g x,v⟫ - (t^2)*⟪A v,v⟫/2
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have hv := ((hasDerivAt_id' t).smul_const v).const_add x
    have hx := ((F.grad _).hasFDerivAt.comp_hasDerivAt t hv)
    have h1 := (hx.sub ((hasDerivAt_id' t).mul_const ⟪F.g x,v⟫)).sub
      ((((hasDerivAt_id' t).pow 2).mul_const ⟪A v,v⟫).div_const 2)
    convert h1 using 1
    all_goals try rfl
    simp [Q x (t • v) ]
    ring
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn (fun t _ => hd t)
  simp [f] at ht
  linarith only [ht]

def asSplit (F : Smooth E) : PG.Split E := ⟨F,univ,fun _ => 0⟩

lemma growth (hp : 0<p) (hp' : PL F p) (hl : Strong F ℓ) (hn : ∀ z, 0≤F.f z)
    (x : E) : ∃ z, F.f z=0 ∧ p*‖z-x‖^2≤2*F.f x := by
  have hu : (asSplit F).Data p ℓ := by
    refine ⟨hp,hl,?_,?_,?_,?_⟩
    · exact convexOn_const 0 convex_univ
    · simp only [PG.Split.epi,asSplit,mem_univ,true_and]
      exact isClosed_le (by fun_prop) (by fun_prop)
    · intro u _
      simpa [asSplit,PG.Split.F] using hn u
    · intro u _ v hv
      have hh := hv (v+u) (mem_univ _)
      simp [asSplit] at hh
      simpa [asSplit,PG.Split.F,hh] using hp' u
  obtain ⟨z,hz,he,hg⟩ := hu.growth (x:=x) (mem_univ _)
  have h0 := pow_le_pow_left₀ (mul_nonneg hp.le (norm_nonneg _)) hg 2
  rw [hu.rad_sq (mem_univ _)] at h0
  simp only [PG.Split.F,asSplit,add_zero] at he h0
  exact ⟨z,he,le_of_mul_le_mul_left (by linarith only [h0]) hp⟩

end Relative.Quadratic
end PL01.Family
