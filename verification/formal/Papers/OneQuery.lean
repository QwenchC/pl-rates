import Papers.Lift
import Family.YView
/-! V, §8. A single pair of fixed instances, with identical public data,
obstructs every output rule at a fixed query (including randomized rules). -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.OneQuery
open Submodule Module
variable {p ℓ e h R η : ℝ} {x v U : E} {F : Smooth E}

structure Trap (F : Smooth E) (p ℓ e R : ℝ) (v U : E) : Prop where
  ad : Admissible F p ℓ
  init : F.f 0 = 1
  readout : ‖v - F.g 0‖ ≤ e * ‖F.g 0‖
  orth : ⟪U,v⟫ = 0
  bound : ∀ z, R + ⟪U,z⟫ ≤ F.f z

lemma normalize (H : Valid p ℓ) (W : Wall F p ℓ e h R η x v) :
    ∃ (G : Smooth E) (w U : E), Trap G p ℓ e R w U := by
  let c := √(F.f x)
  have hc : 0 < c := sqrt_pos.mpr W.start
  have hs : c^2 = F.f x := sq_sqrt W.start.le
  let A := LinearIsometryEquiv.refl ℝ E
  let u := F.g (x-h • v)
  refine ⟨View.model F x hc A,c⁻¹ • v,c⁻¹ • u, View.admissible hc A W.ad x,?_,?_,?_,?_⟩
  · simp [View.model,View.point,hs,W.start.ne']
  · change ‖c⁻¹ • v - c⁻¹ • F.g (x + c • A 0)‖ ≤ e*‖c⁻¹ • F.g (x + c • A 0)‖
    rw [map_zero,smul_zero,add_zero,← smul_sub,norm_smul,norm_smul,W.error]
    exact le_of_eq (mul_left_comm _ _ _)
  · rw [real_inner_smul_left, real_inner_smul_right, show ⟪u,v⟫ = 0 from W.orth]
    ring
  intro z
  change R + ⟪c⁻¹ • u,z⟫ ≤ F.f (x+c • z)/c^2
  rw [real_inner_smul_left, le_div_iff₀ (sq_pos_of_pos hc)]
  have w := W.support (x+c • z)
  rw [W.value,show x + c • z - (x - h • v) = c • z + h • v by abel,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,W.orth] at w
  have ha : R * F.f x + c * ⟪u,z⟫ ≤ F.f (x+c • z) := by
    unfold u
    linarith only [w, mul_nonneg (div_nonneg H.hp.le zero_le_two) (sq_nonneg ‖c • z+h • v‖)]
  rw [← hs] at ha
  field_simp
  linarith only [ha]

def Instance (F : Smooth E) (p ℓ e : ℝ) (x : E) (r : ℝ) (w : E) : Prop :=
  Admissible F p ℓ ∧ F.f 0 = 1 ∧ F.f x = r ∧ ‖w-F.g x‖ ≤ e * ‖F.g x‖

lemma transport {G : Smooth D} {w u : D} (H : Valid p ℓ) (he : 0 ≤ e)
    (t : Trap G p ℓ e R w u) (J : D →ₗᵢ[ℝ] E) (hx : Lift.project J x = 0) :
    Instance (Lift.extend J G) p ℓ e x (1+‖x‖^2/2) (J w+x) ∧
    ∀ z, R+⟪J u,z⟫ ≤ (Lift.extend J G).f z := by
  refine ⟨⟨Lift.admissible J G H t.ad,?_,?_,?_⟩,?_⟩
  · simp [Lift.value,Lift.rest,t.init]
  · simp [Lift.value,Lift.rest,hx,t.init]
  · rw [Lift.gradient,hx,show Lift.rest J x = x by simp [Lift.rest,hx],
      add_sub_add_right_eq_sub,← map_sub,J.norm_map]
    apply t.readout.trans
    apply mul_le_mul_of_nonneg_left _ he
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real, Lift.dual, hx,inner_zero_right,J.norm_map]
    linarith only [sq_nonneg ‖x‖]
  intro z
  rw [Lift.dual,Lift.value]
  exact (t.bound _).trans (le_add_of_nonneg_right (by positivity))

theorem pair (H : Valid p ℓ) (he : 0 ≤ e) (he' : e < 1) (B : Best p ℓ e h)
    (J : Plane →ₗᵢ[ℝ] E) (hx : Lift.project J x = 0) :
    ∃ (F G : Smooth E) (w : E),
      Instance F p ℓ e x (1+‖x‖^2/2) w ∧ Instance G p ℓ e x (1+‖x‖^2/2) w ∧
      ∀ z : E, 2 * factorSq p ℓ h e ≤ F.f z + G.f z := by
  obtain ⟨P,a,b,_,W⟩ := best_wall H he he' B
  obtain ⟨S,w,u,t⟩ := normalize H W
  let A := (ℝ ∙ w).reflection
  have aw : A w = w := reflection_mem_subspace_eq_self (mem_span_singleton_self _)
  have au : A u = -u :=
    reflection_mem_subspace_orthogonalComplement_eq_neg
      (mem_orthogonal_singleton_iff_inner_left.mpr t.orth)
  let K := J.comp A.toLinearIsometry
  have hk : Lift.project K x = 0 := by
    apply ext_inner_left ℝ
    intro y
    rw [← Lift.dual,inner_zero_right]
    change ⟪J (A y),x⟫ = 0
    rw [Lift.dual,hx,inner_zero_right]
  have hw : K w = J w := congrArg J aw
  have hu : K u = -J u := by change J (A u) = _; rw [au,map_neg]
  obtain ⟨f,hf⟩ := transport H he t J hx
  obtain ⟨g,hg⟩ := transport H he t K hk
  rw [hw] at g
  refine ⟨_,_,_,f,g,fun z => ?_⟩
  have hg' := hg z
  rw [hu,inner_neg_left] at hg'
  linarith only [hf z,hg']

end Relative.OneQuery
end PL01.Family
