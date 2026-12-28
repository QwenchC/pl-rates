import Papers.DahliaMinimax
import Family.Restart
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Physical
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

open Oracle Slate
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {L μ z H h b δ : ℝ} {f : E → ℝ} {g : E → E} {x₀ : E}

variable {p : ℝ}

lemma pair_runs (F : Smooth E) (a b : ℝ) :
    query F (Dual.policy (a-1) a (b*a)) 2=pair a b F.g 0 := by
  rw [Decimals.policy_eq]
  simp only [Decimals.result,Decimals.second,pair,gd,zero_sub,neg_smul,sub_zero]
  module

lemma normalized_range (hp : p∈Ioo (0:ℝ) 1) : Range 1 p 0 :=
  ⟨hp.1,hp.2.le,by norm_num,hp.1.le⟩

lemma baseline (hp : p∈Ioo (0:ℝ) 1) :
    lineRate 1 p 0^2=Profile.root p^4 := by
  simp only [lineRate,optimum,div_one]
  exact Profile.reference hp

/-- The objective is strictly better than the best constant step comparison.
    Here the auxiliary two-step bound is supplied by Paper I. -/
theorem strictly_better (hp : p∈Ioo (0:ℝ) 1) : objective p<Profile.root p^4 := by
  obtain ⟨b,hb,h⟩ := restart_gain.{0} (normalized_range hp) hp.2 hp.1
  obtain ⟨R,hr,hR⟩ := h b (right_mem_Ioc.mpr hb)
  have hd : 3≤Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank];simp
  have hl := (exact_all _ hp.1 hp.2 zero_lt_one).2.2 hd
  refine lt_of_le_of_lt (hl.2 ?_) (hr.2.trans_eq (baseline hp))
  let a := optimal 1 p 0
  refine ⟨Dual.policy (a-1) a (b*a),Dual.span_policy ..,?_⟩
  intro F hF ht
  have ho : Objective F.f F.g 1 p 0 :=
    ⟨F.grad,fun x y => by simpa using F.lip x y,
      fun x => hF.2.2.1 (mem_range_self x),fun x => by simpa using hF.2.1 x⟩
  have hw := hR ho hF.1 0
  rw [pair_runs]
  simpa only [ht,sub_zero,a] using hw

theorem gain_pos (hp : p∈Ioo (0:ℝ) 1) : 0<Profile.gain objective p := by
  rw [Profile.gain,sub_pos,div_lt_one (pow_pos (Profile.pos (Ioo_subset_Ico_self hp)) 4)]
  exact strictly_better hp

theorem reference_methods (hp : p∈Ioo (0:ℝ) 1) :
    IsGreatest (results 1 p 0 (optimal 1 p 0) 2) (Profile.root p^4) ∧
    IsGreatest (lineResults 1 p 0 univ 2) (Profile.root p^4) := by
  rw [← baseline hp]
  have hv := normalized_range hp
  refine ⟨?_,convex_line_worst hv le_rfl (mem_univ _) 2⟩
  simpa only [optimal,lineRate,optimum,div_one,mul_one] using worst_case hv (optimal 1 p 0) 2

/-- The degenerate extreme p = 1 needs just a single normalized step. -/
theorem at_one (B : Objective f g L L z) (hL : 0<L) (x : E) :
    f (gd (1/L) g x)=z := by
  have h := upper_quad (B.normalize hL) x (x-(B.normalize hL).g x)
  have hu := B.normalized_pl hL x
  rw [div_self hL.ne'] at hu
  rw [sub_self,norm_zero] at h
  have hs : (B.normalize hL).f (x-(B.normalize hL).g x)≤0 := by linarith
  change L⁻¹*(f (x-L⁻¹ • g x)-z)≤0 at hs
  rw [gd,one_div]
  exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right hs (inv_pos.mpr hL))) (B.lower _)

end PL01.Family.TwoQuery.Physical
