import Papers.LensRule
import Family.IPTwo
import Family.IPArity
/-! Completing the square for a sample and a specified minimizer. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}
open PairTest (sites sites_range)
open Arity (pin pin_rest)
variable {z : E} {x : Site E}

def offset (l : ℝ) (x : Site E) (z : E) := x.g+l • (z-x.y)
def level (a l : ℝ) (x : Site E) := ‖x.g‖^2-l*a*(x.radius a)^2

lemma gap (hl : 0 < l) (x : Site E) (u v : E) :
    ‖offset l x u-offset l x v‖=l*‖u-v‖ := by
  rw [offset,offset,add_sub_add_left_eq_sub,← smul_sub,sub_sub_sub_cancel_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos hl]

lemma terminal_offset (l : ℝ) (x : Site E) : offset l x x.y=x.g := by simp [offset]

lemma square (ha : 0 < a) (hr : 0 ≤ x.rest) (z : E) (u l : ℝ) :
    ‖offset l x z‖^2 = level a l x+l*a*(u*x.radius a)^2+
      2*l*(x.test (-l) z-u^2*x.rest) := by
  rw [offset,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,level,Site.test,← Site.height ha hr]
  ring

omit [InnerProductSpace ℝ E] in
lemma pr (z : E) (a : ℝ) : (pin z).radius a=0 := by simp [Site.radius,pin_rest]

omit [InnerProductSpace ℝ E] in
lemma py (z : E) : (pin z).y=z := by simp [pin,Site.y]

lemma locate {X : Bool → ℝ → E} (hl : 0 < l) (H : Walks a (-l) (sites x (pin z)) X) :
    X false 0=z := by
  have ht : ‖X true 0-X true 1‖ ≤ |(0:ℝ)-1| *(pin z).radius a :=
    H.travel true 0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)
  rw [pr,mul_zero,H.tip,sites,py] at ht
  rw [H.common (neg_neg_of_pos hl) false true]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ht (norm_nonneg _)))

lemma forward {X : Bool → ℝ → E} (ha : 0 < a) (hl : 0 < l)
    (H : Walks a (-l) (sites x (pin z)) X) :
    ‖x.y-z‖ ≤ x.radius a ∧ Fits a l (level a l x) (x.radius a) (offset l x z) x.g := by
  have h0 := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have h1 := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hdist := H.travel false 1 h1 0 h0
  rw [locate hl H,H.tip,sites] at hdist
  refine ⟨by simpa using hdist,?_⟩
  have hr : 0 ≤ x.rest := H.nn false
  have ht := x.radius_nn a
  rcases ht.eq_or_lt with he|hp
  · have hx : x.y=z := sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by simpa [← he] using hdist) (norm_nonneg _)))
    rw [← hx,terminal_offset]
    refine ⟨fun _ => x.g,rfl,rfl,fun s _ t _ => ?_,fun s _ => ?_⟩
    · simp;positivity
    simp [level,← he]
    positivity
  have part (u : ℝ) (hu : u ∈ Icc (0:ℝ) (x.radius a)) : u/x.radius a ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hu.1 ht,(div_le_one hp).mpr hu.2⟩
  refine ⟨fun t => offset l x (X false (t/x.radius a)),?_,?_,?_,?_⟩
  · rw [zero_div,locate hl H]
  · rw [div_self hp.ne',H.tip,sites,terminal_offset]
  · intro s hs t ht'
    rw [gap hl]
    apply mul_le_mul_of_nonneg_left _ hl.le
    exact (H.travel false _ (part s hs) _ (part t ht')).trans_eq (by
      change |s/x.radius a-t/x.radius a| *x.radius a=|s-t|
      rw [← sub_div,abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne'])
  intro s hs
  have hb : x.test (-l) (X false (s/x.radius a)) ≤ (s/x.radius a)^2*x.rest :=
    H.test false _ (part s hs) false
  rw [square ha hr _ (s/x.radius a),div_mul_cancel₀ _ hp.ne']
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr hb))

end Interp.Anchor
end PL01.Family
