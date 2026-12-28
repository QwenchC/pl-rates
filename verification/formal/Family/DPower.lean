import Family.DPenalty
/-! Preserving the same PL parameter for every positive coefficient. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Radial
open Interp Interp.PairTest intervalIntegral
variable {p t u r c T S a : ℝ} {g w x y z : E}

variable {K : Set (E × ℝ)} {u : E × ℝ} {μ α b C d h : ℝ}

omit [CompleteSpace E] in
lemma grow (hμ : 0 < μ) (hC : 0 < C) (hα : C ≤ α) (hb : 0 < b)
    (hr : 0 < ‖x-z‖) (hpl : 2*μ*d ≤ ‖g‖^2) (h : Bound μ C x z g d) :
    2*μ*(d+b*‖x-z‖^α) ≤ ‖g+adjust α b (x-z)‖^2 := by
  let r := ‖x-z‖
  let S := √(‖g‖^2-2*μ*d)
  let l := α*(b*r^α)/r^2
  have hS : S^2=‖g‖^2-2*μ*d := sq_sqrt (sub_nonneg.mpr hpl)
  have hh : 0 < α := hC.trans_le hα
  have hl : 0 < l := by unfold l r;positivity
  have he : l*r^2=α*(b*r^α) := div_mul_cancel₀ _ (by positivity)
  have hp : 0 ≤ ⟪g,x-z⟫+r*S :=
    nonneg_of_mul_nonneg_right ((mul_nonneg hμ.le (sq_nonneg r)).trans h) hC
  have hi := le_trans h (mul_le_mul_of_nonneg_right hα hp)
  have hj : μ*(b*r^α) ≤ l*(⟪g,x-z⟫+r*S) := by
    apply le_of_mul_le_mul_left _ hh
    change μ*r^2 ≤ α*(⟪g,x-z⟫+r*S) at hi
    linarith only [mul_le_mul_of_nonneg_left hi hl.le,congrArg (μ*·) he]
  change 2*μ*(d+b*r^α) ≤ ‖g+l • (x-z)‖^2
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hl]
  change _ ≤ ‖g‖^2+2*(l*⟪g,x-z⟫)+(l*r)^2
  linarith only [hS,hj,sq_nonneg (S-l*r)]

omit [CompleteSpace E] in
theorem retain (hμ : 0 < μ) (hC : 0 < C) (hα : C ≤ α) (B : Body μ K)
    (h : ∀ u ∈ K, ∀ g, Support K 0 u g → ∀ z, Foot K u.1 z →
      Bound μ C u.1 z g u.2) :
    Preserves μ α K := by
  intro u hu z hz b hb g hg
  rcases (norm_nonneg (u.1-z)).eq_or_lt with e|e
  · have h0 : u.1=z := sub_eq_zero.mp (norm_eq_zero.mp e.symm)
    have hd := hg (z,0) hz.1 z hz.1
    rw [h0,sub_self,norm_zero] at hd ⊢
    simp only [Real.zero_rpow (hC.trans_le hα).ne',inner_zero_right,mul_zero,add_zero] at hd ⊢
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd) (sq_nonneg _)
  have hi := tilt_only B.cvx hu hz e hg
  have hh := grow hμ hC hα hb e (B.slope _ hu _ hi) (h _ hu _ hi _ hz)
  rwa [sub_add_cancel] at hh


omit [CompleteSpace E] in
lemma necessary (hμ : 0 < μ) (hC : 0 < C) (hα : 1 ≤ α)
    (hu : (0,1/(2*μ)) ∈ K) (hz : Foot K 0 z) (hg : Support K 0 (0,1/(2*μ)) g)
    (ht : Tight μ C g z) (hs : Preserves μ α K) : C ≤ α := by
  have hd := ht.2.1
  have hr : 0 < ‖(0:E)-z‖ := by simpa only [zero_sub,norm_neg] using hd
  have hp : 0 < ⟪g,-z⟫ := pos_of_mul_pos_right
    (ht.2.2 ▸ mul_pos hμ (sq_pos_of_pos hd)) hC.le
  have hl (n : ℕ) : 2*μ*‖z‖^2 ≤ 2*α*⟪g,-z⟫+time n*(α^2*‖z‖^α) := by
    have hb := time_pos n
    have he := hs _ hu _ hz _ hb _ (tilt_of hα hb hz hr hg)
    have ha : 0 < α := by linarith
    simp only [zero_sub,adjust,norm_neg,norm_add_sq_real,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < α*(time n*‖z‖^α)/‖z‖^2 by positivity),
      ht.1] at he
    have hy : 0 < ‖z‖^α := by positivity
    field_simp at he
    apply le_of_mul_le_mul_left _ hb
    apply le_of_mul_le_mul_left _ hy
    linarith only [he]
  have hi := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_const_nhds.add (time_lim.mul_const (α^2*‖z‖^α))) hl
  simp only [zero_mul,add_zero] at hi
  exact le_of_mul_le_mul_right (by linarith only [hi,ht.2.2]) hp

lemma index_gt_one (hp : p < 1) (hc : Critical p c) :
    1 < extent p c/c :=
  (one_lt_div hc.1).mpr (extent_gt hp ⟨hc.1,hc.2.1⟩)

theorem closed_power (ha : 0 < a) (hc : Critical 0 c) (_hα : 1 ≤ α)
    {K : Set (E × ℝ)} (B : Body a K) (h : extent 0 c/c ≤ α) :
    Preserves a α K :=
  retain ha (zero_lt_one.trans (index_gt_one zero_lt_one hc)) h B
    (fun _ hu _ hg _ hz => closed_bound ha hc B hu hg hz)

/-- Even in dimension two one needs the full power in the second radial
inequality. Here K ranges over genuine epigraphs. -/
theorem closed_iff (ha : 0 < a) (hc : Critical 0 c) (hα : 1 ≤ α) :
    (∀ K : Set (Plane × ℝ), Body a K → upwards K=K → (∃ z, (z,0) ∈ K) →
      Preserves a α K) ↔ extent 0 c/c ≤ α := by
  refine ⟨fun h => ?_,fun h _ B _ _ => closed_power ha hc hα B h⟩
  obtain ⟨K,z,g,B,he,hz,hu,hg,ht⟩ := closed_example ha hc
  exact necessary ha (zero_lt_one.trans (index_gt_one zero_lt_one hc)) hα hu hz hg ht
    (h K B he ⟨z,hz.1⟩)
