import Papers.OuterMargin
/-! A single radius keeps all near-centre identities and excludes any new line minimizer. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} {Y : E} 

variable [FiniteDimensional ℝ E]

lemma truncate (D : Template M o x B p H Q Y θ) :
    ∃ c ∈ Ioo (0:ℝ) 1, ∃ U C : ℝ, 0 < C ∧ ∀ b ≥ U, ∃ F : Smooth E,
      Pad F o x p (-M.m/(1-M.m)) H Q c Y θ ∧ ∃ L : ℝ, ∀ y, L ≤ ‖y-o‖ →
        F.f y = Cloud.rate b/2*‖y-o‖^2+C ∧ F.g y=Cloud.rate b • (y-o) := by
  let A := D.data
  let t := (1-p)/4
  have ht : 0 < t := div_pos (sub_pos.mpr A.hp.2) (by norm_num)
  let U := 2/t^2
  have hU : 0 < U := by unfold U;positivity
  have hu : 2 ≤ U*t^2 := (div_mul_cancel₀ _ (sq_pos_of_pos ht).ne').ge
  let w := probe Y H x
  let R := max (max ‖x-o‖ ‖w-o‖) (max √(U*B^2) √(8*M.value x))
  have hxR : ‖x-o‖ ≤ R := (le_max_left ..).trans (le_max_left ..)
  have hwR : ‖w-o‖ ≤ R := (le_max_right ..).trans (le_max_left ..)
  obtain ⟨c₀,hc,hc₀⟩ := D.uniform R
  obtain ⟨δ,hδ,hx,hline⟩ := A.line_room
  let c := min δ (min c₀ ((1-p)/2))
  have hδc : c ≤ δ := min_le_left .. 
  have hcc : c ≤ c₀ := (min_le_right ..).trans (min_le_left ..)
  have hpc : c ≤ (1-p)/2 := (min_le_right ..).trans (min_le_right ..)
  have hc' : 0 < c := lt_min hδ.1 (lt_min hc (half_pos (sub_pos.mpr A.hp.2)))
  let C := Cloud.offset B R
  have hC := Cloud.offset_pos B R
  refine ⟨c,⟨hc',hδc.trans_lt hδ.2⟩,max U 2,C,hC,fun b hb => ?_⟩
  obtain ⟨hUb,hb'⟩ := max_le_iff.mp hb
  have hb₀ := hU.le.trans hUb
  let N := D.cloud.lift hb₀ hC.le
  let F := Interp.smooth N
  have inside (y) (hy : ‖y-o‖ ≤ R) : F.g y=M.grad y ∧ F.f y=M.value y :=
    D.cloud.inside hb' hy rfl hb₀ hC.le
  have up (y) : F.f y ≤ ‖y-o‖^2/2 := D.cloud.upper _ _ y
  have en (y) : ‖F.g y‖^2/2 ≤ F.f y :=
    le_add_of_nonneg_left (D.cloud.nn hb₀ hC.le (N.mem y))
  have far (y) (hy : R < ‖y-o‖) :
      M.value x < F.f y ∧ 2*p*F.f y ≤ ‖F.g y‖^2 ∧ c*‖y-o‖^2 ≤ relief F p o y := by
    have hr := lt_of_le_of_lt (le_max_right _ _) hy
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hr
    have he := D.cloud.away hb₀ hC.le hU hUb
      (Real.sqrt_le_iff.mp h1.le).2 ht hu
    obtain ⟨h3,h4,h5⟩ := far_gain (F:=F) A.hp he (up y)
    exact ⟨by linarith only [h3,en y,Real.sq_sqrt (show 0 ≤ 8*M.value x from mul_nonneg (by norm_num) A.hx.le),pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)],h4,
      (mul_le_mul_of_nonneg_right hpc (sq_nonneg _)).trans h5⟩
  have hms : Margin F p o c := by
    refine ⟨?_,fun y => (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans (en y),up,?_,?_⟩
    · have h := en o
      have hi := up o
      rw [sub_self,norm_zero] at hi
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F.g o)])
    · intro y
      rcases le_or_gt ‖y-o‖ R with hy|hy
      · rw [(inside y hy).1,(inside y hy).2];exact D.pl y
      exact (far y hy).2.1
    intro y
    rcases le_or_gt ‖y-o‖ R with hy|hy
    · unfold relief room deficit
      rw [(inside y hy).1,(inside y hy).2]
      exact (mul_le_mul_of_nonneg_right hcc (sq_nonneg _)).trans (hc₀ y hy)
    exact (far y hy).2.2
  obtain ⟨hg,hf⟩ := inside x hxR
  refine ⟨F,⟨hms,Interp.lower N,A.hp,A.hH,A.hQ,hf.symm ▸ A.hx,
    A.nonzero,by rw [hg];exact A.error,?_,?_,?_,?_⟩, Cloud.limit b B C,fun y hy => ?_⟩
  · rw [hf,(inside w hwR).2];exact A.eqn
  · intro s he
    rw [hf]
    rcases le_or_gt ‖probe Y s x-o‖ R with hy|hy
    · rw [(inside _ hy).2];exact A.strict he
    exact (mul_lt_of_lt_one_left A.hx A.hQ.2).trans (far _ hy).1
  · rw [hf]
    exact hx.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left hδc _) (sq_nonneg _))
  · intro s
    rw [hf]
    exact (hline s).trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left hδc _) (sq_nonneg _))
  exact (D.cloud.outside hb' hC.le hb₀ hy).symm

end PL01.Family.Ties
