import Family.Corridor
/-! Right continuity of the best constant factor as the PL parameter increases at fixed lower curvature. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Remote
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace E] [CompleteSpace V]
variable {K p ℓ t s δ : ℝ} {x y : E} 
open ContinuousLinearMap

variable (κ : Param) {z : ℝ}

def shifted (u : ℝ) : Param where
  a := κ.a+u^2
  m := κ.m
  ha := add_pos_of_pos_of_nonneg κ.ha (sq_nonneg _)
  hm := κ.hm
  hA := by linarith only [κ.hA,sq_nonneg u]

@[simp] lemma shift0 : shifted κ 0=κ := by simp [shifted]

lemma pl_gt {u : ℝ} (hu : 0 < u) : κ.p < (shifted κ u).p := by
  have ha := κ.ha
  simp only [Param.p,shifted]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [sq_pos_of_pos hu]

lemma b_cont : Continuous (fun t => (shifted κ t).b) := by
  have hh : ∀ t, (shifted κ t).a ≠ 0 := fun t => (shifted κ t).ha.ne'
  unfold Param.b
  exact Continuous.div (by simp only [Param.A,shifted];fun_prop) (by simp only [shifted];fun_prop) hh

lemma phi_cont (z v : ℝ) : Continuous (fun t => F (shifted κ t) z v) := by
  have ha : Continuous (fun t => (shifted κ t).a) := by simp only [shifted];fun_prop
  have hk : Continuous (fun t => (shifted κ t).K) := (b_cont κ).sqrt
  have hK : ∀ t, (shifted κ t).K ≠ 0 := fun t => (shifted κ t).Kpos.ne'
  by_cases hm : κ.m=0
  · have hh : ∀ t, 2*(shifted κ t).a ≠ 0 :=
      fun t => (mul_pos (by norm_num) (shifted κ t).ha).ne'
    have he (t : ℝ) : (shifted κ t).m=0 := hm
    simp only [F,he,ite_true]
    exact (continuous_const.div (continuous_const.mul ha) hh).sub continuous_const
  have he (t : ℝ) : (shifted κ t).m ≠ 0 := hm
  simp only [F,ite_eq_right (he _),angle]
  change Continuous (fun t => (arctan z+(shifted κ t).K*
      (arctan (v/(shifted κ t).K)-arctan (z/(shifted κ t).K))-arctan (target κ z v))/κ.m)
  fun_prop

lemma root_cont_shift (hz : 0 ≤ z) :
    ContinuousAt (fun t => Family.root (shifted κ t) z) 0 := by
  rw [ContinuousAt,shift0]
  apply tendsto_order.mpr
  constructor
  · intro v hv
    rcases le_or_gt v 0 with h|h
    · exact Eventually.of_forall fun t => h.trans_lt (root_pos _ hz)
    have hn := F_left κ hz h hv
    have hh : ∀ᶠ t in 𝓝 (0:ℝ), F (shifted κ t) z v < 0 :=
      (phi_cont κ z v).continuousAt.eventually_lt continuousAt_const (by simpa using hn)
    exact hh.mono fun _ ht => lt_root_of_F _ hz ht
  intro v hv
  have hp := F_right κ hz hv
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), 0 < F (shifted κ t) z v :=
    continuousAt_const.eventually_lt (phi_cont κ z v).continuousAt (by simpa using hp)
  exact hh.mono fun _ ht => root_lt_of_F _ hz ((root_pos _ hz).trans hv) ht

lemma dir_shift (hz : 0 ≤ z) : ContinuousAt (fun t => direction (shifted κ t) z) 0 := by
  have hh := root_cont_shift κ hz
  change ContinuousAt (fun t => z*(Family.root (shifted κ t) z+κ.m*z)-κ.n) 0
  fun_prop

lemma star_cont : ContinuousAt (fun t => starZ (shifted κ t)) 0 := by
  rw [ContinuousAt,shift0]
  apply tendsto_order.mpr
  constructor
  · intro v hv
    rcases le_or_gt v 0 with h|h
    · exact Eventually.of_forall fun t => h.trans_lt (star_spec _).1
    have hn := ((direction_mono κ) h.le (star_spec κ).1.le hv).trans_eq (star_spec κ).2
    have hh : ∀ᶠ t in 𝓝 (0:ℝ), direction (shifted κ t) v < 0 :=
      (dir_shift κ h.le).eventually_lt continuousAt_const (by simpa using hn)
    exact hh.mono fun t ht => ((direction_mono _).lt_iff_lt h.le (star_spec _).1.le).mp
      (ht.trans_eq (star_spec (shifted κ t)).2.symm)
  intro v hv
  have hp := (star_spec κ).1.trans hv
  have hn := (star_spec κ).2.symm.trans_lt ((direction_mono κ) (star_spec κ).1.le hp.le hv)
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), 0 < direction (shifted κ t) v :=
    continuousAt_const.eventually_lt (dir_shift κ hp.le) (by simpa using hn)
  exact hh.mono fun t ht => ((direction_mono _).lt_iff_lt (star_spec _).1.le hp.le).mp
    ((star_spec (shifted κ t)).2.trans_lt ht)

def optimumAt (P : Param) := rho P (starZ P)^2

lemma optimum_mem : optimumAt κ ∈ Ioo (0:ℝ) 1 :=
  ⟨sq_pos_of_pos (rho_pos _ _),(sq_lt_one_iff₀ (rho_pos _ _).le).mpr
    (rho_lt _ (star_spec κ).1.le)⟩

lemma opt_cont : ContinuousAt (fun t => optimumAt (shifted κ t)) 0 := by
  have hz := star_cont κ
  have h0 : starZ (shifted κ 0) ≠ 0 := (star_spec _).1.ne'
  have hb := (b_cont κ).continuousAt (x:=0)
  have hv : ContinuousAt (fun t => starV (shifted κ t) (starZ (shifted κ t))) 0 := by
    change ContinuousAt (fun t => κ.n/starZ (shifted κ t)-κ.m*starZ (shifted κ t)) 0
    fun_prop
  simp only [optimumAt,rho,← star_root,ratio_sq]
  refine (hb.add (hz.pow 2)).div (hb.add (hv.pow 2)) ?_
  exact (add_pos_of_pos_of_nonneg (shifted κ 0).bpos (sq_nonneg _)).ne'

theorem improve_param {q : ℝ} (hq : q < optimumAt κ) :
    ∃ k : Param, κ.p < k.p ∧ k.lower=κ.lower ∧ q < optimumAt k := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), q < optimumAt (shifted κ t) :=
    continuousAt_const.eventually_lt (opt_cont κ) (by simpa using hq)
  have ht0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,he⟩ := (ht0.and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨shifted κ t,pl_gt κ ht,rfl,he⟩

theorem smaller_saddle {q : ℝ} (h0 : 0 < q) (hq : q ≤ optimumAt κ) :
    Nonempty (Seed κ.p κ.lower q) := by
  obtain ⟨F,x,A,hx,_,hs⟩ := interior_saddle κ
  let V : Smooth Plane := {
    f := fun y => F.f (y+x)
    g := fun y => F.g (y+x)
    grad := fun y => by
      apply hasGradientAt_iff_hasFDerivAt.mpr
      have hh := (F.grad (y+x)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜:=ℝ) y).add_const x)
      simpa [Function.comp_def] using hh
    lip := fun y z => by simpa only [add_sub_add_right_eq_sub] using F.lip (y+x) (z+x) }
  have hA : Admissible V κ.p κ.lower := by
    obtain ⟨u,hu⟩ := A.attains
    refine ⟨fun y => A.pl _,?_,fun y => A.nn _,u-x,by simp [V,hu]⟩
    intro y z
    simpa only [V,add_sub_add_right_eq_sub] using A.lower (y+x) (z+x)
  have hr : 0 < ‖F.g x‖ := by
    have hv := (mul_pos (mul_pos (by norm_num) κ.pl_pos) hx).trans_le (A.pl x)
    exact (norm_nonneg _).lt_of_ne (by intro h;rw [← h] at hv;norm_num at hv)
  let e := (-‖F.g x‖⁻¹) • F.g x
  refine ⟨V,e,‖F.g x‖,?_,hr,?_,?_,hA,?_,h0,hq.trans_lt (optimum_mem κ).2⟩
  · simp [e,norm_smul,hr.ne']
  · simpa only [V,zero_add] using hx
  · simp [V,e,smul_smul,hr.ne']
  intro t
  have he : V.f (t • e)=F.f (step F (t/‖F.g x‖) x) := by
    change F.f (t • e + x)=_
    unfold e
    rw [smul_smul,mul_neg,neg_smul,add_comm,← sub_eq_add_neg,step,div_eq_mul_inv]
  rw [he]
  have h1 := hs (t/‖F.g x‖)
  have h2 := mul_le_mul_of_nonneg_right hq hx.le
  change q*F.f (0+x) ≤ _
  rw [zero_add]
  exact h2.trans ((le_add_of_nonneg_right (mul_nonneg (half_pos κ.pl_pos).le (sq_nonneg _))).trans h1)

#print axioms improve_param
end PL01.Family.Remote
