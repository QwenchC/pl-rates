import Family.PGUnit
/-! Sharp quadratic growth for weakly convex composite objectives via a discrete envelope chain. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Split
variable {A : Split E} {p ℓ β r : ℝ} {x y z : E}

def rad (A : Split E) (p : ℝ) (x : E) := √(2*p*A.F x)

lemma Data.rad_sq (h : A.Data p ℓ) (hx : x ∈ A.D) :
    (A.rad p x)^2=2*p*A.F x := by
  have hp := h.hp
  have h0 := h.nn x hx
  exact Real.sq_sqrt (by positivity)

lemma Data.growth_step (h : A.Data p ℓ) (hr : 0 < r) (hr' : 0 < ℓ+r)
    (hx : x ∈ A.D) :
    ∃ z ∈ A.D, A.rad p z + p*‖z-x‖ ≤ A.rad p x ∧ A.F z ≤ r/(r+p)*A.F x := by
  obtain ⟨z,hz,he⟩ := h.envelope hr hr' hx
  have hp := h.hp
  refine ⟨z,hz,?_,?_⟩
  · have h0 : 0 ≤ A.rad p x := Real.sqrt_nonneg _
    apply le_of_sq_le_sq _ h0
    rw [h.rad_sq hx]
    have e := sq_nonneg (A.rad p z-r*‖z-x‖)
    unfold sqdist at he
    apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul_of_nonneg_left he hp.le,
      mul_nonneg hp.le e,congrArg (fun a => (p+r)*a) (h.rad_sq hz)]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact (show A.F z*(r+p) ≤ (r+p)*(A.F z+r*sqdist x z) by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (by unfold sqdist; positivity)) (by positivity)).trans he

lemma Data.limit_zero {u : ℕ → E} (h : A.Data p ℓ) (hu : ∀ i, u i ∈ A.D)
    (hz : Tendsto u atTop (𝓝 z)) (hv : Tendsto (fun i => A.F (u i)) atTop (𝓝 0)) :
    z ∈ A.D ∧ A.F z=0 := by
  have ht := h.closed.mem_of_tendsto (hz.prodMk_nhds
    (hv.sub ((A.f.grad z).continuousAt.tendsto.comp hz))) (Eventually.of_forall
       (fun i => by
         change u i ∈ A.D ∧ A.r (u i) ≤ A.F (u i)-A.f.f (u i)
         simp [hu,F]))
  refine ⟨ht.1,le_antisymm ?_ (h.nn _ ht.1)⟩
  have hh : A.r z ≤ 0-A.f.f z := ht.2
  unfold F
  linarith only [hh]

lemma Data.chain (h : A.Data p ℓ) (hx : x ∈ A.D) :
    ∃ u : ℕ → E, u 0=x ∧ (∀ i, u i ∈ A.D) ∧
    (∀ i j, i ≤ j → A.rad p (u j)+p*‖u j-u i‖ ≤ A.rad p (u i)) ∧
    Tendsto (fun i => A.F (u i)) atTop (𝓝 0) := by
  let r := |ℓ|+1
  have hr : 0 < r := by unfold r;positivity
  have hr' : 0 < ℓ+r := by unfold r;linarith [neg_le_abs ℓ]
  have hp := h.hp
  let q := r/(r+p)
  have hq : 0 < q := by unfold q;positivity
  have hq' : q < 1 := (div_lt_one (by positivity : 0 < r+p)).mpr (by linarith)
  choose next hn hv hf using fun v : A.D => h.growth_step hr hr' v.2
  let a : ℕ → A.D := Nat.rec ⟨x,hx⟩ (fun _ v => ⟨next v,hn v⟩)
  let u (n : ℕ) : E := (a n).1
  refine ⟨u,rfl,fun i => (a i).2,?_,?_⟩
  · intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      have he : A.rad p (u (j+1))+p*‖u (j+1)-u j‖ ≤ A.rad p (u j) := hv (a j)
      have e := dist_triangle (u (j+1)) (u j) (u i)
      simp only [dist_eq_norm] at e
      linarith only [he,ih,mul_le_mul_of_nonneg_left e hp.le]
  · have ht : Tendsto (fun n : ℕ => q^n*A.F x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const (A.F x)
    refine squeeze_zero (fun n => h.nn _ (a n).2) ?_ ht
    intro n
    induction n with
    | zero => simp [u,a]
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (hf (a n)).trans (mul_le_mul_of_nonneg_left ih hq.le)

/-- The normalization by zero is automatic. Each finite value controls
the distance to an actual minimizer, with the best growth constant. -/
theorem Data.growth (h : A.Data p ℓ) (hx : x ∈ A.D) :
    ∃ w ∈ A.D, A.F w=0 ∧ p*‖w-x‖ ≤ A.rad p x := by
  obtain ⟨u,h0,hu,ha,hv⟩ := h.chain hx
  have hp := h.hp
  have ht : Tendsto (fun i => A.rad p (u i)) atTop (𝓝 0) := by
    simpa [rad] using (hv.const_mul (2*p)).sqrt
  have hs (i j : ℕ) (hij : i ≤ j) : p*‖u j-u i‖ ≤ A.rad p (u i) :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (ha i j hij)
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      (ht.eventually (gt_mem_nhds (show 0 < p*ε by positivity)))
    refine ⟨n,?_⟩
    intro i hi j hj
    rw [dist_eq_norm]
    apply lt_of_mul_lt_mul_left _ hp.le
    rcases le_total j i with hji|hij
    · exact (hs j i hji).trans_lt (hn j hj)
    · rw [norm_sub_rev]
      exact (hs i j hij).trans_lt (hn i hi)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨hd,hz⟩ := h.limit_zero hu hw hv
  refine ⟨w,hd,hz,?_⟩
  apply le_of_tendsto ((hw.sub_const x).norm.const_mul p)
  exact Eventually.of_forall (fun i => by simpa [h0] using hs 0 i (Nat.zero_le i))

def Unique (A : Split E) := ∀ x ∈ A.D, A.F x=0 → ∀ y ∈ A.D, A.F y=0 → x=y

theorem Data.unique (h : A.Data p ℓ) (hℓ : 0 < ℓ) : A.Unique := by
  intro x hx h0 y hy h1
  have hb := h.mid (r:=0) le_rfl x hy hx
  simp only [aux,zero_mul,add_zero,h0,h1] at hb
  by_contra hn
  have hpos : 0 < ℓ/4*‖x-y‖^2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_sub_pos_iff.mpr hn))
  obtain ⟨z,hz,he⟩ := h.minimizer (r:=0) le_rfl (by linarith) hx
  rw [← he] at hb
  simp only [aux,zero_mul,add_zero] at hb
  linarith only [hb,hpos,h.nn z hz]

end Split

namespace Sector

omit [CompleteSpace E] in
lemma reflect (B : Sector E) (x : E) : ‖x-(2:ℝ) • B.g x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [B.projection x]

omit [CompleteSpace E] in
lemma backward (B : Sector E) {β ℓ : ℝ} (hℓ : ℓ ≤ 1) (hb : 2*β ≤ 1+ℓ) (x : E) :
    ‖B.slope ℓ β x‖ ≤ (1-β)*‖x‖ := by
  let c := (1+ℓ-2*β)/2
  let d := (1-ℓ)/2
  have hc : 0 ≤ c := by unfold c;linarith only [hb]
  have hd : 0 ≤ d := by unfold d;linarith only [hℓ]
  rw [show B.slope ℓ β x=d • (x-(2:ℝ) • B.g x) - c • x by unfold slope c d;module]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg hd]
  have h := mul_le_mul_of_nonneg_left (B.reflect x) hd
  unfold c d at *
  linarith only [h]

end Sector

namespace Split
variable {A : Split E} {p ℓ β : ℝ} {x y : E}

theorem Update.largePL (h : A.Update β x y) (H : A.Data p ℓ)
    (hu : A.Unique) (hℓ : ℓ ≤ 1) (hb : 2*β ≤ 1+ℓ) (hp : 1-β < p) :
    A.F y ≤ ((1-β)/(p-(1-β)))^2*A.F x := by
  obtain ⟨w,hw,h0,hd⟩ := H.growth h.1
  obtain ⟨z,hz,h1,he⟩ := H.growth h.2.1
  have e := hu z hz h1 w hw h0
  subst z
  obtain ⟨B,hy,_⟩ := H.coordinates hℓ h
  have hu' : A.rad p y ≤ (1-β)*‖x-y‖ := by
    refine le_trans ?_ (B.backward hℓ hb _)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rwa [H.rad_sq h.2.1]
  have ha : 0 ≤ 1-β := by linarith only [hb,hℓ]
  have hpos := H.hp
  have hc := dist_triangle x w y
  rw [dist_comm x w,dist_eq_norm,dist_eq_norm,dist_eq_norm] at hc
  have hh : (p-(1-β))*A.rad p y ≤ (1-β)*A.rad p x := by
    linarith only [mul_le_mul_of_nonneg_left hu' hpos.le,
      mul_le_mul_of_nonneg_left (add_le_add hd he) ha,
      mul_le_mul_of_nonneg_left hc (mul_nonneg ha hpos.le)]
  have hk := sub_pos.mpr hp
  have hl := pow_le_pow_left₀ (mul_nonneg hk.le (show 0 ≤ A.rad p y from Real.sqrt_nonneg _)) hh 2
  rw [mul_pow,mul_pow,H.rad_sq h.1,H.rad_sq h.2.1] at hl
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left (by linarith only [hl] :
    2*p*(A.F y*(p-(1-β))^2) ≤ 2*p*((1-β)^2*A.F x)) (by positivity)

end Split

#print axioms Split.Data.growth
#print axioms Split.Update.largePL
end PL01.Family.PG
