import Family.Composite
/-! Proximal minimizers in Hilbert space, allowing an extended-valued regularizer. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Split
variable {A : Split E} {p ℓ β r : ℝ} {x y z : E}

def sqdist (x z : E) : ℝ := ‖z-x‖^2/2
def aux (A : Split E) (x : E) (r : ℝ) (z : E) := A.F z + r*sqdist x z
def env (A : Split E) (x : E) (r : ℝ) := sInf (aux A x r '' A.D)

lemma Data.bottom (H : A.Data p ℓ) (hr : 0 ≤ r) (x : E) :
    0 ∈ lowerBounds (aux A x r '' A.D) := by
  rintro _ ⟨v,hv,rfl⟩
  exact add_nonneg (H.nn v hv) (mul_nonneg hr (div_nonneg (sq_nonneg _) zero_le_two))

lemma Data.env_le (H : A.Data p ℓ) (hr : 0 ≤ r) (x : E) (hy : y ∈ A.D) :
    A.env x r ≤ A.aux x r y :=
  csInf_le ⟨0,H.bottom hr x⟩ (mem_image_of_mem _ hy)

lemma Data.mid (H : A.Data p ℓ) (hr : 0 ≤ r) (x : E) (hy : y ∈ A.D) (hz : z ∈ A.D) :
    2*A.env x r+(ℓ+r)/4*‖z-y‖^2 ≤ A.aux x r y + A.aux x r z := by
  let c := (1/2:ℝ)
  have h0 : 0 ≤ c := by norm_num [c]
  have h1 : c+c=1 := by norm_num [c]
  let u := c • y + c • z
  have h := H.env_le hr x (H.cvx.1 hy hz h0 h0 h1)
  have hh := H.cvx.2 hy hz h0 h0 h1
  have f := H.low u y
  have g := H.low u z
  rw [show y-u = -(c • (z-y)) by unfold u c;module,inner_neg_right,norm_neg,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg h0] at f
  rw [show z-u = c • (z-y) by unfold u c;module,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg h0] at g
  have e : 2*‖u-x‖^2+‖z-y‖^2/2 = ‖y-x‖^2+‖z-x‖^2 := by
    rw [show u-x = c • ((y-x)+(z-x)) by unfold u c;module,
      show z-y=z-x-(y-x) by abel,norm_smul,Real.norm_eq_abs,abs_of_nonneg h0,
      mul_pow,norm_add_sq_real,norm_sub_sq_real (z-x) (y-x),real_inner_comm (z-x) (y-x)]
    unfold c
    ring
  change A.env x r ≤ A.aux x r u at h
  change A.r u ≤ c*A.r y + c*A.r z at hh
  unfold aux F sqdist at h ⊢
  dsimp [u,c] at *
  linarith only [h,hh,f,g,congrArg (fun t : ℝ => r*t) e]

lemma Data.minimizer (H : A.Data p ℓ) (hr : 0 ≤ r) (h : 0 < ℓ+r) (hx : x ∈ A.D) :
    ∃ z ∈ A.D, A.aux x r z = A.env x r := by
  obtain ⟨a,_,ha,he⟩ := exists_seq_tendsto_sInf
    (Set.Nonempty.image (A.aux x r) (show A.D.Nonempty from ⟨x,hx⟩)) ⟨0,H.bottom hr x⟩
  choose u hu heq using he
  change Tendsto a atTop (𝓝 (A.env x r)) at ha
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (ha.eventually (gt_mem_nhds (show A.env x r < A.env x r+(ℓ+r)/8*ε^2 by
        exact lt_add_of_pos_right _ (by positivity))))
    refine ⟨N,?_⟩
    intro i hi j hj
    rw [dist_eq_norm]
    by_contra! hle
    have hm := H.mid hr x (hu j) (hu i)
    rw [heq,heq] at hm
    linarith only [hm,hN i hi,hN j hj,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hε.le hle 2) h.le]
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  let f (u : E) := A.f.f u+r*sqdist x u
  have hf : Continuous f := by
    have hv : Continuous A.f.f := continuous_iff_continuousAt.2
      (fun y => (A.f.grad y).continuousAt)
    unfold f sqdist
    fun_prop
  have ht := H.closed.mem_of_tendsto (hz.prodMk_nhds
    (ha.sub ((hf.tendsto _).comp hz))) (Eventually.of_forall (fun n => by
      change u n ∈ A.D ∧ A.r (u n) ≤ a n-f (u n)
      refine ⟨hu n,?_⟩
      rw [← heq]
      unfold aux F f
      linarith))
  refine ⟨z,ht.1,le_antisymm ?_ (H.env_le hr x ht.1)⟩
  have hh : A.r z ≤ A.env x r - f z := ht.2
  unfold aux F
  unfold f at hh
  linarith only [hh]

lemma Data.sub_min (H : A.Data p ℓ) (hz : z ∈ A.D) (hr : 0 ≤ r)
    (he : A.aux x r z = A.env x r) :
    A.Sub z (r • (x-z)-A.f.g z) := by
  intro y hy
  rw [← sub_nonneg]
  apply along_line (C := (1+r)/2*‖y-z‖^2)
  intro t ht ht'
  have hv := he.le.trans (H.env_le hr x (H.cvx.1 hz hy
    (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t)))
  have hc := H.cvx.2 hz hy (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t)
  have hf := (le_abs_self _).trans (A.f.quadratic z (t • (y-z)))
  simp only [aux,F,sqdist,smul_eq_mul,show (1-t) • z + t • y=z+t • (y-z) by module,
    show z+t • (y-z)-x = -(x-z)+t • (y-z) by abel,
    norm_add_sq_real,norm_neg,inner_neg_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht] at hv hc hf
  rw [inner_sub_left,real_inner_smul_left]
  rw [norm_sub_rev z x] at hv
  linarith only [hv,hc,hf]

end Split
end PL01.Family.PG
