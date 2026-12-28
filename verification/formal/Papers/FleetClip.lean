import Papers.FleetSmall
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {K : Couple N (N/2)}

def allowed (p : Ix N) (U : Row N) := ∀ j, ¬ j<p → U j=0
def face (p : Ix N) (r : ℝ) : Set (Row N) := sphere (0:Row N) r ∩ {U | allowed p U}
def resist (B : Slot N) (η : ℝ) (p : Ix N) (U : Row N) :=
  firstSum p (fun j => (U j/axisWt η p)*(matrix B p j-forceWt η p*U j/coeff N j))
def silent (B : Slot N) (η : ℝ) (p : Ix N) : Row N :=
  fun j => if j<p then matrix B p j*coeff N j/forceWt η p else 0

lemma face_compact (p : Ix N) (r : ℝ) : IsCompact (face p r) := by
  apply (isCompact_sphere _ _).inter_right
  have h : {U | allowed p U}=⋂ j : Ix N, {U : Row N | ¬j<p → U j=0} := by
    ext v
    simp [allowed]
  rw [h]
  refine isClosed_iInter fun i => ?_
  by_cases e : i<p
  · simp [e]
  simp only [e,not_false_eq_true,true_implies]
  exact isClosed_eq (continuous_apply i) continuous_const

lemma resist_zero (hn : 0<N) (hη : 0<η) (p : Ix N) (hr : 0<r) {U : Row N}
    (hu : U∈face p r) :
    resist (initial N) η p U<0 := by
  have h₁ (j : Ix N) (hj : j<p) :
      U j/axisWt η p*(matrix (initial N) p j-forceWt η p*U j/coeff N j)=
      -forceWt η p*U j^2/(axisWt η p*coeff N j) := by
    rw [matrix_initial,seed,Saddle.diag,ite_eq_right hj.ne']
    ring
  have he : U≠0 := by
    have h := hu.1
    rw [Metric.mem_sphere,dist_zero_right] at h
    exact norm_pos_iff.mp (h.symm ▸ hr)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  have h₂ : j<p := Classical.byContradiction fun h => hj (hu.2 _ h)
  have hp := forceWt_pos hn hη p
  have ha := axisWt_pos hη p
  unfold resist firstSum
  dsimp only
  apply sum_neg'
  · intro i _
    split
    next hi =>
      rw [h₁ i hi]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hp.le) (sq_nonneg _)) (mul_pos ha (coeff_pos _)).le
    exact le_rfl
  refine ⟨j,mem_univ j,?_⟩
  rw [ite_eq_left h₂,h₁ j h₂]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (sq_pos_of_ne_zero hj)) (mul_pos ha (coeff_pos _))

lemma clip_event (K : Couple N (N/2)) (hη : 0<η) (hr : 0<r) :
    ∀ᶠ δ in 𝓝 (0:ℝ),∀ p : Ix N, ∀ U∈face p r,resist (K.block δ) η p U≤0 := by
  rw [eventually_all]
  intro p
  apply uniform (face_compact p r)
  intro U hu
  have h : ContDiffAt ℝ ω (fun x : ℝ × Row N => resist (K.block x.1) η p x.2) (0,U) := by
    have hm : ContDiffAt ℝ ω (fun x : ℝ × Row N => matrix (K.block x.1)) (0,U) :=
      K.mat_cda.comp (0,U) contDiffAt_fst
    unfold resist firstSum
    fun_prop
  have he := resist_zero K.npos hη p hr hu
  rw [←K.initial_eq] at he
  exact (h.continuousAt.eventually (gt_mem_nhds he)).mono fun _ g => g.le

end PL01.Family.Coin.Fixed.Core.Star
