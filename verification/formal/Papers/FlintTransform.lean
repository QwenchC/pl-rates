import Papers.FlintBase
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

lemma plan_cda (K : Couple N k) (p q : Ix N) :
    ContDiffAt ℝ ω (plan K p q) 0 := by
  apply contDiffAt_pi.mpr
  intro a
  simp only [plan,Pi.smul_apply,smul_eq_mul,Matrix.cramer_apply]
  refine ((det_cont K).inv (nonsingular K).self_of_nhds).mul ?_
  apply det_cda
  intro i j
  simp only [Matrix.updateCol_apply]
  split
  · have h := K.d_cda
    unfold signal
    fun_prop
  exact block_cont K _ _

lemma tweak_cda (K : Couple N k) (p q : Ix N) :
    ContDiffAt ℝ ω (tweak K p q) 0 :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_pi.mp (plan_cda K p q) (i,j)

lemma transform (he : (block K δ).det≠0) (p q : Ix N) {i j : Ix N} (h : j< i) :
    lowerProd (tweak K p q δ) (column k δ (K.block δ) (K.row δ) (atom i j))=
      signal (K.scheme δ) p q (i,j) := by
  have t := congrFun (plan_solve he p q) (i,j)
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type] at t
  rw [←t,lowerProd]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [block,Matrix.of_apply,h,true_and,tweak]
  by_cases e : b<a
  · simp only [ite_eq_left e]
    ring
  have hn : (i,j)≠(a,b) := by
    rintro r
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
    contradiction
  simp only [ite_eq_right e,ite_eq_right hn,zero_mul]

def tilt (K : Couple N k) (p q : Ix N) (δ : ℝ) (j : Ix N) :=
  -K.factorD δ*theta (K.row δ) j*
    (∑ i : Ix N,if j< i ∧ i.val≤k then tweak K p q δ i j else 0)
def favor (K : Couple N k) (p q : Ix N) (δ : ℝ) (M : Mat N) :=
  ∑ j : Ix N, if j<p then tilt K p q δ j*M j j else 0
def crossing (D : Mat N) (p q : Ix N) (M : Mat N) :=
  firstSum p (fun j => D p j*(M p j-M q j))

lemma tilt_origin (K : Couple N p.val) (hq : p<q) {j : Ix N} (hj : j<p) :
    tilt K p q 0 j=K.factorD 0*share N j*base N p j := by
  rw [tilt,K.theta0,sum_eq_single_of_mem p (mem_univ _)]
  · simp [hj,tweak,initial,signal,hq.ne]
  intro i _ hi
  by_cases h : j< i ∧ i.val≤p.val
  · have he : i≠q := ne_of_lt (lt_of_le_of_lt (show i≤p from h.2) hq)
    simp [tweak,initial,signal,he,hi,hj]
  exact ite_eq_right h

lemma tilt_pos (K : Couple N p.val) (hq : p<q) {j : Ix N} (hj : j<p) :
    0< tilt K p q 0 j := by
  rw [tilt_origin K hq hj,K.factor0,base]
  have h := K.hw
  have hp := share_pos K.npos j
  have ht := bpos K.hn p.val
  have hi := coeff_pos p
  have h' := coeff_pos j
  positivity

end PL01.Family.Coin.Fixed.Core.Star.Fair
