import Papers.FlintResolve
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

lemma off_sum (hp : p<q) (D M : Mat N) :
    lowerProd (fun i j => signal D p q (i,j)) M= -crossing D p q M := by
  rw [lowerProd,sum_comm,crossing,firstSum,←sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j<p
  · have he (i : Ix N) : (if j< i then signal D p q (i,j)*M i j else 0)=
        (if i=q then D p j*M q j else 0)-(if i=p then D p j*M p j else 0) := by
      by_cases hq : i=q
      · subst i;simp [hj,hj.trans hp,hp.ne',signal]
      by_cases hx : i=p
      · subst i;simp [hj,hp.ne,signal]
      simp [signal,hq,hx]
    simp only [he,sum_sub_distrib,sum_ite_eq',Finset.mem_univ,ite_true,ite_eq_left hj]
    ring
  simp [signal,hj]

lemma gain (K : Couple N p.val) (h : Point p.val δ (K.block δ) (K.row δ))
    (he : (block K δ).det≠0) (hp : p<q) (hs : symm M) :
    lowerProd (tweak K p q δ) (column p.val δ (K.block δ) (K.row δ) M)=
      δ*favor K p q δ M-crossing (K.scheme δ) p q M := by
  rw [resolve h K.hk _ hs,sub_eq_add_neg,←off_sum hp]
  congr 1
  · rw [favor,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [tilt_value]
    split <;> ring
  rw [lowerProd,lowerProd]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  next hj => rw [transform he p q hj]
  rfl

lemma tilt_cont (K : Couple N k) (p q j : Ix N) :
    ContinuousAt (fun t => tilt K p q t j) 0 := by
  have hc : ContDiffAt ℝ ω (fun t => ∑ i : Ix N,
      if j< i ∧ i.val≤k then tweak K p q t i j else 0) 0 := by
    have h := tweak_cda K p q
    fun_prop
  exact (K.factor_cont.neg.mul (contDiffAt_pi.mp (theta_cda K.varies) j).continuousAt).mul
    hc.continuousAt

lemma uniform_tilt (K : Couple N p.val) (hp : p<q) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ δ in 𝓝 (0:ℝ),∀ j<p,c≤ tilt K p q δ j := by
  let F := fun j : Ix N => if j<p then tilt K p q 0 j/2 else 1
  obtain ⟨i,_,hi⟩ := exists_min_image Finset.univ F univ_nonempty
  refine ⟨F i,?_,?_⟩
  · unfold F;split
    next h => exact half_pos (tilt_pos K hp h)
    exact one_pos
  simp only [eventually_all]
  intro j hj
  have h : F i≤ tilt K p q 0 j/2 := by simpa only [F,ite_eq_left hj] using hi j (mem_univ j)
  have ht := tilt_pos K hp hj
  exact ((tilt_cont K p q j).eventually (lt_mem_nhds (by linarith : F i< tilt K p q 0 j))).mono
    fun _ e => e.le

end PL01.Family.Coin.Fixed.Core.Star.Fair
