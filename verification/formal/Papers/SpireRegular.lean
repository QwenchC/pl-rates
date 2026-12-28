import Papers.SpireUpdate
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {P : E → Slot N} {R : E → Row N} {O M D : E → Mat N}
  {A : E → Jet (Ix N)} {X Y : E → ℝ} {p q : Ix N}

@[fun_prop] lemma off_cda (h : ContDiffAt ℝ ω O x₀) :
    ContDiffAt ℝ ω (fun x => offMat (O x)) x₀ := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  unfold offMat
  split_ifs <;> fun_prop

@[fun_prop] lemma rebuild_cda (hr : ContDiffAt ℝ ω R x₀) (ho : ContDiffAt ℝ ω O x₀)
    (hp : ∀ i,0<R x₀ i) : ContDiffAt ℝ ω (fun x => rebuild (R x) (O x)) x₀ := by
  have ht := off_cda ho
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  unfold rebuild
  split
  · exact (contDiffAt_const.sub (act_cda ht (contDiffAt_pi.mp hr) i)).div
      (contDiffAt_pi.mp hr i) (hp i).ne'
  exact contDiffAt_pi.mp (contDiffAt_pi.mp ht i) j

@[fun_prop] lemma matrix_cda (h : ContDiffAt ℝ ω P x₀) (hp : ∀ i,0<(P x₀).1 i) :
    ContDiffAt ℝ ω (fun x => matrix (P x)) x₀ :=
  rebuild_cda h.fst h.snd.fst hp

@[fun_prop] lemma table_cda (h : ContDiffAt ℝ ω P x₀) :
    ContDiffAt ℝ ω (fun x => table (P x)) x₀ := h.snd.snd.fst

@[fun_prop] lemma mult_cda (h : ContDiffAt ℝ ω P x₀) :
    ContDiffAt ℝ ω (fun x => mult (P x)) x₀ := h.snd.snd.snd

@[fun_prop] lemma debit_cda (h : ContDiffAt ℝ ω D x₀) (g : ContDiffAt ℝ ω M x₀) (k : ℕ) :
    ContDiffAt ℝ ω (fun x => debitAt k (D x) (M x)) x₀ := by
  unfold debitAt debit dot lift
  fun_prop

set_option maxHeartbeats 1200000

@[fun_prop] lemma gap_cda (h : ContDiffAt ℝ ω D x₀) (g : ContDiffAt ℝ ω M x₀) (k : ℕ) :
    ContDiffAt ℝ ω (fun x => gap k (D x) (M x)) x₀ := by
  apply contDiffAt_pi.mpr
  intro i
  unfold gap residual debit mark dot lift
  fun_prop

lemma first_cda (h : Varies A x₀) :
    ContDiffAt ℝ ω (fun e => Saddle.total (A e).first) x₀ := total_cda
      (P:=fun e => (A e).first) (contDiffAt_pi.mpr h.first)

lemma theta_cda (h : Varies A x₀) :
    ContDiffAt ℝ ω (fun e => theta (A e)) x₀ := contDiffAt_pi.mpr fun i => h.L.mul (h.v i)

lemma charge_cda (h : Varies A x₀) (g : ContDiffAt ℝ ω M x₀) :
    ContDiffAt ℝ ω (fun e => Saddle.charge (M e) (A e)) x₀ := by
  unfold Saddle.charge
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (h.second i j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp g i) j)

lemma dot_cda (h : Varies A x₀) (g : ContDiffAt ℝ ω R x₀) :
    ContDiffAt ℝ ω (fun e => dotV (theta (A e)) (R e)) x₀ :=
  ContDiffAt.sum fun i _ => (contDiffAt_pi.mp (theta_cda h) i).mul (contDiffAt_pi.mp g i)

end PL01.Family.Coin.Fixed.Core.Star
