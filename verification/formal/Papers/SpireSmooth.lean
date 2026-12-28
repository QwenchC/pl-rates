import Papers.SpireRegular
import Papers.SpireAnchor
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {P : E → Slot N} {R : E → Row N} {O M D : E → Mat N}
  {A : E → Jet (Ix N)} {X Y : E → ℝ} {p q : Ix N}

lemma Stage.spent {B : Slot N} {A : Jet (Ix N)} (h : Stage B A) :
    0<Saddle.total A.first := by
  rw [h.flat.sum]
  exact mul_pos h.len h.near.mp

lemma bound_cda (h : Varies A x₀) (g : ContDiffAt ℝ ω M x₀) (hp : ContDiffAt ℝ ω R x₀)
    (hd : ContDiffAt ℝ ω X x₀) (he : 0<Saddle.total (A x₀).first) :
    ContDiffAt ℝ ω (fun e => Saddle.bound (X e) (A e) (M e) (R e)) x₀ :=
  (h.t.div (first_cda h) he.ne').mul
    ((hd.mul (dot_cda h hp)).add ((charge_cda h g).div_const 2))

lemma tariff_cda (h : Varies A x₀) (g : ContDiffAt ℝ ω M x₀) (hp : ContDiffAt ℝ ω D x₀)
    (hd : ContDiffAt ℝ ω X x₀) (hm : ContDiffAt ℝ ω Y x₀)
    (he : 0<Saddle.total (A x₀).first) (k : ℕ) :
    ContDiffAt ℝ ω (fun e => tariff k (X e) (Y e) (A e) (D e) (M e)) x₀ :=
  (contDiffAt_const.mul (hm.pow 2)).mul
    (((hd.pow 2).mul (debit_cda hp g k)).add (bound_cda h g (gap_cda hp g k) hd he))

variable (k : ℕ) (hd : ContDiffAt ℝ ω X x₀) (hp : ContDiffAt ℝ ω P x₀)
  (ha : Varies A x₀) (H : Stage (P x₀) (A x₀))
include hd hp ha H

lemma gain_cda (p q : Ix N) :
    ContDiffAt ℝ ω (fun e => gain k (X e) (P e) (A e) p q) x₀ := by
  have h := tariff_cda ha (contDiffAt_const (c:=atom p q)) (table_cda hp)
    hd (total_cda hp.fst) H.spent k
  have i := contDiffAt_pi.mp hp.fst p
  have j := contDiffAt_pi.mp hp.fst q
  unfold gain cost pair
  exact (mult_cda hp).mul (h.sub (by split <;> fun_prop))

lemma taxD_cda (p q : Ix N) :
    ContDiffAt ℝ ω (fun e => taxD k (X e) (Saddle.total (P e).1) (A e)
      (table (P e)) (matrix (P e)) p q) x₀ := by
  have ht := table_cda hp
  have hm := matrix_cda hp H.near.pos
  exact (tariff_cda ha hm (ht.add (contDiffAt_const (c:=bump p q))) hd
    (total_cda hp.fst) H.spent k).sub
      (tariff_cda ha hm ht hd (total_cda hp.fst) H.spent k)

variable (hz : X x₀=0)
include hz
lemma load_cda (p : Ix N) : ContDiffAt ℝ ω (fun e => load k (X e) (P e) (A e) p) x₀ :=
  (contDiffAt_const.sub (gain_cda k hd hp ha H p p)).sqrt (by
    rw [hz,H.gain0,sub_zero]
    exact (sq_pos_of_pos (coeff_pos p)).ne')

lemma startT_cda :
    ContDiffAt ℝ ω (fun e => startT k (X e) (P e) (A e)) x₀ := by
  have hm := matrix_cda hp H.near.pos
  have ht := debit_cda (table_cda hp) hm k
  unfold startT
  refine ContDiffAt.sub (ContDiffAt.sqrt ?_ ?_) (hd.mul ha.len)
  · fun_prop
  norm_num [hz]

end PL01.Family.Coin.Fixed.Core.Star
