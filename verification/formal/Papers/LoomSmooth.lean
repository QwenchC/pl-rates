import Papers.LoomWeight
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {M D V O Z : E → Mat N} {P : E → Slot N} {X Y : E → ℝ} {A : E → Jet (Ix N)}

set_option maxHeartbeats 1400000

@[fun_prop] lemma adjust_cda (p : Ix N) (η : ℝ) (h : ContDiffAt ℝ ω Z x₀) :
    ContDiffAt ℝ ω (fun x => adjust p η (Z x)) x₀ := by
  unfold adjust
  fun_prop

@[fun_prop] lemma wind_cda (p : Ix N) (η : ℝ) (h : ContDiffAt ℝ ω Z x₀) :
    ContDiffAt ℝ ω (fun x => wind p η (Z x)) x₀ := by
  unfold wind
  fun_prop

@[fun_prop] lemma perturb_cda (hp : ContDiffAt ℝ ω P x₀) (hv : ContDiffAt ℝ ω V x₀)
    (ht : ContDiffAt ℝ ω X x₀) :
    ContDiffAt ℝ ω (fun x => perturb (P x) (V x) (X x)) x₀ :=
  (table_cda hp).add (ht.smul hv)

@[fun_prop] lemma strain_cda (hp : ContDiffAt ℝ ω P x₀) (hv : ContDiffAt ℝ ω V x₀)
    (ho : ContDiffAt ℝ ω O x₀) (ht : ContDiffAt ℝ ω X x₀) (hl : Local (P x₀)) :
    ContDiffAt ℝ ω (fun x => strain (P x) (V x) (O x) (X x)) x₀ := by
  have hm := matrix_cda hp hl.pos
  unfold strain firstSum
  fun_prop

@[fun_prop] lemma answer_cda (hp : ContDiffAt ℝ ω P x₀) (hv : ContDiffAt ℝ ω V x₀)
    (ho : ContDiffAt ℝ ω O x₀) (ht : ContDiffAt ℝ ω X x₀) (hl : Local (P x₀)) :
    ContDiffAt ℝ ω (fun x => answer (P x) (V x) (O x) (X x)) x₀ :=
  (matrix_cda hp hl.pos).add (ht.smul (strain_cda hp hv ho ht hl))

lemma mark_cda (hd : ContDiffAt ℝ ω D x₀) (hm : ContDiffAt ℝ ω M x₀)
    (i j : ℕ) :
    ContDiffAt ℝ ω (fun x => mark (lift (D x)) (lift (M x)) i j) x₀ := by
  unfold mark dot lift
  fun_prop

lemma change_cda (hp : ContDiffAt ℝ ω P x₀) (hv : ContDiffAt ℝ ω V x₀)
    (ho : ContDiffAt ℝ ω O x₀) (ht : ContDiffAt ℝ ω X x₀) (hl : Local (P x₀)) (k : ℕ) :
    ContDiffAt ℝ ω (fun x => changeGap k (P x) (V x) (O x) (X x)) x₀ := by
  have hm := matrix_cda hp hl.pos
  have hs := strain_cda hp hv ho ht hl
  have h (i j : ℕ) := ((mark_cda (perturb_cda hp hv ht) hs i j).add
    (mark_cda hv hm i j)).sub (mark_cda (contDiffAt_const (c:=(0:Mat N))) hm i j)
  exact contDiffAt_pi.mpr fun j => (h k j.val).sub (h j.val j.val)

lemma reply_cda (hp : ContDiffAt ℝ ω P x₀) (hv : ContDiffAt ℝ ω V x₀)
    (ho : ContDiffAt ℝ ω O x₀) (ht : ContDiffAt ℝ ω X x₀) (hl : Local (P x₀)) (k : ℕ) :
    ContDiffAt ℝ ω (fun x => reply k (P x) (V x) (O x) (X x)) x₀ :=
  (answer_cda hp hv ho ht hl).prodMk (gap_cda (perturb_cda hp hv ht)
    (answer_cda hp hv ho ht hl) k)

end PL01.Family.Coin.Fixed.Core.Star
