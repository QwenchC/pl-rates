import Papers.MastOptimal
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

abbrev Code (N : ℕ) := Ix N × Ix N

def block (K : Couple N k) (δ : ℝ) : Matrix (Code N) (Code N) ℝ :=
  Matrix.of fun a b =>
    if a.2<a.1 ∧ b.2<b.1 then
      column k δ (K.block δ) (K.row δ) (atom a.1 a.2) b.1 b.2
    else if a=b then 1 else 0
def signal (D : Mat N) (p q : Ix N) : Vec (Code N) :=
  fun b => if b.2<p then
    (if b.1=q then D p b.2 else 0)-(if b.1=p then D p b.2 else 0)
  else 0
def plan (K : Couple N k) (p q : Ix N) (δ : ℝ) : Vec (Code N) :=
  (block K δ).det⁻¹ • (block K δ).cramer (signal (K.scheme δ) p q)
def tweak (K : Couple N k) (p q : Ix N) (δ : ℝ) : Mat N :=
  fun i j => plan K p q δ (i,j)

lemma atom_lower (h : q<p) {i j : Ix N} (he : j< i) :
    atom p q i j=if (p,q)=(i,j) then 1 else 0 := by
  rw [atom,ite_eq_right h.ne',Pi.add_apply,Pi.add_apply,bump,bump]
  simp only [Prod.mk.injEq]
  split_ifs <;> first | norm_num;done | grind

lemma block_zero (K : Couple N k) : block K 0=1 := by
  ext i j
  rw [block,Matrix.of_apply,Matrix.one_apply]
  split
  next h =>
    rw [column,taxD_zero,mul_zero,sub_zero]
    exact atom_lower h.1 h.2
  rfl

lemma block_cont (K : Couple N k) (a b : Code N) :
    ContDiffAt ℝ ω (fun t => block K t a b) 0 := by
  simp only [block,Matrix.of_apply]
  split
  · have h := column_cda K.analytic K.varies contDiffAt_id (contDiffAt_const (c:=atom a.1 a.2))
      K.data.spent k
    exact contDiffAt_pi.mp (contDiffAt_pi.mp h _) _
  exact contDiffAt_const

lemma det_cont (K : Couple N k) : ContDiffAt ℝ ω (fun t => (block K t).det) 0 :=
  det_cda (block_cont K)

lemma nonsingular (K : Couple N k) :
    ∀ᶠ t in 𝓝 (0:ℝ),(block K t).det≠0 :=
  (det_cont K).continuousAt.eventually_ne (by simp [block_zero])

lemma plan_solve (he : (block K δ).det≠0) (p q : Ix N) :
    (block K δ).mulVec (plan K p q δ)=signal (K.scheme δ) p q := by
  rw [plan,Matrix.mulVec_smul,Matrix.mulVec_cramer,inv_smul_smul₀ he]

lemma initial (K : Couple N k) (p q : Ix N) :
    plan K p q 0=signal (base N) p q := by
  simpa only [block_zero,Matrix.one_mulVec,K.table0] using
    plan_solve (nonsingular K).self_of_nhds p q

end PL01.Family.Coin.Fixed.Core.Star.Fair
