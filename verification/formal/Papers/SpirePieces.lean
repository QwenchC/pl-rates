import Papers.SpireZero
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

lemma localNext_cda (hn : 2≤N) (hk : k<N) (w : Word (free N k)) :
    ContDiffAt ℝ ω (localNext k w) (initialPt N k) := by
  have h₀ : 0<N := by omega
  have ha := arc_cda (x₀:=initialPt N k) (X:=fun e => e.1.1) (P:=fun e => e.1.2)
    (Y:=fun e => e.2) k h₀ hk (by fun_prop) rfl (by fun_prop) rfl (by fun_prop) rfl w
  exact update_cda k h₀ (X:=fun e => e.1.1) (P:=fun e => e.1.2) (by fun_prop) (by fun_prop)
    ha (branch_origin hn hk w) rfl

lemma localSys_cda (hn : 2≤N) (hk : k<N) (w : Word (free N k)) :
    ContDiffAt ℝ ω (localSys k w) (initialPt N k) := by
  have h₀ : 0<N := by omega
  have hb := localNext_cda hn hk w
  have he := local_start hn hk w
  have ha := arc_cda (x₀:=initialPt N k) (X:=fun e => e.1.1) (P:=localNext k w)
    (Y:=fun e => e.2) k h₀ hk (by fun_prop) rfl hb he (by fun_prop) rfl w
  have h₁ : ContDiffAt ℝ ω (fun e => Saddle.bind (free N k)
      (pieceArc k w e (localNext k w e)).gap e.2) (initialPt N k) := by
    apply contDiffAt_pi.mpr
    intro i
    by_cases hi : i∈free N k
    · simp only [Saddle.bind,ite_eq_left hi]
      exact ha.gap i
    simp only [Saddle.bind,ite_eq_right hi]
    fun_prop
  have h₂ : Local (localNext k w (initialPt N k)) := by rw [he];exact init_local h₀
  have hg := gap_cda (table_cda hb) (matrix_cda hb h₂.pos) k
  unfold localSys
  dsimp only
  exact ContDiffAt.prodMk (by fun_prop) ((h₁.sub hg).add contDiffAt_const)

lemma sys_start {B : Slot N} (h : 0<N) (he : B=initial N) :
    ∀ᶠ D in 𝓝 B, Local D := by
  subst B
  exact local_near (P:=id) (by fun_prop) (init_local h)

end PL01.Family.Coin.Fixed.Core.Star
