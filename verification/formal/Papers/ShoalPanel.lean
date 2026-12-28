import Papers.ShoalWidth
import Papers.ShoalPair
import Papers.ShoalPositive
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}

abbrev Laboratory (N : ℕ) := ℝ × Panel N
def arrange (x : Laboratory N) : Inp N := ((x.2.1,x.1),x.2.2)
def typical (N k : ℕ) : Panel N := (seed N,origin N k)
def atZero (N k : ℕ) : Laboratory N := (0,typical N k)
abbrev Device (N k : ℕ) := Solver (share N) (free N k) (origin N k)
def height (R : Device N k) (x : Laboratory N) := (R.row (arrange x)).t^2/2
def cap (R : Device N k) (x : Laboratory N) := (R.row (arrange x)).len
def quoteAt (R : Device N k) (x : Laboratory N) : Panel N →L[ℝ] ℝ :=
  linearCash N (quote R (arrange x))
def Clean (k : ℕ) (X : Panel N) := symm X.1 ∧ pin (free N k) X.2=X.2

lemma init_device (hk : k<N) : Nonempty (Device N k) := (proper hk).solver
lemma arrange_cda (x : Laboratory N) : ContDiffAt ℝ ω arrange x := by unfold arrange;fun_prop
lemma cap_strict (hn : 2≤N) (R : Device N k) : Strict (cap R) (atZero N k) :=
  (len_strict R (exists_free hn k)).comp (f:=arrange) (x:=atZero N k)
    (Strict.of_smooth (arrange_cda _))
lemma q_strict (hn : 2≤N) (R : Device N k) : Strict (quoteAt R) (atZero N k) := by
  have a := (quote_strict R (exists_free hn k)).comp (f:=arrange) (x:=atZero N k)
    (Strict.of_smooth (arrange_cda _))
  exact (Strict.of_smooth (f:=linearCash N) (by fun_prop)).comp a
lemma clean_seed (N k : ℕ) : Clean k (typical N k) := ⟨symmetric_seed N,gap_pin _ _ _⟩

lemma Clean.line {X Y : Panel N} (u : Clean k X) (v : Clean k Y) (t : ℝ) :
    Clean k (X+t • (Y-X)) := by
  constructor
  · intro i j
    simp only [Prod.fst_add,Prod.fst_sub,Prod.smul_fst,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      u.1 i j,v.1 i j]
  funext i
  by_cases h : i∈free N k
  · exact ite_eq_left h
  have hx := congrFun u.2 i
  have hy := congrFun v.2 i
  rw [pin,ite_eq_right h] at hx hy
  simp only [pin,ite_eq_right h,Prod.snd_add,Prod.snd_sub,Prod.smul_snd,Pi.add_apply,
    Pi.smul_apply,Pi.sub_apply,←hx,←hy,sub_self,smul_zero,add_zero]

def Usable (R : Device N k) (δ : ℝ) (Y : Panel N) :=
  Priced Y.1 δ Y.2 (R.row (arrange (δ,Y))) ∧ Formed Y.1

lemma small (hn : 2≤N) (R : Device N k) :
    ∀ᶠ x in 𝓝 (atZero N k),0<x.1 → Clean k x.2 → Usable R x.1 x.2 := by
  have h : ContinuousAt arrange (atZero N k) := (arrange_cda _).continuousAt
  have he : ContinuousAt (fun x : Laboratory N => x.2.1) (atZero N k) := by fun_prop
  filter_upwards [h.eventually (R.priced (exists_free hn k)),he.eventually
    (local_dominance (by omega))] with x a b hp hs
  refine ⟨?_,(b.positive hs.1).formed⟩
  have g := a hp hs.1
  change Priced x.2.1 x.1 (pin (free N k) x.2.2) (R.row (arrange x)) at g
  rwa [hs.2] at g

end PL01.Family.Coin.Fixed.Core.Star
