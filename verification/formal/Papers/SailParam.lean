import Papers.SailReversion
import Papers.SailBranches
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}
variable {xs ys : List ι} {H : Vec ι}
variable {F : Finset ι}

abbrev Input (ι : Type*) := (Grid ι × ℝ) × Vec ι
def refPt (U H : Vec ι) : Input ι := ((diag U,0),H)

def bind (F : Finset ι) (V H : Vec ι) : Vec ι := fun i => if i∈F then V i else H i
def matched (U : Vec ι) (F : Finset ι) (x : Input ι) := finish U F x.1.1 x.1.2 x.2
def patch (U : Vec ι) (w : Word F) (x : Input ι) := branch U w x.1.1 x.1.2 x.2
def supply (U : Vec ι) (F : Finset ι) (x : Input ι) : Input ι :=
  (x.1,bind F (matched U F x).gap x.2)
def lane (U : Vec ι) (w : Word F) (x : Input ι) : Input ι :=
  (x.1,bind F (patch U w x).gap x.2)

structure Center (U : Vec ι) (F : Finset ι) (H : Vec ι) : Prop where
  wt : ∀ i,0<U i
  proper : F≠Finset.univ
  bright : ∀ i∈F,0<H i

omit [DecidableEq ι] in
lemma bright_near (h : ∀ i∈F,0<H i) : ∀ᶠ Y : Vec ι in 𝓝 H,∀ i∈F,0<Y i := by
  rw [eventually_all]
  intro i
  by_cases hi : i∈F
  · exact ((continuous_apply i).continuousAt.eventually (lt_mem_nhds (h i hi))).mono
      fun _ ht _ => ht
  exact Eventually.of_forall fun _ a => (hi a).elim

namespace Center
variable (R : Center U F H)
include R

lemma fixed (V : Vec ι) (hp : ∀ i∈F,0<V i) :
    supply U F (refPt U V)=refPt U V := by
  change ((diag U,0),bind F (finish U F (diag U) 0 V).gap V)=_
  rw [reference R.wt R.proper hp]
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  by_cases hi : i∈F <;> simp [bind,pin,refPt,hi]

lemma selected : Selection sector (supply U F) (lane (F:=F) U) (refPt U H) := by
  unfold refPt
  apply sectors
  have h : ContinuousAt (fun p : Input ι => p.2) (refPt U H) := continuousAt_snd
  filter_upwards [h.eventually (bright_near R.bright)] with x hx j d
  rw [supply,lane,matched,patch,branch_eq R.wt (show Decr x.2 j.val from d) hx]

variable [Nonempty ι]
lemma patch_cda (w : Word F) : Varies (patch U w) (refPt U H) :=
  (branch_local (x₀:=refPt U H) (Q:=fun p => p.1.1) (D:=fun p => p.1.2) (H:=fun p => p.2)
    (by fun_prop) (by fun_prop) rfl R.wt rfl R.proper (by fun_prop) R.bright w).1

lemma lane_cda (w : Word F) : ContDiffAt ℝ ω (lane U w) (refPt U H) := by
  apply ContDiffAt.prodMk
  · fun_prop
  apply contDiffAt_pi.mpr
  intro i
  by_cases hi : i∈F
  · simp only [bind,ite_eq_left hi]
    exact (R.patch_cda w).gap i
  simp only [bind,ite_eq_right hi]
  fun_prop
end Center

end PL01.Family.Coin.Fixed.Core.Saddle
