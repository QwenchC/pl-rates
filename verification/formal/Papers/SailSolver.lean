import Papers.SailLengths
import Papers.SailLimit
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

structure Solver (U : Vec ι) (F : Finset ι) (H : Vec ι) where
  center : Center U F H
  ask : Input ι → Input ι
  replies : Word F → Input ι → Input ι
  proof : Solved sector (supply U F) (lane U) (refPt U H) ask replies

theorem Center.solver [Nonempty ι] (R : Center U F H) : Nonempty (Solver U F H) := by
  obtain ⟨G,B,K⟩ := R.inverse
  exact ⟨⟨R,G,B,K⟩⟩

namespace Solver
variable (R : Solver U F H)

def row (x : Input ι) := matched U F (R.ask x)
def pieceRow (w : Word F) (x : Input ι) := patch U w (R.replies w x)

variable [Nonempty ι]
lemma start : R.ask (refPt U H)=refPt U H := (R.center.germ R.proof).1
lemma tends : Tendsto R.ask (𝓝 (refPt U H)) (𝓝 (refPt U H)) := (R.center.germ R.proof).2.1

lemma path :
    ∀ᶠ x in 𝓝 (refPt U H),Route x.1.1 x.1.2 (Finset.univ \ F) (R.row x) ∧
      (symm x.1.1 → (R.row x).gap=pin F x.2) := by
  filter_upwards [(R.center.germ R.proof).2.2] with x hx
  refine ⟨hx.2.1,fun hs => ?_⟩
  funext i
  by_cases hi : i∈F
  · rw [pin,ite_eq_left hi]
    exact hx.2.2 _ hi
  rw [pin,ite_eq_right hi]
  exact hx.2.1.keep hs (Finset.mem_sdiff.mpr ⟨mem_univ _,hi⟩)

omit [Nonempty ι] in
lemma patch_all (w : Word F) (d : Decr H w.val) :
    R.replies w (refPt U H)=refPt U H ∧ ContDiffAt ℝ ω (R.replies w) (refPt U H) ∧
      ∀ᶠ y in 𝓝 (refPt U H),lane U w (R.replies w y)=y := by
  have h := R.proof.extension w d
  rwa [R.center.fixed _ R.center.bright] at h

lemma global :
    ∀ᶠ x in 𝓝 (refPt U H),∀ w : Word F,Decr (R.ask x).2 w.val →
      Decr H w.val ∧ R.ask x=R.replies w x ∧ R.row x=R.pieceRow w x := by
  have h := R.proof.agree
  rw [R.center.fixed _ R.center.bright] at h
  have hb := R.tends.eventually (continuousAt_snd.eventually (bright_near R.center.bright))
  filter_upwards [h,hb] with x hx hy w hw
  obtain ⟨h₁,h₂⟩ := hx w hw
  refine ⟨h₁,h₂,?_⟩
  rw [row,pieceRow,matched,patch,←h₂,branch_eq R.center.wt hw hy]
end Solver

end PL01.Family.Coin.Fixed.Core.Saddle
