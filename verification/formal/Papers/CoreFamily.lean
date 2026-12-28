import Papers.CoreRegular
import Papers.CorePerturb
import Papers.CoreAlign
import Papers.CoreTerms
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

namespace Core
open Finset
variable {N m : ℕ} {G H T : ℕ → E} {M D' : Table} {w h : ℕ → ℝ} {σ s v : ℝ}

structure Path (N k : ℕ) (b : ℝ) (y : ℝ → Shape N) : Prop where
  zero : y 0=0
  smooth : DifferentiableAt ℝ y 0
  solve : ∀ᶠ δ in 𝓝 (0:ℝ), Match N k b δ (y δ)

lemma path (N k : ℕ) (b : ℝ) : ∃ y, Path N k b y := by
  obtain ⟨y,h0,h1,h2⟩ := perturb (regular N k b)
  exact ⟨y,h0,h1,h2⟩

variable {y : ℝ → Shape N}
namespace Path
variable (Pth : Path N k b y)
include Pth

lemma damp_diff (i : ℕ) : DifferentiableAt ℝ (fun t => damp (y t) i) 0 :=
  (show DifferentiableAt ℝ (fun x : Shape N => damp x i) (y 0) by
    rw [Pth.zero]; exact (damp_cont _ _).differentiableAt (by norm_num)).comp _ Pth.smooth

lemma sum_diff : DifferentiableAt ℝ (fun t => sumW N (damp (y t))) 0 :=
  (show DifferentiableAt ℝ (fun x : Shape N => sumW N (damp x)) (y 0) by
    rw [Pth.zero]; exact (reg_sum _).differentiableAt (by norm_num)).comp _ Pth.smooth

lemma fits : ∀ᶠ t in 𝓝 (0:ℝ), Fits (y t) := by
  change ∀ᶠ t in 𝓝 (0:ℝ), ∀ i≤N, 0<wt N i^2-lift (y t) i i
  apply (eventually_all_finite (finite_Iic N)).mpr
  intro i _
  have hh : ContinuousAt (fun t => wt N i^2-lift (y t) i i) 0 := by
    exact continuousAt_const.sub ((show Continuous (fun x : Shape N => lift x i i) by
      unfold lift;fun_prop).continuousAt.comp Pth.smooth.continuousAt)
  exact hh.eventually (lt_mem_nhds (by simpa [Pth.zero] using sq_pos_of_pos (weight_pos N i)))

lemma room : ∀ᶠ t in 𝓝 (0:ℝ), taxes N b t (damp (y t)) ≤ 1 := by
  have hs := Pth.sum_diff.continuousAt
  have ht : ContinuousAt (fun t => taxes N b t (damp (y t))) 0 := by unfold taxes;fun_prop
  exact (ht.eventually (gt_mem_nhds (by simp [taxes]))).mono fun _ h => h.le
end Path

end Core

end Coin.Fixed
end PL01.Family
