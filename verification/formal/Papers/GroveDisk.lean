import Papers.GroveCoefficient
import Papers.GroveProgram
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}

open Filter Metric Complex
open scoped Topology
variable {M : ℂ → ℂ} {u : ℝ → ℝ}
structure Disk (A : Grid) (z : ℂ) (X : Box) (M : ℂ → ℂ) (u : ℝ → ℝ) : Prop where
  room : Room A
  hz : ‖z‖≤1
  analytic : ∀ t,‖t‖≤1 → DifferentiableAt ℂ M t
  onReal : ∀ a : ℝ,|a|≤1 → M a=(u a:ℂ)
  fits : ∀ t,‖t‖≤1 → Fits A z t X (M t)

namespace Disk
variable (H : Disk A z X M u)
include H
lemma at_zero : HasDerivAt u (deriv M 0).re 0 := by
  have h := H.analytic (0:ℂ) (by simp)
  have hd : HasDerivAt M (deriv M 0) (↑(0:ℝ):ℂ) := by rw [ofReal_zero];exact h.hasDerivAt
  apply hd.real_of_complex.congr_of_eventuallyEq
  filter_upwards [show {x : ℝ | |x|<1}∈𝓝 0 from isOpen_lt continuous_abs continuous_const
    |>.mem_nhds (by simp)] with t ht
  simp only [H.onReal _ (le_of_lt ht),ofReal_re]
lemma enclose (t : ℂ) (ht : ‖t‖≤1) :
    ‖A.unit*M t-value A (coeffInt X) z t‖≤X.err := by
  obtain ⟨F,hf,he⟩ := H.fits t ht
  have hv : value A (coeffInt X) z t=value A F z t :=
    sum_congr rfl (fun i hi => by rw [show coeffInt X i=F i from hf.get (mem_range.mp hi)])
  rwa [hv]
lemma field : Field A X.word (coeffInt X) := by
  obtain ⟨F,hf,_⟩ := H.fits 0 (by simp)
  have hh : ∀ i< size A,F i=coeffInt X i := fun _ hi => (hf.get hi).symm
  exact ⟨hf.toSigned.congr hh,fun i hi he => (hh i hi).symm.trans (hf.pad _ hi he)⟩
end Disk

def difference (A : Grid) (z : ℂ) (X : Box) (M : ℂ → ℂ) (t : ℂ) :=
  (A.unit:ℂ)*M t-value A (coeffInt X) z t
lemma Disk.delta (H : Disk A z X M u) (t : ℂ) (h : ‖t‖≤1) :
    DifferentiableAt ℂ (difference A z X M) t := by
  have he : DifferentiableAt ℂ (fun v => value A (coeffInt X) z v) t := by
    unfold value power;fun_prop
  exact ((H.analytic _ h).const_mul (A.unit:ℂ)).sub he

lemma value_decomp (S : Room A) (hk : weight2 A< size A) (F : ℕ → ℤ) (z x : ℂ) :
    value A F z x=value A F z 0+x*dropVal A (2*A.d) F z 0+x^2*dropVal A (weight2 A) F z x := by
  unfold weight2 at *
  rw [← drop_0,drop_eq (k:=0) S (by omega) F z x,
    show 0+2*A.d=2*A.d by simp,drop_eq S hk.le F z x,drop_0]
  ring
lemma value_deriv (S : Room A) (hk : weight2 A< size A) (F : ℕ → ℤ) (z : ℂ) :
    HasDerivAt (value A F z) (dropVal A (2*A.d) F z 0) 0 := by
  have he := ((hasDerivAt_id' (0:ℂ)).mul_const (dropVal A (2*A.d) F z 0)).const_add
    (value A F z 0)
  have hg := ((hasDerivAt_id' (0:ℂ)).pow 2).mul (diff_drop A (weight2 A) F z 0).hasDerivAt
  convert he.add hg using 1 <;> try rfl
  · exact funext (value_decomp S hk F z)
  simp

end PL01.Family.TwoQuery.Slate.Plane
