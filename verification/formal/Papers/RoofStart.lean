import Papers.RoofBatch
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
open MeasureTheory
open scoped ENNReal
variable {T : Rot E} {G F : Smooth E} {A₀ : Alg E} {N : ℕ}

variable {C : Chamber E ξ R} {D : Chamber E c R}

lemma Chamber.origin_zero (C : Chamber E ξ R) :
    C.Pᗮ.starProjection (C.opt 0).1=0 := by
  let u := C.opt 0
  let z := C.P.starProjection u.1
  let w := C.Pᗮ.starProjection u.1
  have hu : u ∈ C.points := C.mem _
  have he : z+w=u.1 := starProjection_add_starProjection_orthogonal _
  have hz : z ∈ C.P := proj_mem _ _
  have hw : w ∈ C.Pᗮ := proj_mem _ _
  have hh : ‖u.1‖^2=‖z‖^2+‖w‖^2 := by rw [←he,pyth hz hw]
  have h : (z,u.2) ∈ C.points := by
    constructor
    · change (C.P.starProjection z,u.2) ∈ C.S
      rw [starProjection_eq_self_iff.mpr hz]
      exact hu.1
    change ‖z‖ ≤ R
    apply le_trans _ hu.2
    nlinarith only [hh,sq_nonneg ‖w‖,norm_nonneg u.1]
  have h1 : cost 0 0 u ≤ cost 0 0 (z,u.2) :=
    isMinOn_iff.mp (C.model.minimal 0) _ h
  simp [cost,energy] at h1
  apply norm_eq_zero.mp
  change ‖w‖=0
  nlinarith only [hh,h1]

lemma Next.save (H : Next C D e κ y) (hy : 0<y) (hν : 0<ν)
    (hq : q ≤ (C.opt 0).2) (hs : (req κ y+ν*R)^2 ≤ 2*κ*q)
    (h0 : C.fn.f 0=1) : D.fn.f 0=1 ∧ q ≤ (D.opt 0).2 := by
  obtain ⟨hr,ho⟩ := H.keep hy hν hq hs (by simp [C.origin_zero,Tiny])
  rw [ho]
  exact ⟨(congrArg Prod.fst hr).trans h0,hq⟩

def start (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hr : 0 ≤ R) :
    Chamber E 0 R where
  P := ⊥
  S := empty E 1
  Y := 0
  cell := base zero_le_one
  fit := by simpa using hr
  known := fun _ hu => hu.1

end PL01.Family.Oracle.Ill.Roof
