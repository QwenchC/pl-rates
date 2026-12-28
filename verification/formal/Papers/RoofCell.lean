import Papers.RoofPlane
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

structure Chamber (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ξ R : ℝ) where
  P : Submodule ℝ E
  S : Set (E × ℝ)
  Y : E
  cell : Cell ξ 1 Y S
  fit : ‖Y‖ ≤ R
  known : ∀ u ∈ S, u.1 ∈ P

namespace Chamber
variable (C : Chamber E ξ R)

def points : Set (E × ℝ) := {u | (C.P.starProjection u.1,u.2) ∈ C.S ∧ ‖u.1‖ ≤ R}

omit [FiniteDimensional ℝ E] in
lemma axis : C.Y ∈ C.P := C.known _ C.cell.tip
lemma tip : (C.Y,0) ∈ C.points := by
  refine ⟨?_,C.fit⟩
  change (C.P.starProjection C.Y,0) ∈ C.S
  rw [starProjection_eq_self_iff.mpr C.axis]
  exact C.cell.tip

lemma bounds (hu : u ∈ C.points) : 0 ≤ u.2 ∧ u.2 ≤ 1 := C.cell.height (C.P.starProjection u.1,u.2) hu.1

lemma compact : IsCompact C.points := by
  have hw : IsClosed C.points :=
    (C.cell.compact.isClosed.preimage (show Continuous (fun u : E × ℝ =>
      (C.P.starProjection u.1,u.2)) by fun_prop)).inter (isClosed_le
        (show Continuous (fun u : E × ℝ => ‖u.1‖) by fun_prop) (continuous_const (y:=R)))
  apply ((isCompact_closedBall (0:E) R).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).of_isClosed_subset hw
  intro u hu
  exact ⟨by simpa using hu.2,C.bounds hu⟩

lemma convex : Convex ℝ C.points := by
  intro u hu v hv a b ha hb he
  constructor
  · simpa only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      map_add,map_smul,Prod.mk_add_mk,Prod.smul_mk] using C.cell.convex hu.1 hv.1 ha hb he
  change ‖a • u.1+b • v.1‖ ≤ R
  have h := norm_add_le (a • u.1) (b • v.1)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] at h
  linarith only [h,mul_le_mul_of_nonneg_left hu.2 ha,mul_le_mul_of_nonneg_left hv.2 hb,
    congrArg (fun t => t*R) he]

def model : Lift E where
  S := C.points
  m := 0
  cap := by norm_num
  cvx := C.convex
  att x := C.compact.exists_isMinOn ⟨_,C.tip⟩
    (show Continuous (cost 0 x) by unfold cost energy;fun_prop).continuousOn
def fn := Interp.smooth C.model
def opt (x : E) := C.model.pt x
lemma mem (x : E) : C.opt x ∈ C.points := C.model.mem x
lemma support (x : E) : Touch C.points (C.opt x) (C.fn.g x) :=
  touch_support.mpr (C.model.support x)
lemma val (x : E) : C.fn.f x=(C.opt x).2+‖x-(C.opt x).1‖^2/2 := by
  change cost 0 x _=_
  simp [cost,energy,opt]
lemma grad (x : E) : C.fn.g x=x-(C.opt x).1 := rfl

end Chamber

end PL01.Family.Oracle.Ill.Roof
