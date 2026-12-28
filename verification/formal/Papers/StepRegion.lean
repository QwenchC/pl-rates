import Papers.CoreGuarantee
import Papers.TrailPlane
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

def Wall (δ : ℝ) (w : E × ℝ) (x : E) := 1+δ^2*w.2-δ*⟪w.1,x⟫

def region (δ : ℝ) (P : Submodule ℝ E) (H : Set (E × ℝ)) : Set (E × ℝ) :=
  {u | u.1 ∈ P ∧ u.2 ∈ Icc (0:ℝ) 1 ∧ ∀ w ∈ H, Wall δ w u.1 ≤ u.2}

structure Sheet (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (δ : ℝ) where
  P : Submodule ℝ E
  H : Set (E × ℝ)
  axes : ∀ w ∈ H, w.1 ∈ P
  live : (region δ P H).Nonempty

namespace Sheet
variable (C : Sheet E δ)

def points := region δ C.P C.H

lemma closed : IsClosed C.points := by
  have h : IsClosed {x : E × ℝ | ∀ w ∈ C.H, Wall δ w x.1 ≤ x.2} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_le (show Continuous (fun x : E × ℝ => Wall δ w x.1) by unfold Wall;fun_prop)
        continuous_snd
  exact (C.P.closed_of_finiteDimensional.preimage continuous_fst).inter
    ((isClosed_Icc.preimage continuous_snd).inter h)

omit [FiniteDimensional ℝ E] in
lemma convex : Convex ℝ C.points := by
  intro u hu v hv a b ha hb he
  refine ⟨C.P.convex hu.1 hv.1 ha hb he,
    convex_Icc (𝕜:=ℝ) _ _ hu.2.1 hv.2.1 ha hb he,?_⟩
  intro w hw
  have h1 := mul_le_mul_of_nonneg_left (hu.2.2 w hw) ha
  have h2 := mul_le_mul_of_nonneg_left (hv.2.2 w hw) hb
  simp only [Wall,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    inner_add_right,real_inner_smul_right] at h1 h2 ⊢
  linear_combination h1+h2-(1+δ^2*w.2)*he

def model : Lift E where
  S := C.points
  m := 0
  cap := by norm_num
  cvx := C.convex
  att x := attain C.live C.closed C.convex (fun u hu => by
    simpa [energy] using hu.2.1.1) (by norm_num) x

def fn := Interp.smooth C.model
def opt (x : E) := C.model.pt x
lemma mem (x : E) : C.opt x ∈ C.points := C.model.mem x
lemma support (x : E) : Touch C.points (C.opt x) (C.fn.g x) :=
  touch_support.mpr (C.model.support x)
lemma val (x : E) : C.fn.f x=(C.opt x).2+‖x-(C.opt x).1‖^2/2 := by
  change PL01.cost 0 x _=_
  simp [PL01.cost,energy,opt]
lemma grad (x : E) : C.fn.g x=x-(C.opt x).1 := rfl
end Sheet

end PL01.Family.Coin.Fixed.Core.Steps
