import Papers.StepInitial
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

lemma Data.first_value {C : Sheet E δ} (h : Data R P G T Z A 0 0)
    (ho : C.opt 0=(δ • T 0,liftH δ A 0)) : C.fn.f 0=1 := by
  rw [C.val,ho]
  simp only [h.head,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,h.first,
    liftH,bill,past,Nat.cast_zero,zero_add,div_eq_mul_inv,half_inv]
  ring

lemma seed (d : Scale R δ A) (h : Data R P G T Z A 0 0)
    (hp : P≤W) (hw : finrank ℝ W ≤ cap k l 0)
    (hx : M [] ∈ W) (ht : M []∈Pᗮ) :
    ∃ C, Near (δ:=δ) R C M W G T Z A 0 k l 0 := by
  let C : Sheet E δ := {
    P:=P
    H:=walls A G T 0
    axes:=by rintro _ ⟨i,hi,rfl⟩;exact h.mem _ hi
    live:=⟨_,h.feasible d le_rfl⟩ }
  have hit (x : E) (hx : x∈Pᗮ) : C.opt x=(δ • T 0,liftH δ A 0) := by
    refine C.hit (h.feasible d le_rfl) ?_ (lift_eq A δ G T 0) ?_
    · exact ⟨0,le_rfl,rfl⟩
    rw [h.head,sub_self,smul_zero,sub_zero]
    exact hx
  have h0 := hit 0 (zero_mem _)
  refine ⟨C,⟨hp,hw,?_,h.first_value h0⟩,h,rfl,h0,?_,?_⟩
  · intro i hi;rw [Nat.eq_zero_of_le_zero hi];exact hx
  · intro i hi;rw [Nat.eq_zero_of_le_zero hi];exact hit _ ht
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi,h.head,sub_self,smul_zero,sub_zero]
  exact ht

end PL01.Family.Coin.Fixed.Core.Steps
