import Papers.KeelInstall
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

open Oracle Oracle.Ill.Batch
variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

def detail (R : Schedule N) (p : Ix N) (U : Row N) : Row N :=
  fun j => table R.B p j+U j/axisWt R.η p

def input (R : Schedule N) (Z : Mat N) (G : Ix N → E) (n : ℕ) (p : Ix N) (U : Row N) :=
  R.δ • (tipAt (R.plan Z) G n+∑ j∈Finset.range (n+1),
    detail R p U (Fin.ofNat (N+1) j) • spread G j)


omit [FiniteDimensional ℝ E] in
lemma input_mem (R : Schedule N) (Z : Mat N) (G : Ix N → E) (n : ℕ) (p : Ix N) (U : Row N) :
    input R Z G n p U∈entered G n := by
  apply Submodule.smul_mem
  apply add_mem (tip_mem _ _ le_rfl)
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (old _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

lemma cast_lt (hp : p.val=n+1) (hj : j< n+1) :
    (Fin.ofNat (N+1) j).val=j ∧ Fin.ofNat (N+1) j<p := by
  have he : (Fin.ofNat (N+1) j).val=j := by simp [Fin.ofNat,Nat.mod_eq_of_lt (by omega : j<N+1)]
  exact ⟨he,show (Fin.ofNat (N+1) j).val<p.val by omega⟩

lemma select (R : Schedule N) (Z : Mat N) (G : Ix N → E) (x : E) (hp : p.val=n+1) :
    ∃ U, allowed p U ∧ x-input R Z G n p U∈(entered G n)ᗮ := by
  let P := entered G n
  let T := tipAt (R.plan Z) G n
  have hv : R.δ⁻¹ • P.starProjection x-T∈entered G n := sub_mem
    (Submodule.smul_mem _ _ (straightened P _)) (tip_mem _ _ le_rfl)
  obtain ⟨f,hf⟩ := expanded hv
  let U := fun j : Ix N => if j<p then (f j.val-table R.B p j)*axisWt R.η p else 0
  refine ⟨U,fun _ h => ite_eq_right h,?_⟩
  have e : (∑ j∈Finset.range (n+1),detail R p U (Fin.ofNat _ j) • spread G j)=
      R.δ⁻¹ • P.starProjection x-T := by
    apply Eq.trans _ hf
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hv,he⟩ := cast_lt hp (Finset.mem_range.mp hj)
    unfold detail U
    rw [ite_eq_left he,mul_div_cancel_right₀ _ (axisWt_pos R.unit p).ne',
      hv,add_sub_cancel]
  change x-R.δ • (T+_)∈_
  rw [e,add_sub_cancel,smul_inv_smul₀ R.hd.ne']
  exact sub_starProjection_mem_orthogonal x

omit [FiniteDimensional ℝ E] in
lemma new_input (hp : p.val=n+1) (h : Same Z Z' n)
    (hg : ∀ j≤ n,spread H j=spread G j) (R : Schedule N) :
    realPoint R Z' H (n+1)=input R Z G n p (Z' p) := by
  rw [realPoint,tip_step,add_sub_cancel_right,h.tip R (by omega) hg le_rfl,input]
  have he : (Fin.ofNat (N+1) (n+1))=p := by
    rw [←hp];ext;simp [Fin.ofNat,Nat.mod_eq_of_lt p.isLt]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [lift,he,hg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),Schedule.plan,trial_eq]
  rfl

end PL01.Family.Coin.Fixed.Core.Star.Play
