import Papers.ReadingList
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Saturated
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

namespace Lists
variable {l : List ℝ}

open UniformSpace
variable {A : ℕ → Ultra.Model.{u} p ℓ}

lemma next (he : 0≤e) (X : Ultra.Vec A) (Y : ∀ i,(A i).V)
    (hu : ∀ i,Step (A i).F.g h e (X i) (Y i)) :
    ∃ Z : Ultra.Vec A, (∀ i,Z i=Y i) ∧
      Step (Ultra.limit A).F.g h e (X : Ultra.Space A) (Z : Ultra.Space A) := by
  let B := X-h • Ultra.grad X
  obtain ⟨a,ha⟩ := B.bnd
  obtain ⟨b,hb⟩ := (Ultra.grad X).bnd
  have ht : Y∈Ultra.bounded A := by
    refine ⟨|h| *e*b+a,?_⟩
    intro i
    calc
      _ ≤ ‖Y i-B i‖+‖B i‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add ((hu i).trans
        (mul_le_mul_of_nonneg_left (hb i) (mul_nonneg (abs_nonneg _) he))) (ha i)
  let Z : Ultra.Vec A := ⟨Y,ht⟩
  refine ⟨Z,fun _ => rfl,?_⟩
  change Step Ultra.g h e (X : Ultra.Space A) (Z : Ultra.Space A)
  rw [Step,Ultra.gcoe,← Completion.coe_smul,← Completion.coe_sub,
    ← Completion.coe_sub,Completion.norm_coe,Completion.norm_coe]
  exact le_of_tendsto_of_tendsto (Ultra.tnorm (Z-B))
    ((Ultra.tnorm (Ultra.grad X)).const_mul (|h| *e)) (Eventually.of_forall hu)

lemma close_path (he : 0≤e) (X : Ultra.Vec A) (Y : ∀ i,(A i).V)
    (W : ∀ i,walk (A i).F.g e (X i) (Y i) l) :
    ∃ Z : Ultra.Vec A, (∀ i,Z i=Y i) ∧
      walk (Ultra.limit A).F.g e (X : Ultra.Space A) (Z : Ultra.Space A) l := by
  induction l generalizing X with
  | nil => exact ⟨X,W,rfl⟩
  | cons h l ih =>
    simp only [walk] at W
    choose U B T using W
    obtain ⟨Q,hQ,R⟩ := next he X U B
    obtain ⟨Z,hZ,M⟩ := ih Q (fun i => by rw [hQ];exact T i)
    exact ⟨Z,hZ,(Q : Ultra.Space A),R,M⟩

def normalized (p ℓ e : ℝ) (l : List ℝ) : Set ℝ :=
  {r | ∃ (M : Ultra.Model.{u} p ℓ) (y : M.V), walk M.F.g e 0 y l ∧ M.F.f y=r}

lemma compact (p ℓ : ℝ) (he : 0≤e) (l : List ℝ) :
    IsCompact (normalized.{u} p ℓ e l) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro t ht
  change ∀ i, ∃ (M : Ultra.Model.{u} p ℓ) (y : M.V),walk M.F.g e 0 y l ∧ M.F.f y=t i at ht
  choose M Y W H using ht
  obtain ⟨Z,hZ,A⟩ := close_path (A:=M) he 0 Y W
  rw [Completion.coe_zero] at A
  let y : (Ultra.limit M).V := (Z : Ultra.Space M)
  have h : MapClusterPt ((Ultra.limit M).F.f y) atTop t := by
    apply mapClusterPt_iff_ultrafilter.mpr
    refine ⟨Ultra.ultr,Ultra.along_le,?_⟩
    change Tendsto t Ultra.along (𝓝 (Ultra.f (Z : Ultra.Space M)))
    rw [Ultra.fcoe]
    exact (Ultra.tfunc Z).congr' (Eventually.of_forall (fun i => by
      rw [hZ,H]))
  exact ⟨_,⟨Ultra.limit M,y,A,rfl⟩,h.tendsto_subseq⟩

end Lists

end Relative.Saturated
end PL01.Family
