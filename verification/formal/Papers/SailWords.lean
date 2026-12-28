import Papers.SailTriangle
import Papers.SailUniform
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

def Word (F : Finset ι) := {xs : List ι // xs.Nodup ∧ xs.toFinset=F}

omit [Fintype ι] in
lemma word_perm {F : Finset ι} (v w : Word F) : v.val.Perm w.val := by
  rw [List.perm_ext_iff_of_nodup v.property.1 w.property.1]
  intro i
  exact (List.mem_toFinset (a:=i) (l:=v.val)).symm.trans (by rw [v.property.2];exact (List.mem_toFinset (a:=i) (l:=w.val)).symm.trans (by rw [w.property.2]) |>.symm)

instance (F : Finset ι) : Finite (Word F) := by
  let u : Word F := ⟨F.toList,F.nodup_toList,F.toList_toFinset⟩
  have h : ∀ w : Word F,w.val∈u.val.permutations := fun w =>
    List.mem_permutations.mpr (word_perm w u)
  have hf := u.val.permutations.finite_toSet
  exact Finite.of_injective (fun w : Word F => (⟨w.val,h w⟩ : {x // x∈u.val.permutations}))
    (fun _ _ e => Subtype.ext (Subtype.mk.inj e))

def sorted (F : Finset ι) (H : Vec ι) : Word F :=
  let L := F.toList.mergeSort (fun a b => decide (H b≤H a))
  have e : L.Perm F.toList := List.mergeSort_perm _ _
  ⟨L,e.nodup_iff.mpr F.nodup_toList,by ext i;rw [List.mem_toFinset,e.mem_iff,mem_toList]⟩

omit [Fintype ι] in
lemma sorted_order (F : Finset ι) (H : Vec ι) : Decr H (sorted F H).val := by
  have h := List.pairwise_mergeSort (le:=fun a b => decide (H b≤H a))
    (by simp only [decide_eq_true_eq];intro a b c h k;exact k.trans h)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq];intro a b;exact le_total _ _) F.toList
  simp only [decide_eq_true_eq] at h
  exact h

omit [Fintype ι] in section
lemma Decr.rank (d : Decr H xs) (hi : i∈xs) (hj : j∈xs) (he : xs.idxOf i≤xs.idxOf j) :
    H j≤H i := by
  have h₁ := List.idxOf_lt_length_iff.mpr hi
  have h₂ := List.idxOf_lt_length_iff.mpr hj
  rw [← List.getElem_idxOf h₁,← List.getElem_idxOf h₂]
  rcases he.eq_or_lt with h|h
  · simp [h]
  exact List.pairwise_iff_getElem.mp d _ _ h₁ h₂ h

lemma Word.mem {F : Finset ι} (u : Word F) (i : ι) : i∈u.val ↔ i∈F := by
  rw [← List.mem_toFinset,u.property.2]
end

lemma Word.ok {F : Finset ι} (u : Word F) (hf : F≠Finset.univ) : Allowed Finset.univ u.val := by
  refine ⟨u.property.1,subset_univ _,?_⟩
  rw [u.property.2,Finset.sdiff_nonempty]
  exact fun h => hf (Subset.antisymm (subset_univ _) h)

end PL01.Family.Coin.Fixed.Core.Saddle
