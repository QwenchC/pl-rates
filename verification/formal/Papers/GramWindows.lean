import Papers.GramVectors
/-! The vector window and the finite matrix constraints agree in both directions. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.FiniteGram
open Submodule Module Matrix
open scoped MatrixOrder
variable {ι J : Type*}

open Req
variable {n : ℕ} {a m : ℝ} {d : ι → Site E}
variable {x : Key ι n → E} {z : Req ι → E × ℝ} {b : Nodes ι n → ℝ}

theorem Rep.rows (H : Rep d x z b) (h : Window a m d z n) : Rows a m d (gram ℝ x) b := by
  have hr (i : ι) : b (rt n i)=((d i).lift m).2 := by
    rw [H.ht]
    exact congrArg Prod.snd (h.root i)
  refine ⟨fun i j => ?_,hr,fun u => ?_,fun i u => ?_,fun u v w e => ?_,fun u v k e => ?_⟩
  · rw [gram_apply,H.orig,H.orig]
  · rw [H.charge];exact h.nn _ u.property
  · rw [hr,H.observation,H.ht];exact h.obs _ _ u.property
  · rw [average,H.vec,H.vec,H.vec,H.ht,H.ht,H.ht,e,
      h.combine _ _ (e ▸ w.property)]
    exact ⟨rfl,rfl⟩
  rw [H.charge,H.charge,H.spread,e]
  exact h.descend _ _ (e ▸ v.property)

theorem Rep.window (H : Rep d x z b) (h : Rows a m d (gram ℝ x) b) : Window a m d z n := by
  constructor
  · intro i
    apply Prod.ext
    · exact (H.vec (rt n i)).symm.trans (H.y i)
    exact (H.ht (rt n i)).symm.trans (h.root i)
  · intro u hu
    rw [← H.charge m ⟨u,hu⟩]
    exact h.nn _
  · intro i u hu
    have hw := h.obs i ⟨u,hu⟩
    rw [h.root,H.observation,H.ht] at hw
    exact hw
  · intro u v hw
    have hl := hw
    simp only [level] at hl
    have he := h.mid ⟨u,by omega⟩ ⟨v,by omega⟩ ⟨_,hw⟩ rfl
    rw [average,H.vec,H.vec,H.vec,H.ht,H.ht,H.ht] at he
    exact Prod.ext he.2 he.1
  intro u k hv
  have hl := hv
  simp only [level] at hl
  have he := h.down ⟨u,by omega⟩ ⟨_,hv⟩ ⟨k,by omega⟩ rfl
  rw [H.charge,H.charge,H.spread] at he
  exact he
end Interp.FiniteGram
end PL01.Family
