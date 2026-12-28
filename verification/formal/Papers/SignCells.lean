import Papers.IndexTransfer
/-! Every bounded open cell has a sample at the derivative of a pair product. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}
open scoped Classical
universe u v
variable {α : Type u} {β : Type v} {R : Subring (α → ℝ)} {A B : Polynomial R} {s w : α}

variable {S : Finset R[X]}

def cuts (s : α) (S : Finset R[X]) : Finset ℝ := S.biUnion (fun A => rootsOf (atVar s A))

lemma touch (hx : x ∈ rootsOf p) : p≠0 ∧ eval x p=0 := by
  by_cases h : p=0
  · simp [h,rootsOf] at hx
  exact ⟨h,(mem_roots h).mp (Multiset.mem_toFinset.mp hx)⟩

lemma color {J : Set ℝ} (hJ : IsPreconnected J) (hx : x∈J) (hy : y∈J)
    (h : ∀ t∈J, t∉cuts s S) (hA : A∈S) : hue (atVar s A) x=hue (atVar s A) y := by
  let p := atVar s A
  by_cases hp : p=0
  · change hue p _=hue p _;simp [hp,hue]
  have hq (t : ℝ) (ht : t∈J) : eval t p≠0 :=
    elsewhere (fun e => h t ht (Finset.mem_biUnion.mpr ⟨_,hA,e⟩)) hp
  have he (u v : ℝ) (hu : u∈J) (hv : v∈J) (ha : eval u p<0) (hb : 0<eval v p) : False := by
    obtain ⟨w,hw,e⟩ := hJ.intermediate_value hu hv p.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (eval u p) (eval v p) from ⟨ha.le,hb.le⟩)
    exact hq w hw e
  rcases (hq _ hx).lt_or_gt with e|e <;> rcases (hq _ hy).lt_or_gt with f|f
  · exact (tint_neg e).trans (tint_neg f).symm
  · exact (he _ _ hx hy e f).elim
  · exact (he _ _ hy hx f e).elim
  exact (tint_pos e).trans (tint_pos f).symm

lemma midpoint (ha : a∈cuts s S) (hb : b∈cuts s S) (hab : a<b) :
    ∃ A∈S, ∃ B∈S, ∃ x∈Ioo a b, x∈rootsOf (atVar s (derivative (A*B))) := by
  obtain ⟨A,hA,e⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨B,hB,f⟩ := Finset.mem_biUnion.mp hb
  have h1 := touch e;have h2 := touch f
  let p := atVar s (A*B)
  have hp : p≠0 := by unfold p;rw [map_mul];exact mul_ne_zero h1.1 h2.1
  have hr : eval a p=0 := by simp [p,h1.2]
  have hs : eval b p=0 := by simp [p,h2.2]
  have hd : derivative p≠0 := by
    intro h
    apply hp
    have he := eq_C_of_derivative_eq_zero h
    rw [he,eval_C] at hr
    exact he.trans (by rw [hr,map_zero])
  obtain ⟨x,hx,ht⟩ := exists_deriv_eq_zero hab p.continuous.continuousOn (hr.trans hs.symm)
  have hw : atVar s (derivative (A*B))=derivative p := (derivative_map (A*B) (atPoint R s)).symm
  refine ⟨A,hA,B,hB,x,hx,?_⟩
  rw [hw]
  exact Multiset.mem_toFinset.mpr ((mem_roots hd).mpr (p.deriv.symm.trans ht))

end PL01.Family.RealSigns
