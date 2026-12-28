import Papers.CoveStrict
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

def mid (N : ℕ) : Ix N := ⟨N/2,by omega⟩

lemma mid_pos (hn : 2≤N) : 0<(mid N).val := by rw [mid];simp;omega
lemma mid_unit (hn : 2≤N) : coeff N (mid N)=1 := by
  have h : (mid N).val<N := Steps.middle hn
  rw [coeff,wt,ite_eq_right (mid_pos hn).ne',node,ite_eq_right h.ne]

theorem nearby (K : Couple N (N/2)) (hb : 0≤b) (hu : b< slopeK (mid N)/2) :
    ∃ η>0,∃ ε>0,Follows K (mid N) η b ε ∧
      ∀ i<N, ¬(N=2*(N/2) ∧ i+1=N/2) →
        ∃ S : Device N i,Works K.toGerm S (mid N) η := by
  obtain ⟨η,hη,ε,hε,hs⟩ := stay K (mid_pos K.hn) (mid_unit K.hn) hu
  refine ⟨η,hη,ε,hε,hs,?_⟩
  intro i hi he
  by_cases h : i=N/2
  · subst i
    exact ⟨K.test,center_safe hs hb hε⟩
  obtain ⟨S⟩ := init_device hi
  exact ⟨S,remote_safe hs hb hε hi (strict_width K.hn hi h he) S⟩

theorem odd_rows (K : Couple N (N/2)) (ho : Odd N) :
    ∃ η>0,∀ i<N,∃ S : Device N i,Works K.toGerm S (mid N) η := by
  have hn := K.hn
  obtain ⟨η,hη,_,_,_,h⟩ := nearby K (b:=0) le_rfl
    (half_pos (slopeK_pos (by omega) _))
  obtain ⟨n,he⟩ := ho
  exact ⟨η,hη,fun _ hi => h _ hi (by omega)⟩

end PL01.Family.Coin.Fixed.Core.Star
