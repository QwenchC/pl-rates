import Papers.PetalWest
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}
namespace West
variable (A₀ : West x y z k V W s L α R)
include A₀

lemma dx₀ (u : ℝ) : ⟪g₀,way₀ k W s L u⟫=u := by
  by_cases h : u≤reach W s
  · rw [way₀,join_left h,arr₀]
    exact turn_active (by rw [dot₀];rfl) (by rw [dot₀];rfl) _ _
  rw [way₀,join_right A₀.joint (le_of_not_ge h),out₀]
  exact turn_active (by rw [dot₀];rfl) (by rw [dot₀];rfl) _ _

lemma pair₀ (u : ℝ) : ⟪g₁ x y,arr₀ k W u⟫=u := by
  apply turn_active
  · rw [dot₁]
    change x*1+y*k=1
    rw [mul_one,A₀.cent]
  simp [dot₁,e₂,point]

lemma nproj : ⟪g₁ x y,n₀ k s L⟫=(1-x)/L := by
  rw [dot₁]
  change x*0+y*(k/L)=(1-x)/L
  rw [mul_zero,zero_add,← mul_div_assoc]
  congr 1
  linarith [A₀.cent]

lemma pay₁ : Share (way₀ k W s L) V R (g₁ x y) (f₀ x L α) := by
  have hl := A₀.span
  have hh : Share (out₀ k s L) (reach W s) R (g₁ x y) (f₀ x L α) := by
    rw [← A₀.mid,A₀.finish,out₀]
    have e := turn_share A₀.exit (G:=g₁ x y) (D:=g₀) (d:=x) (by simp [g₀,point])
      A₀.nproj (div_nonneg (sub_nonneg.mpr A₀.small) hl.le) (by field_simp;linarith)
    convert e using 1
    rw [f₀,gap,sag_eq]
    field_simp
  have e := Share.join A₀.approach A₀.depart A₀.joint
    (Share.zero (fun u _ => A₀.pair₀ u) A₀.early) hh
  rwa [zero_add] at e

lemma pay₂ : Share (way₀ k W s L) V R (g₂ z) (f₂ z W s L α) := by
  have hl := A₀.span
  have hz := A₀.height
  have hu : z*s≤1 := by linarith [(le_div_iff₀ hz).mp A₀.top]
  have a : Share (arr₀ k W) V (reach W s) (g₂ z) (z*sag W (1/z) s) := by
    rw [← A₀.left,arr₀]
    have e := turn_share A₀.entry (G:=g₂ z) (D:=d₀ k) (d:=0) (by simp [d₀,point])
      (Z:=e₂) (z:=z) (by simp [e₂,point]) hz.le (by field_simp;linarith)
    convert e using 1
    rw [sag_eq]
    field_simp
    ring
  have b : Share (out₀ k s L) (reach W s) R (g₂ z)
      ((1-z*s)*m₁ 1 L α+z*s*gap 1 L α) := by
    rw [← A₀.mid,A₀.finish,out₀]
    have e := turn_share A₀.exit (G:=g₂ z) (D:=g₀) (d:=0) (by simp [g₀,point])
      (Z:=n₀ k s L) (z:=z*s/L) (by rw [dot₂,mul_div_assoc];rfl)
      (div_nonneg (mul_nonneg hz.le A₀.head) hl.le) (by field_simp;linarith)
    convert e using 1
    rw [gap,sag_eq]
    field_simp
    ring
  rw [f₂,add_assoc]
  exact Share.join A₀.approach A₀.depart A₀.joint a b

theorem first : First x y z R (f₀ x L α) (f₂ z W s L α) (leg₀ k W s L V) := by
  refine ⟨A₀.run.starting A₀.depth.le,Share.starting A₀.run A₀.depth.le
    (Share.zero (fun u _ => A₀.dx₀ u) A₀.run.order) (A₀.dx₀ _),
    A₀.pay₁.starting A₀.run A₀.depth.le ?_,A₀.pay₂.starting A₀.run A₀.depth.le ?_⟩
  · rw [A₀.launch,A₀.pair]
  rw [A₀.launch,A₀.high]
end West

end PL01.Family.TwoQuery.Pattern
