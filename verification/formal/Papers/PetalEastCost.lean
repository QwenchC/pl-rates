import Papers.PetalEastRun
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}
namespace East
variable (A₁ : East x y z k V b o w τ t l β r)
include A₁

lemma pay₀ : Share (way₁ x y b z o w t l) V r g₀ (j₀ o w τ t b l β) := by
  have ho := A₁.front
  have hl := A₁.span
  have a : Share (arr₁ x y b z o w) V (reach w t) g₀ (o*sag w τ t) := by
    rw [← A₁.left,arr₁]
    have e := turn_share A₁.entry (G:=g₀) (D:=d₁ x y b z) (d:=x/b^2)
      (by rw [dot₀];rfl) (Z:=n₁ x o b) (z:=o) (by rw [dot₀];rfl) ho.le A₁.angle.le
    convert e using 1
    rw [sag_eq]
    linear_combination (norm:=ring) m₁ w τ t*A₁.angle
  have b' : Share (out₁ x y b z o t l) (reach w t) r g₀
      (o*((τ-t)*m₁ b l β+t*gap b l β)) := by
    rw [← A₁.mid,A₁.finish,out₁]
    have e := turn_share A₁.exit (G:=g₀) (D:=e₁ x y b) (d:=x/b^2)
      (by rw [dot₀];rfl) (Z:=z₁ x o b z t l) (z:=t*o/l) (by rw [dot₀];rfl)
      (div_nonneg (mul_nonneg A₁.head ho.le) hl.le)
      (by rw [mul_div_cancel₀ _ hl.ne'];linarith [A₁.angle,mul_le_mul_of_nonneg_right A₁.top ho.le])
    convert e using 1
    rw [gap,sag_eq,show 1-x/b^2=τ*o by linarith [A₁.angle]]
    field_simp
    ring
  rw [j₀,add_assoc,mul_add]
  exact Share.join A₁.approach A₁.depart A₁.joint a b'

lemma last_proj (u : ℝ) : ⟪g₂ z,arr₁ x y b z o w u⟫=u := by
  apply turn_active
  · rw [dot₂]
    change z*(1/z)=1
    have hz := A₁.height
    field_simp
  rw [dot₂]
  exact mul_zero z

lemma pay₂ : Share (way₁ x y b z o w t l) V r (g₂ z) (j₂ b l β) := by
  have hl := A₁.span
  have hz := A₁.height
  have hh : Share (out₁ x y b z o t l) (reach w t) r (g₂ z) (j₂ b l β) := by
    rw [← A₁.mid,A₁.finish,out₁]
    have e := turn_share A₁.exit (G:=g₂ z) (D:=e₁ x y b) (d:=0) (by simp [e₁,point])
      (Z:=z₁ x o b z t l) (z:=1/l) (by rw [dot₂];change z*(1/z/l)=1/l;field_simp)
      (by positivity) (by field_simp;linarith)
    convert e using 1
    rw [j₂,gap,sag_eq]
    field_simp
    ring
  have e := Share.join A₁.approach A₁.depart A₁.joint
    (Share.zero (fun u _ => A₁.last_proj u) A₁.early) hh
  rwa [zero_add] at e

theorem second : Second x y z r (j₀ o w τ t b l β) (j₂ b l β) (leg₁ x y b z o w t l V) := by
  refine ⟨A₁.run.starting A₁.depth.le,A₁.pay₀.starting A₁.run A₁.depth.le ?_,
    Share.starting A₁.run A₁.depth.le (Share.zero (fun u _ => A₁.own_y u) A₁.run.order)
    (A₁.own_y _),A₁.pay₂.starting A₁.run A₁.depth.le ?_⟩
  · rw [A₁.launch,Hub.own]
  rw [A₁.launch,A₁.high]
end East

end PL01.Family.TwoQuery.Pattern
