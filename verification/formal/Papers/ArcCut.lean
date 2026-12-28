import Papers.ArcOnly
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
variable {p ℓ h k α β t e r s u v w η d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

namespace Lists
variable {l : List ℝ}

open Schedule
variable {a z : Knot E} {V : Set E} {b : E}

def advanceTo (κ : Param) (V : Set E) (a : Knot E) (h e q : ℝ) (y : E) :=
  ∃ (z : Knot E) (K : Set (E × ℝ)), z.t=y ∧ 0 < z.w ∧ Segment κ V a z K ∧
    ‖z.pt-(a.pt-h • a.grad)‖≤ |h| *e*‖a.grad‖ ∧ z.value κ=q*a.value κ

omit [CompleteSpace E] in
lemma restore_line {ρ q : ℝ} {j : Knot E} {K : Set (E × ℝ)}
    (B : Patch (level κ) V b) (hx : a.t ∈ V) (hy : j.t ∈ V) (hw : 0<a.w)
    (A : Segment κ (fan V) a j K) (hj : j.w=ρ*a.w)
    (hm : a.pt-h • a.grad=j.z-(P*a.w) • j.t)
    (hh : 0<h) (he : 0≤e) (hq : 0<q) (hb : q≤ρ)
    (ha : ρ=q+κ.a*(q-h*e-P)) :
    advanceTo κ (fan V) a h e (q^2) j.t := by
  have hρ := hq.trans_le hb
  obtain ⟨L,T⟩ := Knot.straight B.sector (B.mem_fan hy)
    (show 0<j.w from hj.symm ▸ mul_pos hρ hw) ((div_le_one hρ).mpr hb)
  let U := j.endLine κ (q/ρ)
  have h1 : (q/ρ)*j.w=q*a.w := by rw [hj,← mul_assoc,div_mul_cancel₀ _ hρ.ne']
  have h2 : j.duration κ (q/ρ)=(q-h*e-P)*a.w := by
    rw [Knot.duration,sub_mul,one_mul,h1,hj,div_eq_iff κ.ha.ne']
    linear_combination a.w*ha
  have h3 : U.w=q*a.w := h1
  refine ⟨U,K∪L,rfl,h3.symm ▸ mul_pos hq hw,A.join T,?_,?_⟩
  · rw [hm,show U.pt-(j.z-(P*a.w) • j.t)=-(h*e*a.w) • j.t by
      change j.z+j.duration κ (q/ρ) • j.t + -((q/ρ*j.w) • j.t)-_=_
      rw [h2,h1];module]
    rw [Knot.grad,norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_neg,abs_of_nonneg (by positivity),abs_of_pos hh,abs_of_pos hw,B.unit _ hy,B.unit _ hx]
    exact le_of_eq (by ring)
  rw [Knot.value_eq U κ (B.unit _ hy),Knot.value_eq a κ (B.unit _ hx),h3]
  ring

lemma full_short (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
    (ht : (1+d)≤ steps H e 0) (hd : 0<d)
    (C : Pattern (param H) d r) (hz : C.z=0) :
    Fit H e (1+d) 0 C.v := by
  have A := as_card C hd
  have hu : C.v≤root (param H) C.z := by
    apply (A.before_or_at _).1
    rw [← radius_eq C]
    linarith only [C.extra,C.end₁,C.end₂,mul_nonneg C.pos.le C.extra]
  rw [hz] at A hu
  have ht' : stepAt (param H) 0 C.v=1+d := by
    rw [stepAt,← A.proj]
    exact A.span.symm
  obtain ⟨u,hb,hk⟩ := (site H he he' (le_refl 0)).spec he he'
  have hv : C.v∈Ioc 0 (root (param H) 0) := ⟨A.later,hu⟩
  have hle := ((step_mono _ (le_refl (0:ℝ))).le_iff_le hv u).mp
    (ht'.le.trans (ht.trans hk.ge))
  have hx := (bill_mono _ (le_refl (0:ℝ)) he).monotoneOn hv u hle
  rw [hb,bill,ht',sub_nonpos] at hx
  exact ⟨⟨le_rfl,A.later,hu⟩,ht',hx,.inl rfl⟩

end Lists

end Relative.Saturated
end PL01.Family
