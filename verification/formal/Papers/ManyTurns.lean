import Papers.ScalarRegion
/-! The outputs at a fixed sine input under integer turns, including the affine endpoint. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}

variable {K : ℝ}

def repeated (F : ℝ → ℝ) (x : ℝ) := {y | ∃ t, sin t = sin x ∧ F t=y}

lemma repeated_id (x : ℝ) : (repeated id x).Infinite := by
  have h : Function.Injective (fun n : ℕ => x+(n:ℝ)*(2*π)) := by
    intro n m e
    have he := mul_right_cancel₀ (by positivity : 2*π≠0) (add_left_cancel e)
    exact Nat.cast_injective (R:=ℝ) he
  exact (infinite_range_of_injective h).mono (by rintro _ ⟨n,rfl⟩;exact ⟨_,sin_add_nat_mul_two_pi x n,rfl⟩)

lemma repeated_cos (hK : Irrational K) (x : ℝ) :
    (repeated (fun t => cos (K*t)) x).Infinite := by
  let T (n : ℕ) := K*(x+(n:ℝ)*(2*π))
  let V (n : ℕ) := (cos (T n),0 ≤ sin (T n))
  have hv : Function.Injective V := by
    intro n m h
    obtain ⟨hc,hd⟩ := Prod.mk.inj h
    have he : sin (T n)^2=sin (T m)^2 := by
      have hs := sin_sq_add_cos_sq (T n)
      rw [hc] at hs
      linarith [sin_sq_add_cos_sq (T m)]
    have hf : sin (T n)=sin (T m) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
      · exact e
      by_cases hu : 0 ≤ sin (T n)
      · linarith [hd.mp hu]
      have hu' := not_le.mp (mt hd.mpr hu)
      linarith
    have h1 : cos (T n-T m)=1 := by
      rw [cos_sub,hc,hf];nlinarith [sin_sq_add_cos_sq (T m)]
    obtain ⟨a,ha⟩ := (cos_eq_one_iff _).mp h1
    by_contra hne
    have hn : (n:ℤ)-m≠0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    apply (irrational_iff_ne_rational K).mp hK a _ hn
    apply (eq_div_iff (by exact_mod_cast hn : (((n:ℤ)-m:ℤ):ℝ) ≠ 0)).mpr
    push_cast
    apply mul_right_cancel₀ (by positivity : 2*π≠0)
    unfold T at ha
    linarith
  intro h
  apply (infinite_range_of_injective hv)
  refine (h.prod (finite_univ (α:=Prop))).subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨⟨_,sin_add_nat_mul_two_pi x n,rfl⟩,trivial⟩

end PL01.Family.RealSigns
