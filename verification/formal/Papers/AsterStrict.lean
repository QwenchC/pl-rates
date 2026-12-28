import Papers.AsterDuo
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}
namespace Roll
variable (F : Roll s r U W Ω)
include F

lemma strict (H : ∀ i,0<W s i) (i : Fin 3) (ht : t∈Icc s r) : 0<W t i :=
  (H i).trans_le (F.mw i ⟨le_rfl,F.sorted⟩ ht ht.1)
lemma product_pos (H : ∀ i,0<W s i) (h : s<r) (i j : Fin 3) :
    0<area s r (prod W Ω i j) := by
  have ho (t : ℝ) (ht : t∈Icc s r) : 0<prod W Ω i j t :=
    div_pos (mul_pos (F.strict H i ht) (F.strict H j ht)) (F.po _ ht)
  exact intervalIntegral.integral_pos h (F.product i j)
    (fun t ht => (ho _ ⟨ht.1.le,ht.2⟩).le) ⟨s,⟨le_rfl,F.sorted⟩,ho _ ⟨le_rfl,F.sorted⟩⟩
lemma step_pos (H : ∀ i,0<W s i) (h : s<r) (i : Fin 3) :
    0<area s r (step W Ω i) := by
  have ho (t : ℝ) (ht : t∈Icc s r) : 0< step W Ω i t :=
    div_pos (F.strict H i ht) (F.po _ ht)
  exact intervalIntegral.integral_pos h (F.rate i)
    (fun t ht => (ho _ ⟨ht.1.le,ht.2⟩).le) ⟨s,⟨le_rfl,F.sorted⟩,ho _ ⟨le_rfl,F.sorted⟩⟩
lemma lower (ha : 0<a) : ∃ b : ℝ,0<b ∧ ∀ t∈Ioc (s/r) 1,b≤(F.law ha).ω t := by
  obtain ⟨v,hv,h⟩ := isCompact_Icc.exists_isMinOn ⟨s,le_rfl,F.sorted⟩ F.co
  refine ⟨Ω v/r,div_pos (F.po _ hv) F.pos,?_⟩
  intro t ht
  rw [F.omega_eq ha ht]
  exact div_le_div_of_nonneg_right (h (clock_le F.pos ⟨ht.1.le,ht.2⟩)) F.pos.le
end Roll

end PL01.Family.TwoQuery.Pattern
