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

def held (P : Law a) (r : ℝ) (i : Fin 3) (s b : ℝ) :=
  ∀ᵐ t ∂(P.law i).μ,r*t∈Icc s b
lemma held.mono (H : held P r i s b) (hl : t≤ s) (hu : b≤x) : held P r i t x :=
  Filter.Eventually.mono H (fun _ ht => Icc_subset_Icc hl hu ht)
lemma held.support (H : held P r i s b) (t : ℝ) (ht : t∈(P.law i).μ.support) :
    r*t∈Icc s b := by
  have hc : IsClosed {t : ℝ | r*t∈Icc s b} := isClosed_Icc.preimage (continuous_const.mul continuous_id')
  exact Measure.support_subset_of_isClosed hc H ht
lemma held.empty (hu : P.U i=0) : held P r i s b := by
  have he : (P.law i).μ univ=0 := by
    rw [Gauge.U,Weight.total,measureReal_def] at hu
    exact (ENNReal.toReal_eq_zero_iff _).mp hu |>.resolve_right (measure_ne_top _ _)
  rw [held,ae_iff]
  exact measure_mono_null (subset_univ _) he
namespace Roll
variable (F : Roll s r U W Ω)
include F

lemma all_held (ha : 0<a) (i : Fin 3) : held (F.law ha) r i s r :=
  (F.ramp i).bounded.mono (fun _ ht => clock_le F.pos ht)
lemma stop (ha : 0<a) (i : Fin 3) (hx : x∈Icc s r) (he : W x i=U i) :
    held (F.law ha) r i s x := by
  have hr := F.pos
  have hi : x/r∈Icc (s/r) 1 :=
    ⟨div_le_div_of_nonneg_right hx.1 hr.le,(div_le_one hr).mpr hx.2⟩
  have hu : W (r*(x/r)) i=U i := by rw [mul_div_cancel₀ _ hr.ne',he]
  refine ((F.ramp i).stop hi hu).mono ?_
  intro t ht
  rw [mem_Icc,mul_comm]
  exact ⟨(div_le_iff₀ hr).mp ht.1,(le_div_iff₀ hr).mp ht.2⟩
lemma support_inside (ha : 0<a) (i : Fin 3) (ht : t∈Ioo (s/r) 1)
    (hg : ∀ᶠ v in 𝓝[>] t,W (r*t) i<W (r*v) i) :
    t∈((F.law ha).law i).μ.support := (F.ramp i).interior ht hg
end Roll

end PL01.Family.TwoQuery.Pattern
