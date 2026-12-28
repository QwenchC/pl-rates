import Papers.Billing
/-! Paper III. Signed-slack master equality and its consequences.
Each path needs a speed bound and its correct endpoint. Feasibility is separate. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}


structure Travel (a : ℝ) (s : Site E) (X : ℝ → E) : Prop where
  nn : 0 ≤ s.rest
  tip : X 1 = s.y
  speed : Speed (s.radius a) X

def charge (P : Law a) (g : Data E) (i : Fin 3) (X : ℝ → E) :=
  P.walls g (g i).rest X + ∫ t, P.rest g (g i).rest X t ∂timeMeasure

variable {X Y : ℝ → E} {i : Fin 3}

omit [CompleteSpace E] in
lemma travel_bill (P : Law a) (g : Data E) (h : Travel a (g i) X) :
    P.bill g (g i).rest (g i).y = -charge P g i X := by
  rw [← h.tip,P.statement g h.speed,charge]
  ring

omit [CompleteSpace E] in
lemma travel_lower (P : Law a) (ha : 0<a) (h : Travel a (g i) X) (σ : Fin 3 → ℝ)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, σ j ≤ Gauge.slack g (g i).rest X j t) :
    (∑ j, P.U j * σ j) ≤ charge P g i X :=
  (P.margin g σ hl h.speed).trans (le_add_of_nonneg_right
    (integral_nonneg_of_ae (P.rest_pos g h.speed ha (Site.height ha h.nn))))

omit [CompleteSpace E] in
theorem Certificate.master (H : Certificate P T Q d β δ)
    (h : Probes g d β δ Δ (η+Δ*P.U 2)) (hx : Travel a (g 0) X) (hy : Travel a (g 1) Y) :
    (g 2).val-Q*(g 0).val+changeTerm P T g Δ η = -charge P g 0 X - charge T g 1 Y := by
  rw [← H.corrected h,sumBill,travel_bill P g hx,travel_bill T g hy,sub_eq_add_neg]

omit [CompleteSpace E] in
theorem Certificate.margins (H : Certificate P T Q d β δ) (ha : 0<a)
    (h : Probes g d β δ Δ (η+Δ*P.U 2)) (hx : Travel a (g 0) X) (hy : Travel a (g 1) Y)
    (σ τ : Fin 3 → ℝ)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, σ j ≤ Gauge.slack g (g 0).rest X j t)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, τ j ≤ Gauge.slack g (g 1).rest Y j t) :
    (g 2).val-Q*(g 0).val+changeTerm P T g Δ η +
      (∑ j,P.U j * σ j) + (∑ j,T.U j * τ j) ≤ 0 := by
  rw [H.master h hx hy]
  linarith only [travel_lower P ha hx σ hl,travel_lower T ha hy τ hr]

omit [CompleteSpace E] in
theorem Certificate.bound (H : Certificate P T Q d β δ) (ha : 0<a)
    (h : Probes g d β δ Δ (η+Δ*P.U 2)) {Z : Fin 3 → ℝ → E} (hw : Walks a 0 g Z) :
    (g 2).val-Q*(g 0).val+changeTerm P T g Δ η ≤ 0 := by
  rw [← H.corrected h,sumBill,← hw.tip,← hw.tip 1]
  exact add_nonpos (P.path g ⟨Site.radius_nn _ _,hw.travel 0⟩ ha
    (Site.height ha (hw.nn 0)) (hw.test 0))
    (T.path g ⟨Site.radius_nn _ _,hw.travel 1⟩ ha (Site.height ha (hw.nn 1)) (hw.test 1))

omit [CompleteSpace E] in
theorem Certificate.tangent (H : Certificate P T Q d β δ) (ha : 0<a)
    (h : Probes g d β δ Δ η) (hx : Travel a (g 0) X) (hy : Travel a (g 1) Y)
    (hq : (g 2).val=Q*(g 0).val) (hg : ‖(g 0).g‖=1)
    (ho : ⟪(g 0).g,(g 2).g⟫=0)
    (σ τ : Fin 3 → ℝ) (hs : σ 0=0) (ht : τ 1=0)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, σ j ≤ Gauge.slack g (g 0).rest X j t)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, τ j ≤ Gauge.slack g (g 1).rest Y j t) :
    Δ*(P.U 1*⟪(g 0).g,(g 1).g⟫-T.U 0)+P.U 1*σ 1+P.U 2*σ 2+
      T.U 0*τ 0+T.U 2*τ 2 ≤ 0 := by
  have hh := H.original h
  rw [sumBill,travel_bill P g hx,travel_bill T g hy,hq,changeTerm,hg,ho] at hh
  have h1 := travel_lower P ha hx σ hl
  have h2 := travel_lower T ha hy τ hr
  rw [Fin.sum_univ_three,hs] at h1
  rw [Fin.sum_univ_three,ht] at h2
  linarith only [hh,h1,h2]

end TwoQuery.Dual
end PL01.Family
