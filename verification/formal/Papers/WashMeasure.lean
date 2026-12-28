import Papers.WashProxy
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}
variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {M : Rule E} {P : Ω → Rule E}

structure Joint (P : Ω → Rule E) : Prop where
  first : Measurable (fun a => (P a).first)
  follow : Measurable (fun z : Ω × Answer E => (P z.1).follow z.2)
  last : Measurable (fun z : Ω × Answer E × Answer E => (P z.1).last z.2)

structure Regular (M : Rule E) : Prop where
  follow : Measurable M.follow
  last : Measurable M.last
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma Joint.regular (h : Joint P) (a : Ω) : Regular (P a) :=
  ⟨h.follow.comp (measurable_const.prodMk measurable_id),
    h.last.comp (measurable_const.prodMk measurable_id)⟩

lemma proxy_meas (δ ε R : ℝ) (A X : E) : Measurable (proxy δ ε R A X) := by
  have hm : Measurable (fun U : E => mock δ ε R U (δ⁻¹ • X)) := by
    unfold mock guess g0 clamp positive across along ratio level
    fun_prop
  unfold proxy
  simp only [←act_inv]
  exact hm.comp (meas_act measurable_id.inv measurable_const)

lemma seen_meas (F : Smooth E) {T : Δ → Rot E} {x : Δ → E}
    (ht : Measurable T) (hx : Measurable x) :
    Measurable (fun a => seen F (x a) (T a)) := by
  have hm := meas_act ht hx
  simp only [seen,←act_inv]
  exact (F.cont_f.measurable.comp hm).prodMk (meas_act ht.inv (F.cont.measurable.comp hm))

lemma Joint.loss (F : Smooth E) (h : Joint P) :
    Measurable (Function.uncurry fun a T => (P a).trueLoss F T) := by
  have hu : Measurable (fun z : Ω × Rot E => seen F (P z.1).first z.2) :=
    seen_meas F measurable_snd (h.first.comp measurable_fst)
  have hv := h.follow.comp (measurable_fst.prodMk hu)
  have ht := seen_meas F (measurable_snd (α:=Ω) (β:=Rot E)) hv
  have hl := h.last.comp (measurable_fst.prodMk (hu.prodMk ht))
  exact ENNReal.measurable_ofReal.comp (F.cont_f.measurable.comp (meas_act measurable_snd hl))

lemma Regular.mock (h : Regular M) (F : Smooth E) (δ ε R : ℝ) (A : E) :
    Measurable (M.mockLoss F δ ε R A) := by
  have hu := proxy_meas δ ε R A M.first
  have ht := seen_meas F measurable_id (h.follow.comp hu)
  have hl := h.last.comp (hu.prodMk ht)
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.min (F.cont_f.measurable.comp (meas_act measurable_id hl)))

lemma Regular.loss (h : Regular M) (F : Smooth E) : Measurable (M.trueLoss F) := by
  have hu := seen_meas F (measurable_id (α:=Rot E)) (measurable_const (a:=M.first))
  have ht := seen_meas F measurable_id (h.follow.comp hu)
  have hl := h.last.comp (hu.prodMk ht)
  exact ENNReal.measurable_ofReal.comp (F.cont_f.measurable.comp (meas_act measurable_id hl))

end PL01.Family.Coin.Trails.Arc.Shield
