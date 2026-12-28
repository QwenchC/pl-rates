import Papers.KerriaCases
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : Split E} {p ℓ β r : ℝ} {x y z : E}

namespace Transfer.Frame
variable {L : Frame p ℓ} {t z : ℝ}

/-- The unbounded coordinate from §2, expressed via the bounded chart. -/
def coordinate (L : Frame p ℓ) (t x : ℝ) := √(L.mark t x/(1-L.mark t x))
def pivot (p ℓ : ℝ) := √((p-ℓ)/(1-p))

lemma unsquash {u : ℝ} (hu : 0≤u) : squash u/(1-squash u)=u := by
  have hp : 0<1+u := by positivity
  rw [squash,show 1-u/(1+u)=1/(1+u) by field_simp;ring]
  field_simp

namespace Join
variable (J : L.Join t)
include J

lemma band {x : ℝ} (h : x∈Ico (L.rβ 0) (cut ℓ)) :
    L.mark t x∈Ico (0:ℝ) 1 := by
  have ht := J.lower.1.2.le
  have hx := Ico_subset_Icc_self h
  exact ⟨J.mark_before.ge.trans (J.strict.monotoneOn (left_mem_Icc.mpr ht) hx h.1),
    (J.strict hx (right_mem_Icc.mpr ht) h.2).trans_eq J.mark_after⟩

lemma coordinate_strict : StrictMonoOn (L.coordinate t) (Ico (L.rβ 0) (cut ℓ)) := by
  intro x hx y hy h
  obtain ⟨h₀,h₁⟩ := J.band hx
  have h₂ := (J.band hy).2
  have he := J.strict (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy) h
  apply Real.sqrt_lt_sqrt (div_nonneg h₀ (sub_nonneg.mpr h₁.le))
  rw [div_lt_div_iff₀ (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  linarith

lemma coordinate_ct : ContinuousOn (L.coordinate t) (Ico (L.rβ 0) (cut ℓ)) := by
  have hv := J.cM.mono Ico_subset_Icc_self
  exact (hv.div (continuousOn_const.sub hv) (fun _ h => (sub_pos.mpr (J.band h).2).ne')).sqrt

lemma coordinate_zero : L.coordinate t (L.rβ 0)=0 := by
  simp [coordinate,J.mark_before]

lemma coordinate_end : Tendsto (L.coordinate t) (𝓝[<] (cut ℓ)) atTop := by
  apply tendsto_atTop.2
  intro b
  let u := (|b|+1)^2
  have hu : 0≤u := sq_nonneg _
  have h₁ : squash u<1 := (div_lt_one (by positivity : 0<1+u)).mpr (by linarith)
  have ht : squash u∈Icc (L.mark t (L.rβ 0)) (L.mark t (cut ℓ)) := by
    rw [J.mark_before,J.mark_after]
    exact ⟨div_nonneg hu (by positivity),h₁.le⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc J.lower.1.2.le J.cM ht
  have hl := hx.2.lt_of_ne (by intro e;rw [e,J.mark_after] at he;exact h₁.ne' he)
  have hb : b≤L.coordinate t x := by
    rw [coordinate,he,unsquash hu,show u=(|b|+1)^2 from rfl,Real.sqrt_sq (by positivity)]
    linarith [le_abs_self b]
  filter_upwards [Ioo_mem_nhdsLT hl] with y hy
  exact hb.trans (J.coordinate_strict ⟨hx.1,hl⟩ ⟨hx.1.trans hy.1.le,hy.2⟩ hy.1).le

lemma coordinate_radial (h : z∈Icc (0:ℝ) t) :
    L.coordinate t (L.rβ z)=z/pivot p ℓ := by
  have ha := sub_pos.mpr L.hu
  have hb := sub_pos.mpr L.gap
  rw [coordinate,J.mr h,unsquash (L.yr_nn _),yR,pivot,
    show z^2*(1-p)/(p-ℓ)=z^2/((p-ℓ)/(1-p)) by field_simp,
    Real.sqrt_div (sq_nonneg _),Real.sqrt_sq h.1]

lemma coordinate_straight (h : z∈Ioc (0:ℝ) t) :
    L.coordinate t (L.sβ z)=L.o z/(z*pivot p ℓ) := by
  have ha := sub_pos.mpr L.hu
  have hb := sub_pos.mpr L.gap
  have hz := h.1
  rw [coordinate,J.ms h,unsquash (L.ys_pos hz).le,yS,pivot,
    show L.o z^2*(1-p)/(z^2*(p-ℓ))=L.o z^2/(z^2*((p-ℓ)/(1-p))) by field_simp,
    Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (Spot.o_pos L _).le,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hz.le]
end Join
end Transfer.Frame

end PL01.Family.PG
