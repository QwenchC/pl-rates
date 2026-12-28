import Papers.FiniteFrame
/-! Paper III. Obtaining a uniform L¹ estimate from the span of the actual curve on the
support of the contact measure. A possible endpoint atom is included separately. -/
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

namespace Coin
variable {Z Z' : Fin 3 → ℝ → E} {i j : Fin 3} {u : ℝ}


variable {f : Data E} {ζ : ℝ}

variable {V : ℝ}

def vertex (P : Law a) (d : ℝ) : Triple := ![atom P 1 1*d,atom P 1 1,0]
def unit0 : Triple := ![1,0,0]
def visible (P T : Law a) (d V : ℝ) : Submodule ℝ Triple :=
  Submodule.span ℝ (insert (vertex P d) ((T.ψ) '' (Ioo V 1 ∩ (T.law 1).μ.support)))

def pairing (c : Triple) : Triple →ₗ[ℝ] ℝ where
  toFun v := ∑ j,v j*c j
  map_add' _ _ := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum,mul_assoc]

lemma support_zero {μ : Measure ℝ} {h : ℝ → ℝ} (hz : ∀ᵐ t ∂μ, h t=0)
    {x : ℝ} (hs : x ∈ μ.support) (hc : ContinuousAt h x) : h x=0 := by
  by_contra he
  have hm : {t | h t ≠ 0} ∈ 𝓝 x := hc (isOpen_ne.mem_nhds he)
  exact ((Measure.mem_support_iff_forall _).mp hs _ hm).ne' (ae_iff.mp hz)

lemma visible_separates (hc : ContinuousOn T.ψ (Icc V 1))
    (h : unit0 ∈ visible P T d V) : Separates P T d := by
  intro c hz he
  have h1 : visible P T d V ≤ LinearMap.ker (pairing c) := by
    apply Submodule.span_le.mpr
    intro x hx
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    rcases hx with rfl|⟨u,hu,rfl⟩
    · simp [pairing,vertex,Fin.sum_univ_three]
      linarith only [he]
    have hi := hc.continuousAt (Icc_mem_nhds hu.1.1 hu.1.2)
    exact support_zero (h:=fun x => pairing c (T.ψ x)) hz hu.2
      ((pairing c).continuous_of_finiteDimensional.continuousAt.comp hi)
  have he' : pairing c unit0=0 := LinearMap.mem_ker.mp (h1 h)
  simpa [pairing,unit0,Fin.sum_univ_three] using he'

lemma ψ_cont (T : Law a) (ha : 0<a) (hV : V ∈ Ico (0:ℝ) 1)
    (hb : 0<b) (hw : ∀ t ∈ Ioc V 1,b ≤ T.ω t) : ContinuousOn T.ψ (Icc V 1) := by
  apply continuousOn_pi.mpr
  intro i
  have hi : IntegrableOn (T.coefficient i) (uIcc V 1) := by
    rw [uIcc_of_le hV.2.le,integrableOn_Icc_iff_integrableOn_Ioc]
    exact T.coef_int ha hV.1 hb hw i
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hV.2.le] at hc
  exact hc.congr fun t ht => (intervalIntegral.integral_of_le ht.2).symm

theorem profile (ha : 0<a) (hV : V ∈ Ico (0:ℝ) 1)
    (hb : 0<b) (hw : ∀ t ∈ Ioc V 1,b ≤ T.ω t)
    (hs : ∀ᵐ t ∂(T.law 1).μ,t ∈ Icc V 1)
    (h0 : 0 < atom T 0 V) (h2 : 0 < T.ψ V 2) (h : unit0 ∈ visible P T d V) :
    Nonempty (Profile P T d) := by
  have hc := ψ_cont T ha hV hb hw
  have hi (c : Triple) : Integrable (observed T c) (T.law 1).μ := by
    have hk := ((pairing c).continuous_of_finiteDimensional.comp_continuousOn hc).integrableOn_Icc
      (μ := (T.law 1).μ)
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hk
    exact hk
  obtain ⟨C,hC,hf⟩ := finite_frame P T d hi (visible_separates hc h)
  exact ⟨⟨V,hV,b,hb,hw,hs,h0,h2,C,hC,hf⟩⟩

end Coin
end TwoQuery.Dual
end PL01.Family
