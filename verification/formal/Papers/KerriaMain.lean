import Papers.KerriaSchedules
import Papers.KerriaSlope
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

/-- Attainment for all horizons using a single finite-valued regularizer.
    In the interior it suffices to use a plane, elsewhere a line suffices. -/
def Realized (p ℓ β a : ℝ) := Outer.Exact p ℓ β a ∨ Transfer.Attained p ℓ β a

namespace Transfer.Frame.Join
variable {L : Frame p ℓ} {t : ℝ} (J : L.Join t)
include J
lemma coordinate_best (hx : β∈Ioo (L.rβ 0) (cut ℓ)) :
    L.coordinate t β=1 ↔ L.mark t β=1/2 := by
  have hh := J.band (Ioo_subset_Ico_self hx)
  have hd := sub_pos.mpr hh.2
  rw [coordinate]
  constructor
  · intro h
    have he := Real.sq_sqrt (div_nonneg hh.1 hd.le)
    rw [h,one_pow,eq_div_iff hd.ne'] at he
    linarith
  intro h
  rw [h];norm_num

lemma unique_peak : ∃! b,b∈Ioo (L.rβ 0) (cut ℓ) ∧ L.coordinate t b=1 := by
  obtain ⟨b,⟨hb,he⟩,h⟩ := J.crest
  exact ⟨b,⟨hb,(J.coordinate_best hb).mpr he⟩,
    fun _ hv => h _ ⟨hv.1,(J.coordinate_best hv.1).mp hv.2⟩⟩

theorem at_peak (hx : β∈Ioo (L.rβ 0) (cut ℓ)) (he : L.coordinate t β=1)
    (hy : 0<r) (hne : r≠β) (N : ℕ) (hn : 0<N) :
    sSup (Outer.ratios p ℓ β N)< sSup (Outer.ratios p ℓ r N) := by
  have hb := (show (0:ℝ)<1/2 by norm_num).trans (L.radial_zero.1.trans hx.1)
  rw [(J.sharp_all hb N).csSup_eq,(J.sharp_all hy N).csSup_eq]
  exact J.best hx ((J.coordinate_best hx).mp he) hy hne hn

lemma witness (hb : 0<β) : Realized p ℓ β (L.amp t β) := by
  by_cases h : β∈Ioo (L.rβ 0) (cut ℓ)
  · exact .inr (J.middle_lower h)
  exact .inl (J.exact_ends hb h)
end Transfer.Frame.Join

theorem middle_theorem (D : Transfer.Domain p ℓ) :
    ∃ (L : Transfer.Frame p ℓ) (t : ℝ), L.Join t ∧
      (∃! b,b∈Ioo (floorStep ℓ) (cut ℓ) ∧ test p ℓ b=0) ∧
      (L.rβ 0∈Ioo (floorStep ℓ) (cut ℓ) ∧ test p ℓ (L.rβ 0)=0) ∧
      ∀ β : ℝ,0<β → Realized p ℓ β (L.amp t β) ∧
        (β≤L.rβ 0 → L.amp t β=(1-β)/β) ∧
        (cut ℓ≤β → L.amp t β=(β-ℓ)/(β-ℓ+p)) ∧
        ∀ n : ℕ, IsGreatest (Outer.ratios p ℓ β n) (L.amp t β^(2*n)) := by
  obtain ⟨L,t,J,he⟩ := D.sharp_all
  exact ⟨L,t,J,lower_threshold D.hp D.hu D.gap,J.lower,fun _ h =>
    ⟨J.witness h,Transfer.Frame.Join.a_first L t,J.a_last,he _ h⟩⟩

end PL01.Family.PG
