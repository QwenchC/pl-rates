import Papers.RoofRadius
import Papers.RoofLimits
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
open MeasureTheory
open scoped ENNReal
variable {T : Rot E} {G F : Smooth E} {A₀ : Alg E} {N : ℕ}

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {U : Ω → Alg E}

def Built (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (N k d : ℕ) (ξ R ν q : ℝ) : Prop :=
  ∃ C : Chamber E ξ R, finrank ℝ C.P ≤ k ∧ ‖C.Y‖ ≤ ξ+2*k ∧
    C.fn.f 0=1 ∧ q ≤ (C.opt 0).2 ∧ Stable C N k d ν q

omit [MeasurableSpace E] [BorelSpace E] in
lemma space_for (C : Chamber E ξ R) (hr : finrank ℝ C.P ≤ k) (hd : k+d+2 ≤ finrank ℝ E) :
    d+2 ≤ finrank ℝ C.Pᗮ ∧ ∃ e ∈ C.Pᗮ, ‖e‖=1 := by
  have h := C.P.finrank_add_finrank_orthogonal
  obtain ⟨e,hn,he⟩ := fresh C.P (by omega)
  exact ⟨by omega,e,(C.P.mem_orthogonal' _).mpr he,hn⟩

theorem first (hk : 0<κ) (hq : q<share κ) (hr : κ+2 ≤ R) (N : ℕ) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d : ℕ),
      d+2 ≤ finrank ℝ E → Built E N 1 d κ R ν q := by
  obtain ⟨y,hy,ha,hb,ht,hf⟩ := start_y hk
  have hh : q < threshold κ y := ht.symm ▸ hq
  have hu := (share_lt hk).le
  filter_upwards [height_room hy hh R] with ν h
  intro E _ _ _ _ _ d hd
  let C := start E (R:=R) (by linarith)
  have hP : finrank ℝ C.P ≤ 0 := by change finrank ℝ (⊥ : Submodule ℝ E) ≤ 0;rw [finrank_bot]
  obtain ⟨hw,e,he,hn⟩ := space_for C hP (d:=d) (by simpa using hd)
  obtain ⟨D,H⟩ := append C he hn hk hy (by simpa [C,start] using hb.trans hr)
  have hor := H.origin rfl hy (ha.trans (hb.trans hr)) (ht.le.trans hu)
  suffices Built E N 1 d (0+κ) R ν q by rwa [zero_add] at this
  refine ⟨D,H.rank.trans (by omega),?_,hor.1.trans hf,hh.le.trans hor.2.ge,?_⟩
  · simpa [C,start] using H.size.trans (add_le_add le_rfl hb)
  exact H.advance hy h.1 (Nat.zero_le _) (by simp) hw (Stable.init (q:=1) C)
    (ht.le.trans hu) h.2.1 h.2.2.1 h.2.2.2 (hq.le.trans hu)

end PL01.Family.Oracle.Ill.Roof
