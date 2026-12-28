import Papers.RoofGrow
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

def Hard (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (N d : ℕ) (p r ν : ℝ) : Prop :=
  ∃ F : Smooth E, Coin.ConvexPL p F ∧ F.f 0=1 ∧
    ∀ A₀ : Alg E, Allowed A₀ N → ENNReal.ofReal r ≤
      (∫⁻ T,hitCost F A₀ N T ∂(Relative.OneQuery.Haar.avg E))+count (N+1)*allowance ν d

theorem Built.finish (B : Built E N N d ξ R ν q) (hk : 0<κ)
    (hr : 0<R) (hm : 2*(ξ+κ)+2*(N+2:ℝ) ≤ M) (hm' : M ≤ R)
    (hα : 0 ≤ α) (hαc : α ≤ 1) (hR : 8*M ≤ α*R) (hε : (1+α)^2*(ξ+κ) ≤ ε)
    (hd : N+d+2 ≤ finrank ℝ E) (hy : Radius κ q t y)
    (hs : (req κ y+ν*R)^2 ≤ 2*κ*q) (hn : 0<ν) (hl : r ≤ floorVal κ y-y*ν*(R+2)) :
    Hard E N d (1/(1+ε)) r ν := by
  obtain ⟨C,hP,hY,h0,hq,hst⟩ := B
  obtain ⟨hw,e,he,he'⟩ := space_for C hP hd
  have hξ := C.cell.pos
  obtain ⟨D,H⟩ := append C he he' hk hy.pos (by linarith only [hm,hm',hY,hy.length,hξ,hk])
  have h : ‖D.Y‖+(ξ+κ)+2 ≤ M := by linarith only [H.size,hY,hy.length,hm]
  have hu : r ≤ 1 := by
    have := hy.pos
    linarith only [hy.level,hl,show 0 ≤ y*ν*(R+2) by positivity]
  refine ⟨D.fn,D.convex_pl hr h hα hαc hR hε,(H.save hy.pos hn hq hs h0).1,?_⟩
  intro A₀ hA
  exact Often.integrate hu (H.last hy.pos hn hs hw hst hy.level hl hA)

end PL01.Family.Oracle.Ill.Roof
