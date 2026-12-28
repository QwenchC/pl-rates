import Papers.Ordinary
import Papers.TraceBalanced
/-! Full-measure first-order data, including level-set differentiation. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
namespace Trace
variable (H : Trace P δ)

def n (c : E) (s : ℝ) := P.l • H.Y s+c
def Z (c : E) (s : ℝ) := ⟪H.n c s,H.U s⟫-P.a*H.τ s*H.R s
def wt (s : ℝ) (i : ι) := deriv (H.β i) s
def σ (s : ℝ) := ∑ i,H.wt s i
def ρ (s : ℝ) := deriv H.τ s

structure Jet (s : ℝ) : Prop where
  h : s ∈ H.J
  tau : HasDerivAt H.τ (H.ρ s) s
  pos : HasDerivAt H.Y (deriv H.Y s) s
  price : HasDerivAt H.U (deriv H.U s) s
  profit : HasDerivAt H.W (deriv H.W s) s
  mass : ∀ i, HasDerivAt (H.β i) (H.wt s i) s
  level : ∀ i, H.Z (P.c i) s=0 → ∀ d, HasDerivAt (H.Z (P.c i)) d s → d=0

lemma open_mem (hs : s ∈ H.J) : H.I ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2

lemma jets [FiniteDimensional ℝ E] : ∀ᵐ s : ℝ, s ∈ H.J → H.Jet s := by
  have hm := ae_all_iff.mpr fun i => (H.lm i).ae_differentiableWithinAt_of_mem_real
  have hz := ae_all_iff.mpr fun i => ae_level (H.Z (P.c i))
  filter_upwards [H.ltau.ae_differentiableWithinAt_of_mem_real,
    H.ly.ae_differentiableWithinAt_of_mem_real,H.lu.ae_differentiableWithinAt_of_mem_real,
    H.lw.ae_differentiableWithinAt_of_mem_real,hm,hz] with s ht hy hu hw hb hz' hs
  have hn := H.open_mem hs
  have he := H.incl hs
  exact ⟨hs,((ht he).differentiableAt hn).hasDerivAt,((hy he).differentiableAt hn).hasDerivAt,
    ((hu he).differentiableAt hn).hasDerivAt,((hw he).differentiableAt hn).hasDerivAt,
    fun i => ((hb i he).differentiableAt hn).hasDerivAt,hz'⟩

namespace Jet
variable {H : Trace P δ} (J : H.Jet s)
include J
lemma mem : s ∈ H.I := H.incl J.h
lemma next : ∀ᶠ t in 𝓝[>] s, t ∈ H.I ∧ s<t := by
  filter_upwards [Ioo_mem_nhdsGT J.h.2] with t ht
  exact ⟨⟨J.h.1.le.trans ht.1.le,ht.2.le⟩,ht.1⟩

lemma rho_nn : 0 ≤ H.ρ s := by
  apply slope_sign (hasDerivAt_const s (H.τ s)) J.tau rfl
  exact J.next.mono fun _ he => H.increasing J.mem he.1 he.2.le
lemma nn (i : ι) : 0 ≤ H.wt s i := by
  apply slope_sign (hasDerivAt_const s (H.β i s)) (J.mass i) rfl
  exact J.next.mono fun _ he => H.rises i J.mem he.1 he.2.le
lemma sum_nn : 0 ≤ H.σ s := Finset.sum_nonneg fun i _ => J.nn i
lemma total : HasDerivAt H.B (H.σ s) s :=
  HasDerivAt.fun_sum (A:=H.β) (A':=H.wt s) fun i _ => J.mass i
lemma split : H.ρ s+H.σ s=1 := by
  have ht := J.tau.add J.total
  have he : (H.τ+H.B) =ᶠ[𝓝 s] id :=
    (eventually_mem_set.mpr (H.open_mem J.h)).mono fun _ h => H.pay h
  exact ht.unique ((hasDerivAt_id s).congr_of_eventuallyEq he)

end Jet

end Trace

end PL01.Family.Interp.Billiard
