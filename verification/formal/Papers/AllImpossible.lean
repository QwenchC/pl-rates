import Papers.SampleCost
import Papers.OneOmission
/-! Weighted sums over the entire list force a contradiction in every Hilbert host. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}
open Ladder (long lat)
namespace Layout
variable (L : Layout a m) (B : Axes E)
namespace Sampled
variable {L : Layout a m} {B : Axes E} {V : ℕ → E} (S : L.Sampled B n ε h V)
include S


lemma cumulative (hd : ∀ i, i<n → 0<L.denom n i h) (hi : i ≤ n) :
    i*⟪B.e,V i⟫+h*L.loadY n i h*⟪B.f,V i⟫ ≤ h^3*L.loadX n ε i h := by
  induction i with
  | zero => simp [loadY,loadX]
  | succ i ih =>
    have hh : i<n := hi
    have hx := S.velocity hh (L.loadY n (i+1) h)
    have hw := S.use_wall hh (hd i hh)
    have he : L.loadY n (i+1) h=L.loadY n i h+L.side n i h := by rw [loadY]
    rw [loadX]
    push_cast
    linarith only [ih hh.le,hx,hw,congrArg (fun t => h*t*⟪B.f,V i⟫) he]

lemma restriction (hd : ∀ i, i<n → 0<L.denom n i h) :
    n*(long L.b n+ε)+L.loadY n n h*lat L.b n ≤ L.loadX n ε n h := by
  have ht := S.cumulative hd le_rfl
  rw [S.last,B.first,B.second] at ht
  apply le_of_mul_le_mul_left _ (pow_pos S.hp 3)
  linarith only [ht]

end Sampled

theorem impossible (K : ℝ) (hn : 0<n) (he : 0<ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ H : Host E, ¬∃ F : Smooth H.V,
      Realizes F (a/(1+a)) (-m/(1-m)) (range (H.post ∘ L.data B n ε K h)) := by
  have hd := eventually_cells n fun i _ => L.den_pos n i
  filter_upwards [hd,L.shortage hn he,self_mem_nhdsWithin] with h hh hx hp H
  rintro ⟨F,hf⟩
  rw [L.send_data] at hf
  obtain ⟨V,hv⟩ := L.sample _ (show 0<h from hp) hf
  exact hx.not_ge (hv.restriction hh)

end Layout

end PL01.Family.Interp.PlaneTest
