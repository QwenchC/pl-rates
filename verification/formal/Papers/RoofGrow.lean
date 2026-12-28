import Papers.RoofChain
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

theorem Built.grow (B : Built E N k d ξ R ν q) (hk : 0<κ) (kt : k≤N)
    (hr : ξ+κ+2*(k+1:ℝ) ≤ R) (hd : k+d+2 ≤ finrank ℝ E)
    (hy : Radius κ q t y) (ht : t<q) (hs : (req κ y+ν*R)^2 ≤ 2*κ*q)
    (hh : 0<ν ∧ ν≤1/2 ∧ 2*ν*R ≤ y ∧ r ≤ threshold κ y-y*(2*ν*R)) :
    Built E N (k+1) d (ξ+κ) R ν r := by
  obtain ⟨C,hP,hY,h0,hq,hst⟩ := B
  obtain ⟨hw,e,he,hn⟩ := space_for C hP hd
  have hu := hq.trans (C.bounds (C.mem _)).2
  have hR := C.fit
  have hl : r ≤ q := by
    have := (norm_nonneg _).trans hR
    have := hh.1
    have := hy.pos
    linarith only [hh.2.2.2,hy.cut,ht,show 0≤y*(2*ν*R) by positivity]
  obtain ⟨D,H⟩ := append C he hn hk hy.pos (by linarith only [hr,hY,hy.length])
  have h := H.save hy.pos hh.1 hq hs h0
  refine ⟨D,H.rank.trans (by omega),?_,h.1,hl.trans h.2,?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    linarith only [H.size,hY,hy.length]
  exact H.advance hy.pos hh.1 kt (fun _ => hs) hw hst
    (hy.cut.trans (ht.le.trans hu)) hh.2.1 hh.2.2.1 hh.2.2.2 hl

def stageCap (a b : ℝ) (n : ℕ) := (share b^2)^n*share a

lemma cap_le (ha : 0<a) (hb : 0<b) (n : ℕ) : stageCap a b n ≤ 1 :=
  (mul_le_of_le_one_left (share_pos ha).le
    (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (share_pos hb).le (share_lt hb).le))).trans (share_lt ha).le

end PL01.Family.Oracle.Ill.Roof
