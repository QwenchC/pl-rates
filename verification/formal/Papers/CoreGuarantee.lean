import Papers.CoreOrder
import Papers.CoreInitial
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

namespace Core
open Finset
variable {N m : ℕ} {G H T : ℕ → E} {M D' : Table} {w h : ℕ → ℝ} {σ s v : ℝ}

def expansion (N k : ℕ) (δ : ℝ) :=
  1-2*weight N^2*δ^2+4*weight N^2*widthB N k*δ^3

lemma normal (hn : 0<N) (hk : k≤N) (hb : 0<b) (hd : 0<δ) (hu : δ*b ≤ 1)
    {x : Shape N} (hm : Match N k b δ x) (hx : Fits x) (ht : taxes N b δ (damp x) ≤ 1)
    (hF : Model (δ^2) F) (h0 : F.f 0=1) :
    output F (absolute (serve x)) N ≤ 1-δ^2*(2*weight N^2-δ*price N k b δ x) := by
  have h := objective hn hk hb hd hu hm hx ht (prepare hd rfl hF h0)
  rw [price_eq hn hm hx,scaled_f,smul_zero,h0,scaled_out,←sub_div] at h
  linarith only [(le_div_iff₀ (sq_pos_of_pos hd)).mp h]

theorem tables (hn : 2≤N) (hk : k<N) :
    ∃ (C : ℝ) (d : ℝ → Table), 0<C ∧ d 0=paired (wt N) ∧
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] (F : Smooth E), Model (δ^2) F → F.f 0=1 →
      output F (absolute (d δ)) N ≤ expansion N k δ+C*δ^4 := by
  obtain ⟨y,h⟩ := path N k (widthB N k)
  obtain ⟨C,hc,hp⟩ := h.price_bound
  have ht : ∀ᶠ δ in 𝓝 (0:ℝ), δ*widthB N k ≤ 1 :=
    ((show Continuous (fun δ : ℝ => δ*widthB N k) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp))).mono fun _ l => l.le
  refine ⟨C,fun δ => serve (y δ),hc,by simp [h.zero],?_⟩
  filter_upwards [hp,self_mem_nhdsWithin,h.solve.filter_mono nhdsWithin_le_nhds,
    h.fits.filter_mono nhdsWithin_le_nhds,h.room.filter_mono nhdsWithin_le_nhds,
    ht.filter_mono nhdsWithin_le_nhds] with δ hs hd hm hx ht' hu
  intro E _ _ _ F hF h0
  have hδ := mem_Ioi.mp hd
  apply (normal (by omega) hk.le (bpos hn k) hδ hu hm hx ht' hF h0).trans
  rw [initial_price hn hk] at hs
  unfold expansion
  linarith only [mul_le_mul_of_nonneg_left hs (pow_nonneg hδ.le 3)]

end Core

end Coin.Fixed
end PL01.Family
