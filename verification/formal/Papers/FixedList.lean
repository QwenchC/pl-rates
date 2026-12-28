import Papers.FixedLead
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

variable {N : ℕ} {G H M T S : ℕ → E}

variable {o : ℕ}

variable {s : ℕ}
variable {d : ℝ}

def included (F : Smooth E) (N k o i : ℕ) :=
  ∀ j<k, costly F N (table N o i (mark (N-i) (j+1)))

def grow (N : ℕ) (c : ℝ) :=
  c+4*reach N+√(2*charge N (tariff N*(1+c)))

lemma grow_le (N : ℕ) (c : ℝ) : c ≤ grow N c :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (reach_nn N)))
    (le_add_of_nonneg_right (sqrt_nonneg _))

structure Grid (δ r : ℝ) (k : ℕ) : Prop where
  pos : 0<r
  cap : r ≤ 1
  even : √δ ≤ r
  mesh : 1/2^k ≤ r

lemma tier (h : Grid δ r k) (hβ : β ∈ Icc (0:ℝ) 1) (N : ℕ) (hc : 0 ≤ c) :
    tariff N*(√δ+c*r^β) ∈ Icc (0:ℝ) (tariff N*(1+c)*r^β) := by
  have ht := tariff_nn N
  have hp := h.pos
  refine ⟨by positivity,?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht
  have hh : r ≤ r^β := by simpa using Real.rpow_le_rpow_of_exponent_ge hp h.cap hβ.2
  linarith only [h.even,hh]

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma amplifier (N i : ℕ) (hc : 0 ≤ c) (hX : ‖X‖ ≤ reach N) :
    4*‖X‖+√(2*charge (N-i) (tariff N*(1+c))) ≤ grow N c := by
  have hp := tariff_nn N
  have h : (25:ℝ)^(N-i) ≤ 25^N := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold grow charge
  apply add_le_add (by linarith only [hc,hX])
  gcongr


namespace Scene
variable (m : Scene F N δ)
include m

theorem propagate (h : Grid δ r k) (hβ : β ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (hi : 1 ≤ i) (ho : o ≤ i) (hn : i<N)
    (hs : ready F N o i (c*r^β)) (hp : near F N o i (c*r^β))
    (hh : included F N k o i) :
    close F N o i ≤ grow N c*r^(β*power (N-i)) := by
  have hv := h.pos
  have he := tariff_nn N
  have hx : ‖-bundle N o i (gp F N)‖ ≤ reach N := by rw [norm_neg];exact m.bundle_bound hn.le o
  have hu := probe_endpoint (n:=N-i) (x:=loc F N i) (D₀:=-bundle N o i (gp F N))
    m.supports hv h.cap hβ h.mesh (by positivity) (tier h hβ N hc)
    (fun j hj => ⟨_,_,_,_,_,_,_,_,_,_,m.probe hi ho hn (mark_range _ _)
      (by positivity) hs hp (hh j hj)⟩)
  rw [←sub_eq_add_neg] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (amplifier N i hc hx) (by positivity))

end Scene

end Coin.Fixed
end PL01.Family
