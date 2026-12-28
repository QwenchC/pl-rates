import Papers.GentianDual
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Interp.Table.Example
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {k j : ℕ} {h b : ℝ} {d : Fin 3 → Site E} {Y : Fin 3 → ℕ → E}

namespace Dual

/-- A row summarizes nonnegative multipliers at all nodes along one path.
    The vector includes the multiplier at the tip. -/
structure Report where
  mass : V
  price : ℤ
  block : Form

def Report.passes (A : Report) (s : ℤ) (k : ℕ) (xs : List Segment) :=
  check s 0 xs && (A.mass.minus (future xs)).nonneg &&
  decide (xs.length=k ∧
    A.price=amount s k 0 xs+s*(k:ℤ)^4*(A.mass.minus (future xs)).total ∧ A.block=tally xs)

def Report.supports (A : Report) (s : ℤ) (k : ℕ) (d : Fin 3 → Site E) (i : Fin 3) :=
  (s:ℝ)*(k:ℝ)^4*A.mass.pay d (d i).y ≤ (A.price:ℝ)*(d i).rest+A.block.value d

omit [CompleteSpace E] in
lemma Report.sound {s : ℤ} {A : Report} {xs : List Segment}
    (H : Grid 1 0 d k (nodeTime k) Y)
    (hk : 0<k) (i : Fin 3) (hs : 0< s) (h : A.passes s k xs=true) :
    A.supports s k d i := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ht,hm⟩,hl,hp,hg⟩ := h
  have hb := total_bound H hk i hs (by simpa using hl : 0+xs.length=k) ht
  rw [H.tip] at hb
  have hv := V.node hm (H.test i 0 (Nat.zero_le _))
  rw [H.tip,(mesh hk).start,one_pow,one_mul] at hv
  have hn := mul_le_mul_of_nonneg_left hv (show 0≤(s:ℝ)*(k:ℝ)^4 by positivity)
  rw [supports,hp,hg,V.shift A.mass (future xs) d _ (d i).y,sub_self,inner_zero_right]
  push_cast
  linarith only [hb,hn]

def Report.certified (A : Report) (s : ℤ) (k : ℕ) :=
  ∃ xs,A.passes s k xs=true
end Dual

end PL01.Family.Interp.Table.Example
