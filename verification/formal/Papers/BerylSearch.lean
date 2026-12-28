import Papers.BerylAbove
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}

def inspect (c e : ℚ) (p : ℚ × ℕ × ℕ) : Bool :=
  Probe.below c p.1 p.2.1 && Outer.above c (p.1+e) p.2.2

def decode (n : ℕ) : ℚ × ℕ × ℕ :=
  (Encodable.decode n).getD (0,0,0)
def passes (c e : ℚ) (n : ℕ) := inspect c e (decode n)

theorem termination (hp : 0<p) (hq : 0<q) : ∃ n,passes p q n=true := by
  have hc : 0<(p:ℝ) := by exact_mod_cast hp
  have he : 0<(q:ℝ) := by exact_mod_cast hq
  obtain ⟨t,hl,hu⟩ := exists_rat_btwn (sub_lt_self (H p) he)
  obtain ⟨i,hi⟩ := (Probe.below_iff hc).mpr hu
  obtain ⟨j,hj⟩ := (Outer.above_iff (q:=t+q) hc.le).mpr
    (by rw [Rat.cast_add];exact sub_lt_iff_lt_add.mp hl)
  refine ⟨Encodable.encode (t,i,j),?_⟩
  simp only [passes,decode,Encodable.encodek,Option.getD_some,inspect,hi,hj,Bool.and_self]

def enclose (p q : ℚ) (hp : 0<p) (hq : 0<q) : ℚ :=
  (decode (Nat.find (termination hp hq))).1

set_option maxHeartbeats 1500000 in
lemma confirmed (hp : 0<p) (i : ℕ) (h : passes p q i=true) :
    ((decode i).1:ℝ)<H p ∧ H p<(decode i).1+(q:ℝ) := by
  have hc : 0<(p:ℝ) := by exact_mod_cast hp
  unfold passes inspect at h
  rw [Bool.and_eq_true] at h
  have h₁ := h.1
  have h₂ := h.2
  have hh := (Outer.above_iff (q:=(decode i).1+q) hc.le).mp ⟨(decode i).2.2,h₂⟩
  rw [Rat.cast_add] at hh
  exact ⟨(Probe.below_iff (q:=(decode i).1) hc).mp ⟨(decode i).2.1,h₁⟩,hh⟩

theorem enclosure (hp : 0<p) (hq : 0<q) :
    (enclose p q hp hq:ℝ)<H p ∧ H p<enclose p q hp hq+(q:ℝ) :=
  confirmed hp _ (Nat.find_spec (termination hp hq))

def eval (p q : ℚ) : ℚ := if h : 0<p ∧ 0<q then enclose p q h.1 h.2 else 0

lemma eval_bounds (hp : 0<p) (hq : 0<q) : (eval p q:ℝ)<H p ∧ H p<eval p q+(q:ℝ) := by
  rw [eval,dite_eq_left (And.intro hp hq)]
  exact enclosure hp hq

end PL01.Family.Coin.Noise.Compute
