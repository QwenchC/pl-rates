import Papers.DuneSlide
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y z w r s u v h η θ ε δ γ α μ τ : ℝ}
  {X Y Z U T R P Q J H B L : ℝ*}

def Near (x : ℝ*) (r : ℝ) := Germ.Tendsto x (𝓝 r)
def Lim (x : ℝ*) := ∃ r,Near x r
abbrev st (x : ℝ*) := ArchimedeanClass.stdPart x
abbrev net : Filter ℕ := hyperfilter ℕ

lemma net_le : net≤atTop := by
  rw [←Nat.cofinite_eq_atTop]
  exact hyperfilter_le_cofinite

lemma near_seq {f : ℕ → ℝ} : Near (ofSeq f) x ↔ Tendsto f net (𝓝 x) := Iff.rfl
lemma at_net {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 x)) : Near (ofSeq f) x :=
  near_seq.mpr (h.mono_left net_le)

lemma const (x : ℝ) : Near (x:ℝ*) x := tendsto_const_nhds
lemma zero : Near 0 0 := const 0
lemma one : Near 1 1 := const 1
lemma two : Near 2 2 := const 2

namespace Near
lemma lim (h : Near X x) : Lim X := ⟨x,h⟩
lemma val (h : Near X x) : st X=x := Hyperreal.stdPart_of_tendsto h
lemma uniq (h : Near X x) (k : Near X y) : x=y := h.val.symm.trans k.val
lemma lt (h : Near X x) (k : Near Y y) (he : x<y) : X<Y := by
  obtain ⟨r,rfl⟩ := ofSeq_surjective X
  obtain ⟨s,rfl⟩ := ofSeq_surjective Y
  obtain ⟨t,ht,ht'⟩ := exists_between he
  exact ofSeq_lt_ofSeq.mpr (((near_seq.mp h).eventually (gt_mem_nhds ht)).and
    ((near_seq.mp k).eventually (lt_mem_nhds ht')) |>.mono (fun _ p => lt_trans p.1 p.2))
lemma le (h : Near X x) (k : Near Y y) (he : X≤Y) : x≤y :=
  le_of_not_gt (fun e => (k.lt h e).not_ge he)
lemma nn (h : Near X x) (he : 0≤X) : 0≤x := zero.le h he
lemma pos (h : Near X x) (he : 0<x) : 0<X := zero.lt h he
lemma add (h : Near X x) (k : Near Y y) : Near (X+Y) (x+y) := by
  obtain ⟨r,rfl⟩ := ofSeq_surjective X
  obtain ⟨s,rfl⟩ := ofSeq_surjective Y
  exact (near_seq.mp h).add (near_seq.mp k)
lemma sub (h : Near X x) (k : Near Y y) : Near (X-Y) (x-y) := by
  obtain ⟨r,rfl⟩ := ofSeq_surjective X
  obtain ⟨s,rfl⟩ := ofSeq_surjective Y
  exact (near_seq.mp h).sub (near_seq.mp k)
lemma mul (h : Near X x) (k : Near Y y) : Near (X*Y) (x*y) := by
  obtain ⟨r,rfl⟩ := ofSeq_surjective X
  obtain ⟨s,rfl⟩ := ofSeq_surjective Y
  exact (near_seq.mp h).mul (near_seq.mp k)
lemma div (h : Near X x) (k : Near Y y) (h₀ : y≠0) : Near (X/Y) (x/y) := by
  obtain ⟨r,rfl⟩ := ofSeq_surjective X
  obtain ⟨s,rfl⟩ := ofSeq_surjective Y
  exact (near_seq.mp h).div (near_seq.mp k) h₀
lemma neg (h : Near X x) : Near (-X) (-x) := by
  obtain ⟨r,rfl⟩ := ofSeq_surjective X
  exact (near_seq.mp h).neg
lemma pow (h : Near X x) (n : ℕ) : Near (X^n) (x^n) := by
  obtain ⟨r,rfl⟩ := ofSeq_surjective X
  exact (near_seq.mp h).pow n
lemma abs (h : Near X x) : Near |X| |x| := by
  obtain ⟨r,rfl⟩ := ofSeq_surjective X
  exact (near_seq.mp h).abs
end Near

end PL01.Family.Coin.Noise.OracleGame.Micro
