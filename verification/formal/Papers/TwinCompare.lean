import Papers.TwinChange
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

variable {ι : Type*} {L : Filter ι} {X : ι → RunSpace N} {h : ι → ℝ}

namespace Approach
variable (I : Approach L X h Z a b)
include I

lemma frozen (K : Germ N k) (hi : i<N) (T : Device N i) (p : Ix N) (η : ℝ) :
    Tendsto (fun j => cap T (0,(data K i p η (X j)).2)) L (𝓝 (√2*widthB N i)) := by
  have he := ((cap_strict K.hn T).cont.tendsto.comp
    ((tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds (I.panel_lim K p η i)))
  rw [device_zero K.hn hi T] at he
  exact he

lemma low_square (K : Germ N k) (T : Device N i) (p : Ix N) (η : ℝ) :
    ∀ᶠ j in L,cap T (0,(data K i p η (X j)).2)^2=
      2*dotV (weightsAt (data K i p η (X j)).2.1) (data K i p η (X j)).2.2/
        Saddle.mass (data K i p η (X j)).2.1 := by
  filter_upwards [(I.panel_lim K p η i).eventually (cold_square K.hn T)] with j h
  exact (h (data_clean _ _ _ _ _)).1

lemma mass_lim (K : Germ N k) (p : Ix N) (η : ℝ) (i : ℕ) :
    Tendsto (fun j => Saddle.mass (data K i p η (X j)).2.1) L (𝓝 (1/2)) := by
  have hn : 0<N := by have := K.hn;omega
  rw [←mass_seed hn]
  exact (mass_at hn).continuousAt.tendsto.comp (I.matrix_limit K p η i)

lemma cost_diff (D : EvenPair p i) (K : Couple N p.val) (S : Device N i) (η : ℝ) :
    ∀ᶠ j in L,
    (cap S (0,(data K.toGerm i p η (X j)).2)^2-
      cap K.test (0,(data K.toGerm p.val p η (X j)).2)^2) =
       -2*difference p (data K.toGerm p.val p η (X j)).2.1
        (perturb (K.block (X j).1.1) (adjust p η (X j).2) (X j).1.2)/
          Saddle.mass (data K.toGerm p.val p η (X j)).2.1 := by
  have hr := (regular_diag (share_pos K.npos) Finset.univ).event
    (Q:=id) (r:=ω) (x₀:=seed N) contDiffAt_id
  have hm := (I.matrix_limit K.toGerm p η p.val).eventually hr
  filter_upwards [I.low_square K.toGerm S p η,I.low_square K.toGerm K.test p η,hm] with j hl hu h
  let M := (data K.toGerm p.val p η (X j)).2.1
  let P := perturb (K.block (X j).1.1) (adjust p η (X j).2) (X j).1.2
  have hs : symm M := (data_clean _ _ _ _ _).1
  rw [hl,hu]
  change 2*weightedGap i P M/Saddle.mass M-2*weightedGap p.val P M/Saddle.mass M=
    -2*difference p M P/Saddle.mass M
  rw [←difference_eq D.pred hs h P]
  ring
end Approach

end PL01.Family.Coin.Fixed.Core.Star
