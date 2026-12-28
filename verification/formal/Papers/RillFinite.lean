import Papers.RillFailure
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Failure
variable (F : Failure)
def nu := ofSeq F.ε
def t₀ := ofSeq F.η
def ratio := F.nu/F.t₀^2
def rad (n : ℕ) := (F.Wd n).ref.r
def R := ofSeq F.rad
def rate (n : ℕ) := F.ε n/F.η n^2
def hypot := ofSeq fun i => H (F.rate i)
def mark := ofSeq fun i => game (F.η i) (F.ε i)

lemma inputs (n : ℕ) : 0<F.η n := (F.Wd n).live.input
lemma epos (n : ℕ) : 0≤F.ε n := (F.Wd n).live.nn
lemma range (n : ℕ) : F.η n≤F.rad n := by
  rw [rad,(F.Wd n).live.mag]
  have := F.epos n
  rw [Real.le_sqrt (F.inputs n).le (by positivity)]
  exact le_add_of_nonneg_right this
lemma tp : 0<F.t₀ := ofSeq_lt_ofSeq.mpr (Eventually.of_forall F.inputs)
lemma ep : 0≤F.nu := lift_le (u:=fun _ => 0) F.epos
lemma ratio_nn : 0≤F.ratio := div_nonneg F.ep (sq_nonneg _)
lemma rep : F.t₀^2*F.hypot+(F.tol:ℝ*)*(F.t₀^2+F.nu)≤(K:ℝ*)-F.mark :=
  lift_le (u:=fun n => test (F.η n) (F.ε n)+F.tol*(F.η n^2+F.ε n))
    (v:=fun n => K-game (F.η n) (F.ε n)) fun n => (F.bad n).le

lemma finite_contradiction (h : Lim F.ratio) : False := by
  have ht : Near F.hypot (H (st F.ratio)) := by
    have h₁ : Tendsto F.rate net (𝓝 (st F.ratio)) := near_seq.mp h.near
    have h₂ : Tendsto F.rate net (𝓝[Ici 0] (st F.ratio)) :=
      tendsto_nhdsWithin_iff.mpr ⟨h₁,Eventually.of_forall
        (fun i => div_nonneg (F.epos i) (sq_nonneg _))⟩
    exact near_seq.mpr ((continuous_H (st F.ratio) (h.near.nn F.ratio_nn)).tendsto.comp h₂)
  have hb : Lim (F.t₀/F.t₀) := by rw [div_self F.tp.ne'];exact one.lim
  have he : (ofSeq (fun i => (F.Wd i).ref.δ*√(F.η i)))/ofSeq F.η^2=1 := by
    apply (div_eq_one_iff_eq (sq_pos_of_pos F.tp).ne').mpr
    apply lift_eq (v:=fun i => F.η i^2)
    intro i
    rw [(F.Wd i).live.step,mul_assoc,mul_self_sqrt (F.inputs i).le,sq]
  let D : Batch := ⟨F.η,F.ε,F.η,F.Wd,F.inputs,F.range,F.small,st F.ratio,1,hb,h.near,
    by rw [he];exact one⟩
  have h₁ := D.bounded_noise rfl
  have hh : F.hypot+(F.tol:ℝ*)≤D.price := by
    change _≤((K:ℝ*)-F.mark)/F.t₀^2
    rw [le_div_iff₀ (sq_pos_of_pos F.tp)]
    linarith only [F.rep,mul_nonneg (Hyperreal.coe_pos.mpr F.pos).le F.ep]
  have h₂ := ((ht.add (const F.tol)).le D.payoff hh).trans h₁
  exact (lt_add_of_pos_right _ F.pos).not_ge h₂
end Failure

end PL01.Family.Coin.Noise.OracleGame.Micro
