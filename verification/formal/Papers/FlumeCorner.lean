import Papers.FlumeStation
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean Micro
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open Finset
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

namespace Deck
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}

namespace Station
variable (F : Station ρ)

lemma ordinary (hb : D.b₀ ρ∈Ioo (0:ℝ) 1) : D.Ordinary ρ (st F.G) := by
  have ht (i : D.Id) :
      Near (F.factor i*F.G+F.adj i) (D.score ρ (st F.G) i) :=
    (((F.factor_near i).mul (F.middle hb).near).add (F.law i)).reval (by rw [score,curve];ring)
  refine ⟨F.prob,fun j => F.prob.le fun i hi => (ht i).le (ht j) ?_⟩
  exact (F.hit i hi).symm.trans_le (F.minor j)

lemma floor (hb : D.b₀ ρ=1) : ∃ Y : ℝ*,Near Y 0 ∧ Y≤F.tilt := by
  obtain ⟨U,hu,hU⟩ := F.high (by rw [hb];exact zero_lt_one)
  refine ⟨_,(((hu.small F.near).neg.div (const M) mp.ne').reval (by simp)),?_⟩
  exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hU F.sp.le))
    (Hyperreal.coe_pos.mpr mp).le

lemma turn (i : D.Id) (hi : D.weight i=1) :
    F.factor i*F.G+F.adj i=F.G+(D.time i*F.tilt+F.adj i) := by
  rw [factor,hi,Hyperreal.coe_one,tilt]
  ring

lemma compares (hb : D.b₀ ρ=1) (hi : 0<ρ I) (hj : D.weight J=1) :
    D.time I*F.tilt+F.adj I≤D.time J*F.tilt+F.adj J := by
  have he : F.factor I*F.G+F.adj I≤F.factor J*F.G+F.adj J :=
    (F.hit I hi).symm.trans_le (F.minor J)
  rwa [F.turn I (average_one F.prob hb hi),F.turn J hj,add_le_add_iff_left] at he

lemma at_bend (hb : D.b₀ ρ=1) (hh : Lim F.tilt) : D.AtBend ρ (st F.tilt) := by
  obtain ⟨Y,hy,h⟩ := F.floor hb
  have hm (i : D.Id) (hi : D.weight i=1) :
      Near (D.time i*F.tilt+F.adj i) (D.motion ρ (st F.tilt) i) := by
    apply (((const (D.time i)).mul hh.near).add (F.law i)).reval
    rw [motion,curve,hb,slow,pay,alt,hi];ring
  exact ⟨F.prob,fun _ => average_one F.prob hb,hy.le hh.near h,fun j hj =>
    F.prob.le fun i hi => (hm i (average_one F.prob hb hi)).le (hm j hj) (F.compares hb hi hj)⟩

lemma escape (hb : D.b₀ ρ=1) (hh : ¬Lim F.tilt) : ∀ i,0<ρ i → i=D.last := by
  intro i hi
  apply D.except (average_one F.prob hb hi)
  by_contra he
  have ht := lt_of_le_of_ne (D.time_nn i) (Ne.symm he)
  obtain ⟨Y,hy,hY⟩ := F.floor hb
  apply hh
  apply hy.lim.between (((F.law D.last).sub (F.law i)).div (const (D.time i)) ht.ne').lim hY
  rw [le_div_iff₀' (Hyperreal.coe_pos.mpr ht)]
  have e := F.compares hb hi D.last_weight
  rw [D.last_time,Hyperreal.coe_zero] at e
  linarith only [e]

include F in
theorem guard : D.worked ρ := by
  rcases (D.avg_weight F.prob).1.eq_or_lt with he|hl
  · exact idle F.prob he.symm
  rcases (D.avg_weight F.prob).2.eq_or_lt with he|hu
  · by_cases h : Lim F.tilt
    · exact (F.at_bend he h).success
    exact fixed F.prob (F.escape he h)
  exact (F.ordinary ⟨hl,hu⟩).success hl
end Station
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
