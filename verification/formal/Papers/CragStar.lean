import Papers.CragSetup
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

structure Origin (S : Spec) where
  d : ℝ
  ε : ℝ
  large : S.goal<d
  eq : d^2=S.data.T
  ep : 0<ε
  pay : S.ell=S.data.fee+3*ε
  slow : (S.strength-1)*Mean.level S.data.fee S.star≤ε

lemma anchor_far (F : Valid c A) (hp : Mean.Star c A p) :
    Mean.radius p^2/2≤Mean.level A.fee p := by
  have h := Mean.Admissible.back F (far_ok F) hp.lim
  simp only [Mean.slack,hp.zi,zeroRow,Mean.height,Mean.price,Mean.radius] at h
  rw [Mean.level]
  linarith! only [h]

lemma origin (F : Valid c A) (hc : 0≤c) (he : d^2=A.T) (hb : b∈Ioo (0:ℝ) d)
    (hε : 0<ε) :
    ∃ a>1,∀ t>0,∃ S : Spec,Nonempty (Origin S) ∧ S.c=c ∧ S.data=A ∧
      S.ell=A.fee+3*ε ∧ S.strength=a ∧ S.goal=b ∧ S.tol=t := by
  obtain ⟨p,hp⟩ := pick_star F
  let k := Mean.level A.fee p
  have hk : 0≤k := (div_nonneg (sq_nonneg _) zero_le_two).trans (anchor_far F hp)
  let s := 1+ε/(k+1)
  have hs : 1< s := lt_add_of_pos_right _ (by positivity)
  have hu : (s-1)*k≤ε := by
    rw [show s=1+ε/(k+1) from rfl,add_sub_cancel_left,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    linarith only [hε]
  refine ⟨s,hs,fun t ht => ?_⟩
  have ha : s*(Mean.radius p-0)^2/2<Mean.level (A.fee+3*ε) p := by
    rw [sub_zero]
    have hf := mul_le_mul_of_nonneg_left (anchor_far F hp) (zero_lt_one.trans hs).le
    unfold k Mean.level at *
    linarith only [hf,hu,hε]
  let S : Spec := ⟨c,A,p,A.fee+3*ε,s,b,t,hc,F,hp,by linarith,hs,hb.1,ht,ha⟩
  exact ⟨S,⟨⟨d,ε,hb.2,he,hε,rfl,hu⟩⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

namespace Origin
variable (O : Origin S)

def knot (q v : ℚ) : Tick :=
  ⟨node S.ell (S.strength*(S.data.turn v).k+O.ε) (S.data.turn v).r,
    O.d*((v:ℝ)-q),S.strength*(S.data.turn v).b/O.d⟩

lemma dp : 0<O.d := S.gp.trans O.large

lemma position (i j : ℚ) : (O.knot i j).time=O.d*((j:ℝ)-i) := rfl
lemma cost (i j : ℚ) : S.k (O.knot i j)=S.strength*(S.data.turn j).k+O.ε :=
  S.level_node _ _
lemma normal (i j : ℚ) : S.normal (O.knot i j) := by
  rw [Spec.normal,O.cost]
  rfl
lemma rad (i j : ℚ) : Mean.radius (O.knot i j).pt=(S.data.turn j).r := rfl
lemma slope (i j : ℚ) : (O.knot i j).slope*O.d=S.strength*(S.data.turn j).b :=
  div_mul_cancel₀ _ O.dp.ne'

lemma bound (hj : j∈Ioo (0:ℚ) 1) :
    (S.data.turn j).k+((S.data.turn j).r-Mean.radius S.star)^2/2≤Mean.level S.data.fee S.star := by
  have h := Mean.Admissible.back S.valid (turn_ok S.valid hj) S.anchor.lim
  rw [node_gap S.anchor.zi] at h
  linarith only [h]
end Origin

end PL01.Family.Coin.Noise.OracleGame.Ladder
