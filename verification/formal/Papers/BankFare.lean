import Papers.BankHeight
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave

def fee (q : ℝ) := 101/200-14/25*q
def fare (q : ℝ) :=
  (1+q)/(1-q)+(7/4)*(9+7*q)/(16*(1-3/4*q))

lemma fare_pay (hq : 0≤q) (hh : q≤5/8) : 1≤fee q*fare q := by
  let x := 8*q/5
  let y := 1-x
  have hx : 0≤x := by unfold x;positivity
  have hy : 0≤y := by unfold y x;linarith
  have he : 0≤16073*x^3+184899*x^2*y+340304*x*y^2+1728*y^3 := by positivity
  have hw : 0<1-q := by linarith
  have hn : 0<1-3/4*q := by linarith
  have hn' : 0<4-q*3 := by linarith
  unfold y x at he
  unfold fee fare
  field_simp
  linarith only [he]

lemma fare_high (hh : 5/8≤q) (hu : q<1) : 1≤1/6*fare q := by
  have hw := sub_pos.mpr hu
  have hn : 0<1-3/4*q := by linarith
  have ha : 13/3≤(1+q)/(1-q) := (le_div_iff₀ hw).mpr (by linarith)
  have hb : 5/3≤(7/4)*(9+7*q)/(16*(1-3/4*q)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  unfold fare
  linarith only [ha,hb]

lemma compare_fare (hq : 0≤q) (hu : q<1) (hl : 3/4≤ℓ) (ht : ℓ<1) :
    fare q≤(1+q)/(1-q)+(1+ℓ)*(9+7*q)/(16*(1-ℓ*q)) := by
  have h : 0<1-ℓ*q := by linarith only [mul_le_of_le_one_left hq ht.le,hu]
  have hn : 0<1-3/4*q := by linarith
  unfold fare
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination 16*(1+q)*(9+7*q)*hl

lemma tilt_end (B : Seed p ℓ β L) :
    B.tiltMap B.z*(9+7*B.z^2)=16*B.z := by
  rw [Bend.scalar,Polys.K,div_self B.run.hz.ne']
  ring_nf
  field_simp
  ring

def tax (B : Seed p ℓ β L) := B.S (-B.z)*B.tiltMap B.z/B.U B.tiltMap B.z
lemma tilt_pos (B : Seed p ℓ β L) : 0<B.tiltMap B.z :=
  pos_of_mul_pos_left ((tilt_end B).trans_gt (mul_pos (by norm_num) B.run.hz)) (by positivity)
lemma end_pos (B : Seed p ℓ β L) : 0<B.U B.tiltMap B.z :=
  add_pos (mul_pos (div_pos (wpos B.run.right) (npos B.run.lt B.run.right))
    (B.f_pos B.last_mem)) (mul_pos B.s_pos (tilt_pos B))
lemma tax_eq (D : B.Radial) : L*tax B=B.exitCost B.tiltMap := by
  rw [tax,exitCost,show 1-B.S B.z=L*B.S (-B.z) by linarith only [D.stopX]]
  ring

end PL01.Family.PG.Transfer.Seed.Bank
