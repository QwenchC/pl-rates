import Papers.TransferPositive
/-! The three entries are A, zG and pzB of Paper IV. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable (L : Frame p ℓ)

def diag (t : ℝ) := L.A t*L.D t+L.C t*L.B t
def top (t : ℝ) := 2*L.A t*L.B t*V ℓ t/W t
def bot (t : ℝ) := 2*L.C t*L.D t*W t/V ℓ t

lemma unit : L.diag 0=1 ∧ L.top 0=0 ∧ L.bot 0=0 := by
  simp [diag,top,bot,L.a0,L.d0,L.b0,L.c0]

lemma det_one (ht : |t|<1) : L.diag t^2=1+L.top t*L.bot t := by
  have hw := wp ht
  have hv := vp L.lt ht
  have h : L.top t*L.bot t=4*L.A t*L.B t*L.C t*L.D t := by
    unfold top bot
    field_simp
    ring
  rw [h,diag]
  linear_combination (L.A t * L.D t-L.C t * L.B t+1)*L.det ht

lemma signs (hz : 0<z) (hu : z<1) : 1<L.diag z ∧ 0<L.top z ∧ 0<L.bot z := by
  obtain ⟨h1,h2,h3,h4⟩ := L.positive hz hu
  have ht : |z|<1 := (abs_of_pos hz).trans_lt hu
  have hw := wp ht
  have hv := vp L.lt ht
  have ha : 0<L.A z := by linarith
  have hd : 0<L.D z := by linarith
  refine ⟨?_,by unfold top;positivity,by unfold bot;positivity⟩
  rw [diag]
  nlinarith only [L.det ht,mul_pos h2 h3]

lemma arrange (hz : |z|<1) (x y : ℝ) :
    ∃ X Y, Run p ℓ X Y ∧ X (-z)=x ∧ Y (-z)=y ∧
      X z=L.diag z*x+2*L.A z*L.B z*y ∧ Y z=2*L.C z*L.D z*x+L.diag z*y := by
  let r := L.D z*x+L.B z*y
  let s := L.C z*x+L.A z*y
  obtain ⟨ha,hb,hc,hd⟩ := L.symmetry hz
  refine ⟨_,_,(L.fst.scale r).plus (L.snd.scale s),?_⟩
  simp only [ha,hb,hc,hd,diag,r,s]
  refine ⟨?_,?_,by ring,by ring⟩
  · linear_combination x*L.det hz
  linear_combination y*L.det hz

lemma propagate (hz : |z|<1) (x y : ℝ) :
    ∃ X Y, Run p ℓ X Y ∧ X (-z)=W z*x ∧ Y (-z)=V ℓ z*y ∧
      X z=W z*(L.diag z*x+L.top z*y) ∧ Y z=V ℓ z*(L.bot z*x+L.diag z*y) := by
  obtain ⟨X,Y,U,hx,hy,e1,e2⟩ := L.arrange hz (W z*x) (V ℓ z*y)
  have hw := wp hz
  have hv := vp L.lt hz
  refine ⟨X,Y,U,hx,hy,?_,?_⟩
  · rw [e1,top];field_simp
  rw [e2,bot];field_simp
end Frame
end PL01.Family.PG.Transfer
