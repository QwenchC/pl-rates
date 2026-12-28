import Papers.MeanCluster
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
variable {A : Plan}

def node (l k r : ℝ) := zeroRow (l-k+a*r^2/2) (-β*r^2) r
def level (l : ℝ) (p : Label) := l-height p-price p-radius p^2/2
def ramp (k K r R v : ℝ) := (1-v)*k+v*K-a/2*(R-r)^2*v*(1-v)
def join (l k r : ℝ) (s : Label) (v : ℝ) :=
  node l (ramp k (level l s) r (radius s) v) ((1-v)*r+v*radius s)
def bridge (l k r v : ℝ) := node l (v^2*k) (v*r)

structure Stable (c : ℝ) (A : Plan) (p q : Label) : Prop extends Admissible c A q where
  touch : slack q p=0 → radius q=radius p

lemma node_gap (hp : idx p=0) (L K x : ℝ) :
    slack (node L K x) p=level L p-K-(x-radius p)^2/2 := by
  rw [slack,hp]
  simp only [node,zeroRow,level,height,price,radius,β]
  ring

lemma far_ok (F : Valid c A) : Admissible c A (zeroRow A.fee 0 0) := by
  refine ⟨rfl,F.cost,le_rfl,by simp [price,radius,zeroRow],?_⟩
  intro j hj
  have he := F.far j hj
  simp only [Cross,Plan.far,front,slack,idx,height,price,radius,Menu.label,base,zeroRow,
    sub_zero] at he ⊢
  linarith only [he]

lemma turn_ok (F : Valid c A) {v : ℚ} (hv : v∈Ioo (0:ℚ) 1) :
    Admissible c A (node A.fee (A.turn v).k (A.turn v).r) := by
  refine ⟨rfl,F.floor v hv,F.rad v hv,by simp [node,price,radius,zeroRow],?_⟩
  intro j hj
  have he := F.source v hv j hj
  simp only [Cross,Plan.bend,front,slack,idx,height,price,radius,Menu.label,base,zeroRow,
    node,sub_zero] at he ⊢
  linarith only [he]

lemma higher (F : Valid c A) (hs : Star c A p) (hq : Admissible c A q)
    (he : 0<d) : Admissible c A (zeroRow (height q+d) (price q) (radius q)) ∧
      0< slack (zeroRow (height q+d) (price q) (radius q)) p := by
  refine ⟨⟨rfl,add_nonneg hq.hl he.le,hq.hr,hq.target,?_⟩,?_⟩
  · intro j hj
    apply (hq.compare j hj).trans
    rw [slack,slack,label_idx]
    have hp : 0<(j:ℝ) := by exact_mod_cast hj
    simp only [zeroRow,height,price,radius]
    linarith only [mul_pos (add_pos one_pos hp) he]
  have ht := Admissible.back F hq hs.lim
  rw [slack,hs.zi] at ht ⊢
  simp only [zeroRow,height,price,radius] at ht ⊢
  linarith only [ht,he]

lemma raise_node (F : Valid c A) (hs : Star c A p) (hq : Admissible c A (node A.fee K x))
    (he : 0<L-y-(A.fee-K)) :
    Admissible c A (node L y x) ∧ 0< slack (node L y x) p := by
  have hh := higher F hs hq he
  have heq : height (node A.fee K x)+(L-y-(A.fee-K))=L-y+a*x^2/2 := by
    simp only [height,node,zeroRow]
    ring
  rw [heq] at hh
  exact hh

lemma flatten (hs : Star c A p) (L : ℝ) :
    Admissible c A (node L (level L p) (radius p)) := by
  have hh : height (node L (level L p) (radius p)) = height p+(price p+β*radius p^2) := by
    simp only [height,node,zeroRow,level,β,price,radius]
    ring
  refine ⟨rfl,hh.symm ▸ add_nonneg hs.hl hs.target,hs.hr,by simp [node,price,radius,zeroRow],?_⟩
  intro j hj
  have hj' : 0<(j:ℝ) := by exact_mod_cast hj
  apply (hs.compare j hj).trans
  rw [slack,slack,hh,label_idx]
  have ht := mul_nonneg hj'.le hs.target
  simp only [node,price,radius,zeroRow] at ht ⊢
  linarith only [ht]

end PL01.Family.Coin.Noise.Mean
