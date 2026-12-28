import Family.Tilt
/-! An infinite right-angled path in the null plane. The line of one move misses every nonadjacent ball. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Remote
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace E] [CompleteSpace V]
variable {K p ℓ t s δ : ℝ} {x y : E} {A : Motion E V} {F : Smooth V}
open ContinuousLinearMap

abbrev Four := WithLp 2 (Plane × Plane)
abbrev proj := WithLp.fstL 2 ℝ Plane Plane

lemma embed (v : Plane) : adjoint proj v=WithLp.toLp 2 (v,(0:Plane)) := by
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left,WithLp.prod_inner_apply]
  simp [proj]

lemma proj_co (v : Plane) : proj (adjoint proj v)=v := by rw [embed];rfl

def axis (i : ℕ) : Four :=
  WithLp.toLp 2 (0,if i%2=0 then axes.e else axes.u)

lemma proj_axis (i : ℕ) : proj (axis i)=0 := rfl

lemma dot (i j : ℕ) : ⟪axis i,axis j⟫=if i%2=j%2 then 1 else 0 := by
  rw [WithLp.prod_inner_apply]
  rcases Nat.mod_two_eq_zero_or_one i with h|h <;> rcases Nat.mod_two_eq_zero_or_one j with k|k <;>
    simp [axis,h,k,axes.eu,axes.en,axes.un,
      show ⟪axes.u,axes.e⟫=0 by rw [real_inner_comm,axes.eu]]
lemma unit (i : ℕ) : ‖axis i‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,dot,ite_eq_left rfl,one_pow]

lemma ortho (i : ℕ) : ⟪axis (i+1),axis i⟫=0 := by rw [dot,ite_eq_right (by omega)]

def rotate (i : ℕ) {e : Plane} (he : ‖e‖=1) : Tilt Four Plane :=
  ⟨proj,proj_co,axis i,e,unit i,he,proj_axis i⟩

def cap (r : ℕ → ℝ) (j : ℕ) := ∑ i ∈ Finset.range (j+1), r i
def stride (r : ℕ → ℝ) (i : ℕ) := 4+2*cap r (i+2)

def walk (r : ℕ → ℝ) : ℕ → Four
  | 0 => 0
  | i+1 => walk r i+stride r i • axis i

lemma proj_walk (r : ℕ → ℝ) (i : ℕ) : proj (walk r i)=0 := by
  induction i with
  | zero => simp [walk]
  | succ i ih => rw [walk,map_add,ih,map_smul,proj_axis,smul_zero,add_zero]

lemma axial (x y : Four) (k : ℕ) :
    ⟪axis k,x⟫-⟪axis k,y⟫ ≤ ‖x-y‖ := by
  rw [← inner_sub_right]
  simpa only [unit,one_mul] using real_inner_le_norm (axis k) (x-y)

variable {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) {i j k : ℕ}
include hr

lemma cap_big (h : j ≤ i+2) : 4+2*r j ≤ stride r i := by
  have hh := Finset.single_le_sum (f:=r) (s:=Finset.range (i+2+1)) (fun k _ => (hr k).le)
    (a:=j) (by simp;omega)
  unfold stride cap
  linarith only [hh]

lemma stride_pos (i : ℕ) : 0 < stride r i := by
  linarith only [cap_big hr (by omega : i ≤ i+2),hr i]

lemma ascend (k : ℕ) : Monotone (fun i => ⟪axis k,walk r i⟫) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [walk,inner_add_right,real_inner_smul_right,dot,le_add_iff_nonneg_right]
  split <;> simp [le_of_lt (stride_pos hr i)]

lemma hop (h : j ≤ i+2) (k : ℕ) :
    ⟪axis k,walk r i⟫ + (4+2*r j) ≤ ⟪axis k,walk r (i+2)⟫ := by
  rw [walk,walk,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,dot,dot]
  split_ifs with h1 h2 <;> first | omega |
    linarith only [cap_big hr h,cap_big hr (by omega : j ≤ i+1+2)]

lemma two_away (h : i < j) :
    r i+r j+2 ≤ ‖walk r i-walk r j‖ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hv := ascend hr k (by omega : i ≤ k)
  change ⟪axis k,walk r i⟫ ≤ ⟪axis k,walk r k⟫ at hv
  have hw := axial (walk r (k+1)) (walk r i) k
  rw [norm_sub_rev,walk,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,unit] at hw
  rw [walk]
  linarith only [hw,hv,cap_big hr (by omega : i ≤ k+2),cap_big hr (by omega : k+1 ≤ k+2)]

def stairs (r : ℕ → ℝ) (hp : ∀ i, 0 < r i) : Layout Four where
  center := walk r
  radius := r
  pos := hp
  sep i j hij := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact two_away hp h
    rw [add_comm (r i),norm_sub_rev]
    exact two_away hp h

lemma avoid {y : Four} (he : ⟪axis (i+1),y⟫=⟪axis (i+1),walk r i⟫)
    (h0 : j ≠ i) (h1 : j ≠ i+1) :
    r j ≤ ‖y-walk r j‖ := by
  rcases lt_or_gt_of_ne h0 with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hv : ⟪axis (k.succ+1),walk r j⟫ ≤ ⟪axis (k.succ+1),walk r k⟫ :=
      ascend hr _ (by omega)
    have hw := axial y (walk r j) (k.succ+1)
    rw [he,walk,inner_add_right,real_inner_smul_right,dot,ite_eq_left (by omega)] at hw
    linarith only [hv,hw,cap_big hr (by omega : j ≤ k+2),hr j]
  have hk : i ≤ j-2 := by omega
  have hv : ⟪axis (i+1),walk r i⟫ ≤ ⟪axis (i+1),walk r (j-2)⟫ := ascend hr _ hk
  have hu := hop hr (by omega : j ≤ j-2+2) (i+1)
  rw [show j-2+2=j by omega] at hu
  have hw := axial (walk r j) y (i+1)
  rw [he,norm_sub_rev] at hw
  linarith only [hv,hw,hu,hr j]

#print axioms avoid
end PL01.Family.Remote
