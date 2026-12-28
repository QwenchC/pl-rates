import Papers.MintWeights
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Price
variable {i j h : ℚ} {x y u v w z t b s c : ℝ} {A : Plan} {R : Ray}

def out (I J : Node) : Qty :=
  ⟨-1,-((D:ℤ)+J.z),0,(I.v:ℤ)-J.v,I.v⟩

def into (x y : ℕ) (J : Node) : Qty :=
  ⟨1,(D:ℤ)+J.z,((D:ℤ)+J.z)*((J.z:ℤ)-x),(J.v:ℤ)-y,-(J.v:ℤ)⟩

lemma from_eq (I J : Node) (hi : I.check) (r : Row) :
    (out I J).charge I r= -term r-(1+(J.idx:ℝ))*r.l+
      ((1+a)*I.test-J.test)/(2*I.test)*r.r^2 := by
  have hd := dp
  have hv : 0<(I.v:ℝ) := by exact_mod_cast hi.2.2
  simp only [Qty.charge,out,Int.cast_neg,Int.cast_one,Int.cast_natCast,Int.cast_add,Int.cast_sub,
    Int.cast_zero,J.cast_idx,Node.test]
  field_simp
  ring

lemma to_eq (J : Node) (hj : J.check) (r : Row) (x y : ℕ) :
    (into x y J).charge J r=term r+(1+(J.idx:ℝ))*r.l+
      (1+(J.idx:ℝ))*((J.idx:ℝ)-x/D)*r.e+
      ((1-a)*J.test-y/D)/(2*J.test)*r.r^2 := by
  have hd := dp
  have hv : 0<(J.v:ℝ) := by exact_mod_cast hj.2.2
  simp only [Qty.charge,into,Int.cast_neg,Int.cast_one,Int.cast_natCast,Int.cast_add,
    Int.cast_sub,Int.cast_mul,J.cast_idx,Node.test]
  field_simp
  ring

lemma join_bound (G : Market) {I J : Node} (hi : I.check) (hj : J.check) :
    (out I J).charge I (G.row I.idx)+(into I.z I.v J).charge J (G.row J.idx)≤0 := by
  have h := G.cross _ (I.range hi) _ (J.range hj)
  rw [Cross,Rat.cast_sub] at h
  have a₁ := I.test_pos hi
  have a₂ := J.test_pos hj
  rw [from_eq I J hi,to_eq J hj,←I.cast_idx]
  change -term _-_+_+(term _+_+_+((1-a)*J.test-I.test)/(2*J.test)*_)≤0
  have hy : (G.row I.idx).r*(G.row J.idx).r ≤
      J.test/(2*I.test)*(G.row I.idx).r^2+I.test/(2*J.test)*(G.row J.idx).r^2 := by
    field_simp
    nlinarith only [sq_nonneg (J.test*(G.row I.idx).r-I.test*(G.row J.idx).r)]
  have h₁ : ((1+a)*I.test-J.test)/(2*I.test)=β-J.test/(2*I.test) := by unfold β;field_simp
  have h₂ : ((1-a)*J.test-I.test)/(2*J.test)=1-β-I.test/(2*J.test) := by unfold β;field_simp;ring
  rw [h₁,h₂,term,term]
  linarith only [h,hy]

lemma cap_edge (G : Market) {J : Node} (hj : J.check) {k : ℕ} (hk : 2*k≤D) :
    (into 0 k J).charge J (G.row J.idx)≤addOn G.fee G.σ J.idx ((k:ℝ)/D) J.test := by
  have hd : 0<(D:ℚ) := by norm_num [D]
  have hh : (k:ℚ)/D∈Icc (0:ℚ) (1/2) := by
    refine ⟨by positivity,(div_le_iff₀ hd).mpr ?_⟩
    have h : 2*(k:ℚ)≤D := by exact_mod_cast hk
    linarith only [h]
  have h := G.far _ (J.range hj) _ (J.test_pos hj) _ hh
  rw [to_eq _ hj,Nat.cast_zero,zero_div,sub_zero]
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at h
  exact h

end PL01.Family.Coin.Noise.Price
