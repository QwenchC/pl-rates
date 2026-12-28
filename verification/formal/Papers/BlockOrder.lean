import Papers.BlockLoad
namespace PL01.Family.BoxProof

def Clear (g : Radix) (d : Idx) (A B : Load) :=
  d.1<g.u ∧ d.2.1<g.v ∧ A.size<2^g.k ∧ B.size<2^g.k ∧ A.val≤B.val ∧
    (B.val-A.val) &&& mask g.k (slot g d+1)=0

def Marked (g : Radix) (d : Idx) (A B : Load) (f : Idx) :=
  Clear g d A B ∧ f≤d ∧ digit g.k A.val (slot g f)<digit g.k B.val (slot g f)

instance (g : Radix) (d : Idx) (A B : Load) : Decidable (Clear g d A B) := by
  unfold Clear;infer_instance

instance (g : Radix) (d : Idx) (A B : Load) (f : Idx) : Decidable (Marked g d A B f) := by
  unfold Marked;infer_instance

variable {g : Radix} {e f d : Idx} {p : Point} {L M : List Idx}
variable {A B : Load} {x y : ℝ}

lemma count_le (C : Clear g d A B)
    (hl : ∀ e∈L,e≤d) (hn : L.length=A.size) (ha : (L.map (place g)).sum=A.val)
    (hm : ∀ e∈M,e≤d) (hv : M.length=B.size) (hb : (M.map (place g)).sum=B.val)
    (hf : f≤d) : L.count f≤M.count f := by
  obtain ⟨u,v,h1,h2,h3,h4⟩ := C
  have h0 : 2^g.k<base g.k := by rw [base_eq];have := base_big g.k;rw [base_eq] at this;omega
  have a := digit_count u v hf hl (hn.trans_lt (h1.trans h0))
  have b := digit_count u v hf hm (hv.trans_lt (h2.trans h0))
  rw [ha] at a
  rw [hb] at b
  rw [← a,← b]
  exact digit_order (Nat.lt_succ_of_le (slot_mono hf)) h3 h4
    (a.trans_lt (List.count_le_length.trans_lt (hn.trans_lt h1)))

lemma load_order (a : Codes g p d A x) (b : Codes g p d B y) (hp : 0≤p)
    (C : Clear g d A B) :
    x≤y ∧ ∀ i : Idx, Marked g d A B i → 0 < mon p i → x<y := by
  obtain ⟨L,hl,hn,ha,rfl⟩ := a
  obtain ⟨M,hm,hv,hb,rfl⟩ := b
  let S := Finset.Iic d
  rw [sum_terms _ S (fun e he => Finset.mem_Iic.mpr (hl _ he)),
    sum_terms _ S (fun e he => Finset.mem_Iic.mpr (hm _ he))]
  have hh : ∀ i ∈ S,L.count i • mon p i≤M.count i • mon p i := by
    intro i hi
    have h1 := count_le C hl hn ha hm hv hb (Finset.mem_Iic.mp hi)
    rw [nsmul_eq_mul,nsmul_eq_mul]
    have h2 : 0 ≤ mon p i := mul_nonneg (mul_nonneg (pow_nonneg hp.1 _)
      (pow_nonneg hp.2.1 _)) (pow_nonneg hp.2.2 _)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) h2
  refine ⟨Finset.sum_le_sum hh,fun i h hg => Finset.sum_lt_sum hh ⟨i,Finset.mem_Iic.mpr h.2.1,?_⟩⟩
  obtain ⟨u,v,h1,h2,-⟩ := C
  have h0 : 2^g.k<base g.k := by rw [base_eq];have := base_big g.k;rw [base_eq] at this;omega
  have hx := digit_count u v h.2.1 hl (hn.trans_lt (h1.trans h0))
  have hy := digit_count u v h.2.1 hm (hv.trans_lt (h2.trans h0))
  rw [nsmul_eq_mul,nsmul_eq_mul,← hx,← hy,ha,hb]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h.2.2) hg

end PL01.Family.BoxProof
