import Papers.BlockDigits
namespace PL01.Family.BoxProof

variable {g : Radix} {e f d : Idx} {p : Point} {L M : List Idx}

lemma extract (hu : d.1<g.u) (hv : d.2.1<g.v) (hf : f≤d) (hl : ∀ e∈L,e≤d) :
    ∃ q r : ℕ, (L.map (place g)).sum=r+place g f*(L.count f+base g.k*q) ∧
      r*base g.k≤L.length*place g f := by
  induction L with
  | nil => exact ⟨0,0,by simp⟩
  | cons e L ih =>
    have he := hl e (by simp)
    obtain ⟨q,r,h1,h2⟩ := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
    rw [List.map_cons,List.sum_cons,h1,List.length_cons,List.count_cons]
    rcases lt_trichotomy (slot g e) (slot g f) with h|h|h
    · refine ⟨q,place g e+r,?_,?_⟩
      · have hh : e≠f := fun t => h.ne (congrArg _ t)
        simp only [beq_iff_eq,hh,ite_false]
        ring
      have hx : place g e*base g.k≤place g f := by
        rw [place,place,← pow_succ]
        exact Nat.pow_le_pow_right (base_pos _) h
      rw [add_mul,add_mul,one_mul]
      exact (add_le_add hx h2).trans_eq (add_comm _ _)
    · have h' := separate hu hv he hf h
      subst e
      refine ⟨q,r,?_,h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
      simp only [beq_self_eq_true,ite_true]
      ring
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
    have hh : e≠f := fun t => h.ne (congrArg _ t.symm)
    refine ⟨q+base g.k^a,r,?_,h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    simp only [beq_iff_eq,hh,ite_false,place,ha,pow_add,pow_succ]
    ring

lemma digit_count (hu : d.1<g.u) (hv : d.2.1<g.v) (hf : f≤d)
    (hl : ∀ e∈L,e≤d) (hn : L.length<base g.k) :
    digit g.k (L.map (place g)).sum (slot g f)=L.count f := by
  obtain ⟨q,r,h,hb⟩ := extract hu hv hf hl
  have hp : 0<place g f := pow_pos (base_pos _) _
  have hx : r<place g f := lt_of_mul_lt_mul_right (hb.trans_lt (by
    rw [mul_comm (place g f)];exact mul_lt_mul_of_pos_right hn hp)) (base_pos _).le
  rw [digit,h]
  change (r+place g f*(L.count f+base g.k*q))/place g f%base g.k=_
  rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hx,zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (List.count_le_length.trans_lt hn)]

lemma sum_terms {R : Type*} [AddCommMonoid R] (a : Idx → R)
    (s : Finset Idx) (hl : ∀ e∈L,e∈s) :
    (L.map a).sum=∑ e∈s,L.count e • a e := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have he := hl e (by simp)
    rw [List.map_cons,List.sum_cons,ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))]
    simp only [List.count_cons,beq_iff_eq,add_smul,Finset.sum_add_distrib,ite_smul,
      one_smul,zero_smul,Finset.sum_ite_eq,he,ite_true]
    exact add_comm _ _

end PL01.Family.BoxProof
