import Papers.KeelPlace
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}

def put (G : Ix N → E) (i : ℕ) (x : E) := fun j : Ix N => if j.val=i then x else G j

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in section
lemma put_old (G : Ix N → E) (x : E) (hi : i< n) (hn : n≤N) :
    spread (put G n x) i=spread G i := by
  let p : Ix N := ⟨i,by omega⟩
  change spread _ p.val=spread _ p.val
  rw [spread_eq,spread_eq,put,ite_eq_right (show p.val≠n from hi.ne)]

lemma put_last (G : Ix N → E) (x : E) (hn : n≤N) :
    spread (put G n x) n=x := by
  let p : Ix N := ⟨n,by omega⟩
  change spread _ p.val=x
  rw [spread_eq,put,ite_eq_left rfl]
end

omit [FiniteDimensional ℝ E] in
lemma replace_axis (K : Models M G n) (hn : n<N) (hs : symm M)
    (hx : ∀ i≤ n,lift M (n+1) i=⟪x,spread G i⟫) (ht : lift M (n+1) (n+1)=‖x‖^2) :
    Models M (put G (n+1) x) (n+1) := by
  intro i hi j hj
  rcases hi.eq_or_lt with rfl|hi <;> rcases hj.eq_or_lt with rfl|hj
  · rw [put_last _ _ hn,real_inner_self_eq_norm_sq,ht]
  · rw [put_last _ _ hn,put_old _ _ hj hn,hx _ (Nat.le_of_lt_succ hj)]
  · rw [put_last _ _ hn,put_old _ _ hi hn,real_inner_comm,nat_symm hs i,hx _ (Nat.le_of_lt_succ hi)]
  rw [put_old _ _ hi hn,put_old _ _ hj hn,K i (Nat.le_of_lt_succ hi) j (Nat.le_of_lt_succ hj)]

omit [FiniteDimensional ℝ E] in
lemma extended_same (hy : y∈P) (ha : 0<a) (e : E) :
    extended P (y+a • e)=extended P e := by
  apply le_antisymm
  · exact sup_le le_sup_left (span_le.mpr (Set.singleton_subset_iff.mpr
      (add_mem (mem_sup_left hy) (mem_sup_right (Submodule.smul_mem _ _ (mem_span_singleton_self _))))))
  refine sup_le le_sup_left (span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  have hm : (y+a • e)-y∈extended P (y+a • e) :=
    sub_mem (mem_sup_right (mem_span_singleton_self _)) (mem_sup_left hy)
  rw [add_sub_cancel_left] at hm
  have hs := (extended P (y+a • e)).smul_mem a⁻¹ hm
  rw [inv_smul_smul₀ ha.ne'] at hs
  exact hs

theorem attach (hM : Positive M) (hE : N+1≤finrank ℝ E) (hn : n<N)
    (K : Models M G n) (he : e∈(entered G n)ᗮ) (hx : ‖e‖=1) :
    ∃ H : Ix N → E, Models M H (n+1) ∧ (∀ i≤ n,spread H i=spread G i) ∧
      entered H (n+1)=extended (entered G n) e := by
  obtain ⟨U,hU,ho⟩ := complete hM hE K
  have h := proper_span (independent hM hU) hn
  rw [fix_prefix ho] at h
  obtain ⟨y,hy,a,ha,h₁,h₂⟩ := orient he hx h
  have hr := full_model hU (n+1)
  let H := put G (n+1) (y+a • e)
  have hb : ∀ i≤ n,spread H i=spread G i := fun _ hi => put_old _ _ (Nat.lt_succ_of_le hi) hn
  refine ⟨H,replace_axis K hn hU.symmetric ?_ ?_,hb,?_⟩
  · intro i hi
    rw [hr _ le_rfl i (by omega),ho i hi,h₂ _ (old _ hi)]
  · rw [hr _ le_rfl _ le_rfl,real_inner_self_eq_norm_sq,h₁]
  rw [entered_succ,fix_prefix hb,show spread H (n+1)=_ from put_last _ _ hn,extended_same hy ha]

end PL01.Family.Coin.Fixed.Core.Star.Play
