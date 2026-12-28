import Papers.ReturnCut
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Return
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

open Metric Saturated
variable {q : ℝ} {o : E} {N : ℕ}

def DenseHit (q ℓ h e r : ℝ) (N : ℕ) :=
  ∃ (F : Smooth Plane) (o : Plane) (V : ℕ → Plane), Basin F q o ∧ Strong F ℓ ∧
    0<F.f (V 0) ∧ (∀ i<N,Step F.g h e (V i) (V (i+1))) ∧ F.f (V N)=(r^2)^N*F.f (V 0)

lemma finite_model (C : Pattern κ d r) (H : Valid q ℓ) (ha : Shift α)
    (hp : κ.p=tilt α q) (hl : κ.lower=tilt α ℓ)
    (hh : 0<h) (hd : 1+d=adjusted α h) (hb : α*r≤h*e) (N : ℕ) :
    DenseHit q ℓ h e r N := by
  let T := C.cutTail axes N
  let G := C.finite axes N
  let V := C.iteratePt axes
  have U : Admissible G (tilt α q) (tilt α ℓ) := by
    rw [← hp,← hl]
    exact ⟨T.trace.objective_pl,T.trace.objective_lower,T.trace.objective_nn,
      _,T.trace.zero_at_end T.end_mem rfl⟩
  obtain ⟨F,R,A,B⟩ := lift_model H ha U
  have M : Basin G (tilt α q) T.endPt := by rw [← hp];exact T.basin
  have hx : 0<G.f (V 0) := by
    unfold G V
    rw [(C.finite_hit axes (Nat.zero_le N)).2]
    have := κ.ha
    positivity
  have hu (i : ℕ) (hi : i≤N) : ‖G.g (V i)‖=PL01.M C.z*r^i := by
    unfold G V
    rw [(C.finite_hit axes hi).1]
    exact C.gnorm _ (pow_pos C.rpos i)
  refine ⟨F,R T.endPt,R ∘ V,B.basin ha H A M,A.lower,B.positive ha hx,?_,?_⟩
  · intro i hi
    have hl' : ‖G.g (V (i+1))‖=r*‖G.g (V i)‖ := by
      rw [hu _ hi,hu _ hi.le,pow_succ];ring
    have he : G.f (V (i+1))=r^2*G.f (V i) := by
      unfold G V
      rw [(C.finite_hit axes hi).2,(C.finite_hit axes hi.le).2,pow_succ',mul_assoc]
    refine (B.exact ha hh hb ?_ hl' he).1
    unfold G V
    rw [← hd,(C.finite_hit axes hi.le).1,C.step_relation]
  have hl' : ‖G.g (V N)‖=r^N*‖G.g (V 0)‖ := by rw [hu N le_rfl,hu 0 (Nat.zero_le _),pow_zero];ring
  have he : G.f (V N)=(r^N)^2*G.f (V 0) := by
    unfold G V
    rw [(C.finite_hit axes le_rfl).2,(C.finite_hit axes (Nat.zero_le _)).2,
      pow_zero,one_mul,← pow_mul,Nat.mul_comm,pow_mul]
  have ht := (B.same ha hl' he).2
  rw [← pow_mul,Nat.mul_comm,pow_mul] at ht
  exact ht

lemma increase (H : Interior p ℓ) (ha : Shift α) (hp : tilt α p<κ.p) :
    ∃ q, Valid q ℓ ∧ p<q ∧ κ.p=tilt α q := by
  let a := 1-α+α*κ.p
  have hz : 0<a := add_pos_of_pos_of_nonneg ha.gap (mul_nonneg ha.nn κ.pl_pos.le)
  have hv : p<κ.p/a := by
    rw [lt_div_iff₀ hz]
    rw [tilt,div_lt_iff₀ (ha.den H.hp'.le)] at hp
    unfold a
    linarith only [hp]
  have hw : κ.p/a<1 := by
    rw [div_lt_one hz]
    unfold a
    linarith only [mul_pos ha.gap (sub_pos.mpr κ.pl_lt)]
  refine ⟨κ.p/a,⟨H.hp.trans hv,hw.le,H.hl,H.hl'.le.trans hv.le⟩,hv,?_⟩
  rw [tilt,eq_div_iff (ha.den hw.le).ne']
  field_simp
  unfold a
  ring

end Relative.Return
end PL01.Family
