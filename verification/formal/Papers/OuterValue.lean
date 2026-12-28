import Papers.StrongSplit
import Papers.Threshold
/-! IV §1. Ratios of actual proximal runs, arbitrary real Hilbert spaces.
A single one-dimensional finite-regularizer instance attains all horizons. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β : ℝ}

namespace Outer

def ratios (p ℓ β : ℝ) (N : ℕ) : Set ℝ :=
  {q | ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℝ D)
    (_ : CompleteSpace D) (A : Split D) (x : ℕ → D),
    A.Data p ℓ ∧ IsGLB (A.F '' A.D) 0 ∧ x 0 ∈ A.D ∧ 0 < A.F (x 0) ∧
    (∀ j < N, A.Update β (x j) (x (j+1))) ∧ q = A.F (x N)/A.F (x 0)}

structure Exact (p ℓ β d : ℝ) : Prop where
  worst : ∀ N, IsGreatest (ratios p ℓ β N) (d^(2*N))
  realize : ∃ (A : Split ℝ) (x : ℕ → ℝ), A.Data p ℓ ∧ A.D=univ ∧ A.F 0=0 ∧
    0 < A.F (x 0) ∧ (∀ i, A.Update β (x i) (x (i+1))) ∧
    ∀ N, A.F (x N)=d^(2*N)*A.F (x 0)

lemma iterate {A : Split E} {r : ℝ} {x : ℕ → E} {N : ℕ} (hr : 0 ≤ r)
    (hu : ∀ a b, A.Update β a b → A.F b ≤ r*A.F a)
    (hm : ∀ i < N, A.Update β (x i) (x (i+1))) :
    A.F (x N) ≤ r^N*A.F (x 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (hu _ _ (hm n (Nat.lt_succ_self _))).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi => hm i (Nat.lt_succ_of_lt hi)) hr)

theorem of_band {S : Set ℝ} {d : ℝ → ℝ} (hb : β ∈ S)
    (H : ∀ (D : Type) [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D],
       SharpBand D p ℓ S (fun b => (d b)^2)) :
    Exact p ℓ β (d β) := by
  obtain ⟨A,ha,h0,h1,hw⟩ := (H ℝ).2
  have hd : A.D=univ := eq_univ_of_forall fun t => (hw β hb t).choose_spec.1.1
  have hf : IsGLB (A.F '' A.D) 0 := by
    apply IsLeast.isGLB
    exact ⟨⟨0,hd.symm ▸ mem_univ _,h0⟩,by rintro _ ⟨z,hz,rfl⟩;exact ha.nn z hz⟩
  choose step hs ht using hw β hb
  let x : ℕ → ℝ := Nat.rec 1 (fun _ => step)
  have sc (n : ℕ) : A.Update β (x n) (x (n+1)) := hs (x n)
  have rate (N : ℕ) : A.F (x N)=(d β)^(2*N)*A.F (x 0) := by
    rw [pow_mul]
    induction N with
    | zero => simp
    | succ n ih =>
      change A.F (step (x n)) = _
      rw [ht,ih,pow_succ' ((d β)^2) n,mul_assoc]
  refine ⟨fun N => ⟨?_,?_⟩,A,x,ha,hd,h0,h1,sc,rate⟩
  · exact ⟨ℝ,inferInstance,inferInstance,inferInstance,A,x,ha,hf,(sc 0).1,h1,
      fun i _ => sc i,by rw [rate,mul_div_cancel_right₀ _ (show 0 < A.F (x 0) from h1).ne']⟩
  rintro q ⟨D,ig,ip,ic,B,y,hB,_,_,hy,hu,rfl⟩
  rw [pow_mul,div_le_iff₀ hy]
  exact iterate (sq_nonneg _) ((H D).1 B hB β hb) hu

theorem strong (hp : 0 < p) (hu : p ≤ 1) (hb : 0 < β) :
    Exact p p β (strongAmp p β) :=
  of_band (d:=strongAmp p) (S:={β}) rfl (fun _ _ _ _ => strong_exact hp hu hb)

theorem unit (hl : -1 ≤ ℓ) (hu : ℓ ≤ 1) (hb : 0 < β) :
    Exact 1 ℓ β (if cut ℓ ≤ β then (β-ℓ)/(β-ℓ+1) else (1-β)/β) := by
  split_ifs with h
  · exact of_band (d:=fun t => (t-ℓ)/(t-ℓ+1)) (S:={b | cut ℓ ≤ b}) h
      (fun _ _ _ _ => (unit_exact hl hu).2)
  exact of_band (d:=fun t => (1-t)/t) (S:={b | 0 < b ∧ b ≤ cut ℓ}) ⟨hb,le_of_not_ge h⟩
    (fun _ _ _ _ => (unit_exact hl hu).1)

theorem ends (hp : 0 < p) (hu : p < 1) (hl : -1 ≤ ℓ) (hl' : ℓ < p) :
    ∃ t ∈ Ioo (floorStep ℓ) (cut ℓ), test p ℓ t = 0 ∧
      (∀ b ∈ Ioc 0 t, Exact p ℓ b ((1-b)/b)) ∧
      ∀ b ≥ cut ℓ, Exact p ℓ b ((b-ℓ)/(b-ℓ+p)) := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := lower_threshold hp hu hl'
  refine ⟨t,ht,he,fun b hb => ?_,fun b hb => ?_⟩
  · exact of_band (d:=fun z => (1-z)/z) hb
      (fun _ _ _ _ => long_exact hp hu hl' ht he)
  exact of_band (d:=fun z => (z-ℓ)/(z-ℓ+p)) (S:={z | cut ℓ ≤ z}) hb
    (fun _ _ _ _ => short_exact hp hl (hl'.trans hu).le hl'.le)
end Outer
end PL01.Family.PG
