import Papers.FanOrbit
import Papers.OuterValue
/-! Paper IV. A single planar model attains the geometric sequence at *all* horizons.
It is enough to verify the contact at the first vertex. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)

variable {D β : ℝ}


structure Vertex (D y β t : ℝ) : Prop where
  ht : t ∈ M.arg (mirror D (start D y))
  hg : M.grad (mirror D (start D y)) t= !₂[-(1-β),(β-ℓ)*y]
  hw : M.W t≠0

namespace Similar
variable {M : Motion ℓ p K k} (S : M.Similar D)
include S

lemma first_pos (V : M.Vertex D y β t) : 0<M.problem.F (start D y) := by
  obtain ⟨c,H⟩ := S.law
  have hd := S.pos
  have hn : mirror D (start D y)≠0 := by
    intro he
    have h : -D*(1/(1+D))=0 := congrArg (fun x : R2 => x 0) he
    exact (mul_ne_zero (neg_ne_zero.mpr hd.ne') (by positivity)) h
  have he := M.positive (H.station hn V.ht) V.hw
  rw [M.at_arg V.ht,S.scale_total] at he
  exact pos_of_mul_pos_right he (sq_nonneg _)

theorem horizons (V : M.Vertex D y β t) (hb : 0<β) :
    ∃ x : ℕ → R2,x 0=start D y ∧ 0<M.problem.F (x 0) ∧
      (∀ i,M.problem.Update β (x i) (x (i+1))) ∧
      ∀ N,M.problem.F (x N)=D^(2*N)*M.problem.F (x 0) := by
  let x : ℕ → R2 := Nat.rec (start D y) (fun _ => mirror D)
  have h (i : ℕ) : ∃ u ∈ M.arg (x (i+1)),M.grad (x (i+1)) u=step β ℓ (x i) (x (i+1)) := by
    induction i with
    | zero => exact ⟨t,V.ht,V.hg.trans (S.first β y).symm⟩
    | succ i ih =>
      obtain ⟨u,hu,he⟩ := ih
      refine ⟨D*u,S.next_contact hu,?_⟩
      change M.grad (mirror D (x (i+1))) (D*u)=step β ℓ (mirror D (x i)) (mirror D (x (i+1)))
      rw [S.next_gradient,repeated,he]
  refine ⟨x,rfl,S.first_pos V,?_,?_⟩
  · intro i
    obtain ⟨u,hu,he⟩ := h i
    exact S.move hb hu he
  intro N
  rw [pow_mul]
  induction N with
  | zero => simp
  | succ n ih =>
    change M.problem.F (mirror D (x n))=_
    rw [S.scale_total,ih,pow_succ' (D^2),mul_assoc]

theorem lower (V : M.Vertex D y β t) (hb : 0<β) (N : ℕ) :
    D^(2*N) ∈ Outer.ratios p ℓ β N := by
  obtain ⟨x,_,hx,hs,hr⟩ := S.horizons V hb
  obtain ⟨ha,h0,_⟩ := S.valid
  have hf : IsGLB (M.problem.F '' M.problem.D) 0 := by
    apply IsLeast.isGLB
    exact ⟨⟨0,mem_univ _,h0⟩,by rintro _ ⟨z,hz,rfl⟩;exact ha.nn z hz⟩
  exact ⟨R2,inferInstance,inferInstance,inferInstance,M.problem,x,ha,hf,mem_univ _,hx,
    fun i _ => hs i,by rw [hr,mul_div_cancel_right₀ _ hx.ne']⟩

theorem exact_of_upper (V : M.Vertex D y β t) (hb : 0<β)
    (U : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
      ∀ A : Split E,A.Data p ℓ → ∀ P Q,A.Update β P Q → A.F Q ≤ D^2*A.F P)
    (N : ℕ) : IsGreatest (Outer.ratios p ℓ β N) (D^(2*N)) := by
  refine ⟨S.lower V hb N,?_⟩
  rintro q ⟨E,_,_,_,B,x,hB,_,_,hx,hu,rfl⟩
  rw [pow_mul,div_le_iff₀ hx]
  exact Outer.iterate (sq_nonneg _) (U E B hB) hu

end Similar

end Motion

end PL01.Family.PG.Fan
