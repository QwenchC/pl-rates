import Papers.ArcPlan
/-! Count nondegenerate pieces rather than padding a partition by zero durations. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open Arcs (Chain)
variable {k m n : ℕ}

inductive Run (Q : ℝ → ℝ → Prop) : ℕ → ℝ → ℝ → Prop
  | nil (t : ℝ) : Run Q 0 t t
  | atom {s t : ℝ} (lt : s<t) (piece : Q s t) : Run Q 1 s t
  | append {s r t : ℝ} {i j : ℕ} (l : Run Q i s r) (h : Run Q j r t) : Run Q (i+j) s t

variable {Q : ℝ → ℝ → Prop}

lemma run_piece (h : s ≤ t) (hp : s=t ∨ Q s t) : ∃ n, n ≤ 1 ∧ Run Q n s t := by
  rcases h.eq_or_lt with rfl|e
  · exact ⟨0,by decide,.nil _⟩
  exact ⟨1,le_rfl,.atom e (hp.resolve_left e.ne)⟩

lemma count_chain (h : Chain (fun s t => s=t ∨ Q s t) k s t) :
    ∃ n, n+1 ≤ 2^k ∧ Run Q n s t := by
  induction k generalizing s t with
  | zero =>
    change s=t at h
    subst t;exact ⟨0,by decide,.nil _⟩
  | succ k ih =>
    rw [Chain] at h
    rcases h with rfl|⟨u,v,_,h2,_,hl,hc,hr⟩
    · exact ⟨0,Nat.one_le_pow _ _ (by decide),.nil _⟩
    obtain ⟨i,hi,li⟩ := ih hl
    obtain ⟨j,hj,lj⟩ := ih hr
    obtain ⟨p,hp,lp⟩ := run_piece h2 hc
    exact ⟨i+p+j,by rw [pow_succ];omega,(li.append lp).append lj⟩

def Leg (P : Arena E ι) (X : ℝ → E) (u v : ℝ) :=
  (∀ t ∈ Icc u v, X t=P.x) ∨ StepLine X u v ∨ ∃ d, StepArc P X d u v

omit [Fintype ι] in
lemma pieces (h : Plan P X k) : ∃ n, n ≤ 2^k+1 ∧ Run (Leg P X) n 0 P.T := by
  obtain ⟨p,t,hp,ht,_,hw,hl,hc⟩ := h
  obtain ⟨i,hi,wi⟩ := run_piece (Q:=Leg P X) hp (.inr (.inl hw))
  obtain ⟨j,hj,wj⟩ := run_piece (Q:=Leg P X) ht (hl.imp_right fun e => .inr (.inl e))
  have lift (k : ℕ) {u v} (h : Chain (Motion P X) k u v) :
      Chain (fun s t => s=t ∨ Leg P X s t) k u v := by
    induction k generalizing u v with
    | zero => exact h
    | succ k ih =>
      rw [Chain] at h ⊢
      rcases h with e|⟨s,r,h1,h2,h3,h4,h5,h6⟩
      · exact .inl e
      exact .inr ⟨s,r,h1,h2,h3,ih h4,Or.imp_right Or.inr h5,ih h6⟩
  obtain ⟨n,hn,wn⟩ := count_chain (lift _ hc)
  exact ⟨i+j+n,by omega,(wi.append wj).append wn⟩

theorem finiteall [FiniteDimensional ℝ E] (h : P.Route X 0) :
    ∃ Y, P.Route Y 0 ∧ Plan P Y (P.count+1) ∧
      ∃ n, n ≤ 2^(P.count+1)+1 ∧ Run (Leg P Y) n 0 P.T := by
  obtain ⟨Y,hr,hp⟩ := finite_plan h
  exact ⟨Y,hr,hp,pieces hp⟩

end PL01.Family.Interp.Billiard
