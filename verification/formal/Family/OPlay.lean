import Family.OTurn
/-! Adaptive value and gradient queries and elementary dimension bookkeeping. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

open Module Submodule
variable {ε b r T : ℝ} {Y : E} {A C : Axis E ε} {S : Set (E × ℝ)}
variable {n k : ℕ}

abbrev Alg (E : Type*) := List (ℝ × E) → E

def play (f : Smooth E) (M : Alg E) : ℕ → List (ℝ × E)
  | 0 => []
  | n+1 => play f M n ++ [response f (M (play f M n))]

def query (f : Smooth E) (M : Alg E) (i : ℕ) := M (play f M i)

lemma agree {f g : Smooth E} {M : Alg E}
    (h : ∀ i < n, response g (query f M i) = response f (query f M i)) :
    query g M n=query f M n := by
  unfold query
  apply congrArg
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play,play,ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    exact congrArg (fun s => play f M n ++ [s]) (h n (Nat.lt_succ_self n))

variable [FiniteDimensional ℝ E] {W : Submodule ℝ E} {x : E}


section
omit [CompleteSpace E]

omit [FiniteDimensional ℝ E] in
lemma one_dim (x : E) : finrank ℝ (ℝ ∙ x) ≤ 1 := by
  by_cases hx : x=0
  · subst x
    rw [span_zero_singleton,finrank_bot]
    norm_num
  exact (finrank_span_singleton hx).le

lemma enlarge (W : Submodule ℝ E) (x : E) :
    ∃ V : Submodule ℝ E, W ≤ V ∧ x ∈ V ∧ finrank ℝ V ≤ finrank ℝ W+1 := by
  refine ⟨W ⊔ ℝ ∙ x,le_sup_left,mem_sup_right (mem_span_singleton_self x),?_⟩
  have h := finrank_sup_add_finrank_inf_eq W (ℝ ∙ x)
  have := one_dim x
  omega

lemma fresh (W : Submodule ℝ E) (h : finrank ℝ W < finrank ℝ E) :
    ∃ e : E, ‖e‖=1 ∧ ∀ x ∈ W, ⟪e,x⟫=0 := by
  have hi := W.finrank_add_finrank_orthogonal
  have hp : 0 < finrank ℝ Wᗮ := by omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  have h0 : 0 < ‖(v:E)‖ := norm_pos_iff.mpr (by exact_mod_cast hv)
  refine ⟨‖(v:E)‖⁻¹ • (v:E),?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h0.ne']
  exact (W.mem_orthogonal' _).mp (Wᗮ.smul_mem _ v.property)

end

omit [FiniteDimensional ℝ E] in
lemma seed_value (B : Ready A T Y {(Y,ht ε T)}) (hy : ‖Y‖=1) :
    2*B.fn.f 0=1+ε*T^2 := by
  have hm : B.model.pt 0=(Y,ht ε T) := B.model.mem 0
  rw [B.val,hm]
  simp [ht,hy]
  ring

omit [FiniteDimensional ℝ E] in
lemma within (W : Submodule ℝ E) (h : ∀ u ∈ S, u.1 ∈ W) (ha : A.e ∈ W)
    (hc : C.e ∈ W) (hy : Y ∈ W) {u : E × ℝ}
    (hu : u ∈ C.extend (S ∪ graphArc ε r T (advance A C Y T))) : u.1 ∈ W := by
  refine C.shadow (K:=↑W) W.convex ?_ hu
  rintro w (hw|⟨t,_,rfl⟩)
  · exact h _ hw
  change advance A C Y T t ∈ W
  rw [←sub_add_cancel (advance A C Y T t) Y,explicit]
  exact W.add_mem (W.add_mem (W.smul_mem _ ha) (W.smul_mem _ hc)) hy

structure Track (M : Alg E) (n k : ℕ) (b r : ℝ) (A : Axis E ε)
    (Y : E) (S : Set (E × ℝ)) (W : Submodule ℝ E) : Prop extends Ready A (b*A.G) Y S where
  value : 2*toReady.fn.f 0=1+ε*b^2
  level : A.G=r^n
  norm : ‖A.e‖=1
  contains : A.e ∈ W
  sites : ∀ u ∈ S, u.1 ∈ W
  rank : finrank ℝ W ≤ 2*n+k+1
  asks : ∀ i ≤ n, query toReady.fn M i ∈ W ∧ ⟪A.e,query toReady.fn M i⟫=0

variable {M : Alg E}

lemma begin_track (R : Rate ε b r) (hk : finrank ℝ (ℝ ∙ M []) ≤ k)
    (hd : k+1 ≤ finrank ℝ E) :
    ∃ A : Axis E ε, ∃ Y S W, Track M 0 k b r A Y S W := by
  obtain ⟨e,he,ho⟩ := fresh (ℝ ∙ M []) (by omega)
  let A : Axis E ε := ⟨e,1,he.le,⟨R.pos,one_pos⟩⟩
  obtain ⟨V,hV,hE,hr⟩ := enlarge (ℝ ∙ M []) e
  have hh : ⟪A.e,e⟫=A.G := by change ⟪e,e⟫=1;rw [real_inner_self_eq_norm_sq,he,one_pow]
  have ht : 0 ≤ b*A.G := mul_nonneg R.start.le one_pos.le
  have B := seed hh ht
  refine ⟨A,e,_,V,B,?_,(pow_zero _).symm,he,hE,?_,by omega,?_⟩
  · rw [seed_value B he,show b*A.G=b by exact mul_one _]
  · rintro _ rfl
    exact hE
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi]
  exact ⟨hV (mem_span_singleton_self _),ho (M []) (mem_span_singleton_self _)⟩
