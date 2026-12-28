import Family.IHeight
/-! First and subsequent axes for unrestricted deterministic queries. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

namespace Ill
open Module Submodule
variable {ε κ H s t z : ℝ} {Y e x v : E} {S : Set (E × ℝ)} {u : E × ℝ}
variable {n k : ℕ} {M : Alg E} {q r : ℝ}

/-- Fraction of height retained when an axis is added. -/
def share (κ : ℝ) := κ/(1+κ)

lemma share_pos (hk : 0 < κ) : 0 < share κ := by unfold share;positivity
lemma share_lt (hk : 0 < κ) : share κ < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith)

def Trace (M : Alg E) (n k : ℕ) (ε H q r : ℝ) :=
  ∃ Y S, ∃ W : Submodule ℝ E, ∃ D : Stage ε H Y S,
    D.lifted.fn.f 0=H ∧ q ≤ (D.lifted.model.pt 0).2 ∧
    (∀ u ∈ S, u.1 ∈ W) ∧ finrank ℝ W ≤ 2*n+k+1 ∧
    (∀ i ≤ n, query D.lifted.fn M i ∈ W ∧
      q ≤ (D.lifted.model.pt (query D.lifted.fn M i)).2) ∧
    r ≤ D.lifted.fn.f (query D.lifted.fn M n)

variable [FiniteDimensional ℝ E]
theorem first_axis (hh : 0 < H) (hk : 0 < κ) (hM : finrank ℝ (ℝ ∙ M []) ≤ k)
    (hd : k+1 ≤ finrank ℝ E) : Trace M 0 k κ H (share κ*H) H := by
  let B := base (E:=E) hh.le
  let y := √(2*H/(1+κ))
  have hy : y^2=2*H/(1+κ) := Real.sq_sqrt (by positivity)
  have hf : floorVal κ y=H := by unfold floorVal;rw [hy];field_simp
  have ht : threshold κ y=share κ*H := by unfold threshold share;rw [hy];field_simp
  have hh' : threshold κ y ≤ H := by rw [ht];exact mul_le_of_le_one_left hh.le (share_lt hk).le
  obtain ⟨e,he,ho⟩ := fresh (ℝ ∙ M []) (by omega)
  have hor : ∀ u ∈ empty E H, ⟪e,u.1⟫=0 := by
    intro u hu
    rw [show u.1=0 from hu.1,inner_zero_right]
  obtain ⟨W,hw,hew,hw'⟩ := enlarge (ℝ ∙ M []) e
  have M0 := mem_span_singleton_self (R:=ℝ) (M [])
  let D := Stage.axis B he hk hor y
  suffices Trace M 0 k (0+κ) H (threshold κ y) (floorVal κ y) by
    rwa [zero_add,ht,hf] at this
  refine ⟨_,_,W,D,(Stage.origin he hk hor B hh').trans hf,
    Stage.pinned he hk hor B hh' (inner_zero_right e),?_,by omega,?_,
    Stage.answer he hk hor B (ho _ M0)⟩
  · rintro _ ⟨u,hu,z,_,rfl⟩
    exact W.add_mem (by rw [show u.1=0 from hu.1];exact W.zero_mem) (W.smul_mem _ hew)
  intro i hi
  have hi' := Nat.eq_zero_of_le_zero hi
  subst i
  exact ⟨hw M0,Stage.pinned he hk hor B hh' (ho _ M0)⟩

theorem next_axis (T : Trace M n k ε H q r) (hq : 0 < q) (hk : 0 < κ)
    (hd : 2*(n+1)+k+1 ≤ finrank ℝ E) :
    Trace M (n+1) k (ε+κ) H (share κ^2*q) (share κ*q) := by
  obtain ⟨Y,S,W,D,h0,hq0,hs,hr,ha,_⟩ := T
  let Q := query D.lifted.fn M
  let y := √(2*κ*q)/(1+κ)
  have hy : y^2=2*κ*q/(1+κ)^2 := by
    unfold y;rw [div_pow,Real.sq_sqrt (by positivity)]
  have heq : (req κ y)^2=2*κ*q := by unfold req;rw [mul_pow,hy];field_simp
  have hf : floorVal κ y=share κ*q := by unfold floorVal share;rw [hy];field_simp
  have ht : threshold κ y=share κ^2*q := by unfold threshold share;rw [hy];field_simp
  have hq' : threshold κ y ≤ q := by
    rw [ht]
    exact mul_le_of_le_one_left hq.le (pow_le_one₀ (share_pos hk).le (share_lt hk).le)
  have hh : threshold κ y ≤ H := hq'.trans (hq0.trans (D.height _ (D.lifted.model.mem 0)).2)
  obtain ⟨V,hV,hQ,hV'⟩ := enlarge W (Q (n+1))
  obtain ⟨e,he,ho⟩ := fresh V (by omega)
  obtain ⟨L,hL,hE,hL'⟩ := enlarge V e
  have hor : ∀ u ∈ S, ⟪e,u.1⟫=0 := fun u hu => ho _ (hV (hs u hu))
  let P := Stage.axis D.toCell he hk hor y
  have keep (x : E) (hx : ⟪e,x⟫=0) (hv : q ≤ (D.lifted.model.pt x).2) :
      response P.lifted.fn x=response D.lifted.fn x :=
    (Stage.same (y:=y) he hk hor D hx (by
      rw [heq];exact mul_le_mul_of_nonneg_left hv (by positivity))).1
  have old (i : ℕ) (hi : i ≤ n+1) : query P.lifted.fn M i=Q i := by
    apply agree
    intro j hj
    obtain ⟨hj1,hj2⟩ := ha j (by omega)
    exact keep _ (ho _ (hV hj1)) hj2
  have hi : P.lifted.fn.f 0=D.lifted.fn.f 0 := congrArg Prod.fst (keep 0 (inner_zero_right _) hq0)
  rw [←ht,←hf]
  refine ⟨_,_,L,P,hi.trans h0,Stage.pinned he hk hor D.toCell hh (inner_zero_right e),
    ?_,by omega,?_,?_⟩
  · rintro _ ⟨u,hu,z,_,rfl⟩
    exact L.add_mem (hL (hV (hs u hu))) (L.smul_mem _ hE)
  · intro i h
    rw [old i h]
    have hi' : Q i ∈ V := by
      rcases h.eq_or_lt with h'|h'
      · rw [h'];exact hQ
      exact hV (ha i (by omega)).1
    exact ⟨hL hi',Stage.pinned he hk hor D.toCell hh (ho _ hi')⟩
  rw [old (n+1) le_rfl]
  exact Stage.answer he hk hor D.toCell (ho _ hQ)

omit [FiniteDimensional ℝ E] in
theorem Trace.result (T : Trace M n k ε ((1+ε)/2) q r) :
    ∃ F : Smooth E, Class ε F ∧ r ≤ F.f (query F M n) := by
  obtain ⟨Y,S,W,D,h0,_,_,_,_,hl⟩ := T
  let B := D.lifted
  refine ⟨B.fn,⟨B.strong,B.global_pl rfl,fun x => (B.min_is x).1,
    ⟨Y,B.zero_at rfl,fun x => (B.min_is x).2⟩,?_⟩,hl⟩
  exact show 2*D.lifted.fn.f 0=1+ε by rw [h0];ring
