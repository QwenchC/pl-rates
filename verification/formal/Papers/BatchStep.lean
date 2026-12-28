import Papers.Batch
/-! Paper VI. A fresh axis after all queries at one depth have been accounted for. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle.Ill.Batch
open Module Submodule
variable {ε κ H s t z : ℝ} {n k b : ℕ} {q r v w p : ℝ}
variable {ι : Type v} {M : ι → Alg E}

variable [FiniteDimensional ℝ E]

theorem initial (hk : 0 < κ) (B : Budget M k b) (hd : cap k b 0 ≤ finrank ℝ E) :
    Game M 0 k b κ (share κ) 1 := by
  obtain ⟨V,hV,hM⟩ := B.start
  let C := base (E:=E) zero_le_one
  let y := √(2/(1+κ))
  have hy : y^2=2/(1+κ) := Real.sq_sqrt (by positivity)
  have hf : floorVal κ y=1 := by unfold floorVal;rw [hy];field_simp
  have ht : threshold κ y=share κ := by unfold threshold share;rw [hy];field_simp
  have hh : threshold κ y ≤ 1 := by rw [ht];exact (share_lt hk).le
  obtain ⟨e,he,ho⟩ := fresh V (by simp only [cap,mul_zero,add_zero] at hd;omega)
  have hor : ∀ u ∈ empty E 1, ⟪e,u.1⟫=0 := by
    intro u hu
    rw [show u.1=0 from hu.1,inner_zero_right]
  obtain ⟨W,hw,hew,hw'⟩ := enlarge V e
  let D := Stage.axis C he hk hor y
  suffices Game M 0 k b (0+κ) (threshold κ y) (floorVal κ y) by
    rwa [zero_add,ht,hf] at this
  refine ⟨_,_,W,D,(Stage.origin he hk hor C hh).trans hf,
    Stage.pinned he hk hor C hh (inner_zero_right e),?_,by simp only [cap,mul_zero,add_zero];omega,?_,
    fun i => Stage.answer he hk hor C (ho _ (hM i))⟩
  · rintro _ ⟨u,hu,z,_,rfl⟩
    exact W.add_mem (by rw [show u.1=0 from hu.1];exact W.zero_mem) (W.smul_mem _ hew)
  intro i j hj
  have hj' := Nat.eq_zero_of_le_zero hj
  subst j
  exact ⟨hw (hM i),Stage.pinned he hk hor C hh (ho _ (hM i))⟩

theorem advance (T : Game M n k b ε q r) (B : Budget M k b) (hq : 0 < q) (hk : 0 < κ)
    (hd : cap k b (n+1) ≤ finrank ℝ E) :
    Game M (n+1) k b (ε+κ) (share κ^2*q) (share κ*q) := by
  obtain ⟨Y,S,W,D,h0,hq0,hs,hr,ha,_⟩ := T
  let Q (i : ι) := query D.lifted.fn (M i)
  let y := √(2*κ*q)/(1+κ)
  have hy : y^2=2*κ*q/(1+κ)^2 := by
    unfold y;rw [div_pow,Real.sq_sqrt (by positivity)]
  have heq : (req κ y)^2=2*κ*q := by unfold req;rw [mul_pow,hy];field_simp
  have hf : floorVal κ y=share κ*q := by unfold floorVal share;rw [hy];field_simp
  have ht : threshold κ y=share κ^2*q := by unfold threshold share;rw [hy];field_simp
  have hq' : threshold κ y ≤ q := by
    rw [ht]
    exact mul_le_of_le_one_left hq.le (pow_le_one₀ (share_pos hk).le (share_lt hk).le)
  have hh : threshold κ y ≤ 1 := hq'.trans (hq0.trans (D.height _ (D.lifted.model.mem 0)).2)
  have mem (i j) (hj : j ≤ n) : D.lifted.fn.g (Q i j) ∈ W :=
    W.sub_mem (ha i j hj).1 (hs _ (D.lifted.model.mem (Q i j)))
  obtain ⟨V,hV,hQ,hV'⟩ := B.more D.lifted.fn n W mem
  rw [cap_step] at hd
  obtain ⟨e,he,ho⟩ := fresh V (by omega)
  obtain ⟨L,hL,hE,hL'⟩ := enlarge V e
  have hor : ∀ u ∈ S, ⟪e,u.1⟫=0 := fun u hu => ho _ (hV (hs u hu))
  let P := Stage.axis D.toCell he hk hor y
  have keep (x : E) (hx : ⟪e,x⟫=0) (hv : q ≤ (D.lifted.model.pt x).2) :
      response P.lifted.fn x=response D.lifted.fn x :=
    (Stage.same (y:=y) he hk hor D hx (by
      rw [heq];exact mul_le_mul_of_nonneg_left hv (by positivity))).1
  have old (i : ι) (j : ℕ) (hj : j ≤ n+1) : query P.lifted.fn (M i) j=Q i j := by
    apply agree
    intro l hl
    obtain ⟨hj1,hj2⟩ := ha i l (by omega)
    exact keep _ (ho _ (hV hj1)) hj2
  have hi : P.lifted.fn.f 0=D.lifted.fn.f 0 := congrArg Prod.fst (keep 0 (inner_zero_right _) hq0)
  rw [←ht,←hf]
  refine ⟨_,_,L,P,hi.trans h0,Stage.pinned he hk hor D.toCell hh (inner_zero_right e),
    ?_,by rw [cap_step];omega,?_,?_⟩
  · rintro _ ⟨u,hu,z,_,rfl⟩
    exact L.add_mem (hL (hV (hs u hu))) (L.smul_mem _ hE)
  · intro i j h
    rw [old i j h]
    have hi' : Q i j ∈ V := by
      rcases h.eq_or_lt with h'|h'
      · rw [h'];exact hQ i
      exact hV (ha i j (by omega)).1
    exact ⟨hL hi',Stage.pinned he hk hor D.toCell hh (ho _ hi')⟩
  intro i
  rw [old i (n+1) le_rfl]
  exact Stage.answer he hk hor D.toCell (ho _ (hQ i))

end Oracle.Ill.Batch
end PL01.Family
