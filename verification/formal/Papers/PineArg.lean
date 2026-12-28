import Papers.PineChild
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {A B : Grid} {e : Expr} {G : Supply} {V : ℕ → Box} {W : ℕ → ℝ}
  {z : ℂ} {t s : ℝ} {J : Guide}

def Guard (e : Expr) (W : ℕ → ℝ) := ∀ p,|((e.down p).argPhi W)|≤1/2
lemma bound {K : ℝ → ℕ → ℝ} (S : Zone A z)
    (H : ∀ i,Holds A z (V i) (fun t => K t i)) (ht : |t|≤1)
    (he : (check A G V e).ok=true) : |e.argPhi (K t)|≤1/2 := by
  cases e <;> try simp [Expr.argPhi]
  case phi i e =>
    change (phi A (check A G V e) 1 (G i).len).ok=true at he
    simp only [phi,Box.enlarge,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨M,hM⟩ := (checked S e G H).disk he.2.1
    have hh : ‖(t:ℂ)‖≤1 := by simpa
    have hu := (hM.fits _ hh).small ⟨S.toRoom,S.hz,hh⟩ he.2.2
    rw [hM.onReal t ht,Complex.norm_real,Real.norm_eq_abs] at hu
    rw [numeric_eq];simpa [Expr.real] using hu
lemma guard_of {K : ℝ → ℕ → ℝ} (S : Zone A z)
    (H : ∀ i,Holds A z (V i) (fun t => K t i)) (ht : |t|≤1)
    (he : (check A G V e).ok=true) : Guard e (K t) :=
  fun p => bound S H ht (valid_down he p)
def shape : Claim :=
  (.both (.pos 0) (.both (.pos 1) (.both (.pos 2) (.both (.pos 3) (.both (.pos 4)
    (.both (.pos 5) (.both (.bend 6) (.both (.either (.neg 7) (.bend 8)) (.either (.pos 7) (.pos 9))))))))))

lemma bend_ok {X : Box} {b : Bool} (h : (gt A X || (b && upward A X))=true) :
    X.ok=true := by
  simp only [Bool.or_eq_true,Bool.and_eq_true,upward,gt] at h
  exact h.elim (fun h => h.1) (fun h => h.2.1)
lemma incompatible {X : Box} (h : lt A X=true) (h' : gt A X=true) : False := by
  have ha : 0<negative A X := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have hb : 0<positive A X := of_decide_eq_true (Bool.and_eq_true_iff.mp h').2
  unfold negative at ha
  unfold positive at hb
  omega
lemma shape_ok {T : ℕ → Box} {b : Bool} (h : shape.test A T b=true) :
    (T 6).ok=true ∧ ((T 8).ok=true ∨ (T 9).ok=true) := by
  simp only [shape,Claim.test,Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨_,_,_,_,_,_,h₀,h₁,h₂⟩ := h
  refine ⟨bend_ok (A:=A) (b:=b) (by simpa only [Bool.or_eq_true,Bool.and_eq_true] using h₀),?_⟩
  rcases h₁ with h₁|h₁
  · rcases h₂ with h₂|h₂
    · exact (incompatible h₁ h₂).elim
    exact .inr (Bool.and_eq_true_iff.mp h₂).1
  exact .inl (bend_ok (A:=A) (b:=b) (by simpa only [Bool.or_eq_true,Bool.and_eq_true] using h₁))

end PL01.Family.TwoQuery.Slate.Plane
