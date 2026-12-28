import Papers.PineArg
import Papers.IrisData
import Papers.HazelSweep
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {A B : Grid} {e : Expr} {G : Supply} {V : ℕ → Box} {W : ℕ → ℝ}
  {z : ℂ} {t s : ℝ} {J : Guide}

def Arcs (J : Guide) (W : ℕ → ℝ) (a b t : ℝ) :=
  let v := plug W t a b
  Guard (J.fn 6) v ∧ (Guard (J.fn 8) v ∨ Guard (J.fn 9) v)
def Sound (J : Guide) (W : ℕ → ℝ) :=
  ∃ a,settled J W a ∧ ∀ b∈Icc 0 (Expr.eval numeric W J.focus), ∀ t∈Icc (0:ℝ) 1,
    results J W a b t ∧ Arcs J W a b t
lemma part_arcs (hJ : J.need=shape)
    {X Y : Box} {a b : ℝ} {p : Part} {i : ℕ} (S : Zone A z) (H : Flat A z V W)
    (ha : Holds A z X (fun _ => a)) (hb : Holds A z Y (fun _ => b))
    (hi : J.item A V X Y i p=true) (ht : |t|≤1) : Arcs J W a b (band i p.stop t) := by
  let U := plug V (along A i p.stop) X Y
  let L := fun r => plug W (band i p.stop r) a b
  have hr : ∀ j,Holds A z (U j) (fun r => L r j) := H.plug_in (S.along i p.stop) ha hb
  have hh : J.need.test A (fun j => check A p.hints U (J.fn j)) (decide (i=0))=true := hi
  rw [hJ] at hh
  obtain ⟨h₁,h₂⟩ := shape_ok hh
  exact ⟨guard_of S (K:=L) hr ht h₁,h₂.imp (guard_of S (K:=L) hr ht)
    (guard_of S (K:=L) hr ht)⟩

lemma guide_sound (hauto : J.auto=true) (hJ : J.need=shape) (H : Flat A z V W) (S : Zone A z)
    {p : Proof} (hp : J.eval A V p=true) : Sound J W := by
  simp only [Guide.eval,Bool.and_eq_true] at hp
  obtain ⟨a,ha,h₁,_⟩ := H.slope S _ hp.1
  unfold Sound settled results
  rw [numeric_eq]
  refine ⟨a,h₁ hauto,?_⟩
  intro b hb s hs
  have h₀ : s∈Icc (atTick 0) 1 := by simpa [atTick]
  obtain ⟨j,p',hj,t,ht,rfl⟩ := splitTest.cover hp.2 h₀ (by decide)
  have h₂ := (H.expr S p.fix J.focus).hull S hb
  exact ⟨J.one H S ha h₂ hj ht,part_arcs hJ S H ha h₂ hj ht⟩

lemma apply_high {n : ℕ} {D : Patch ⟨13,n,128⟩} {F : System} {P : List Rule}
    {p : Proof} (hJ : J.need=shape) (ha : J.auto=true)
    (H : Verified D F P) (hp : J.verify board D p=true) (hs : |s|≤1/2) :
    Sound J (args (D.time s) (D.root F s)) :=
  guide_sound ha hJ (adapts.half_input (by decide +kernel) (by decide +kernel) H.toTested hs)
    ((adapts (n:=n)).zone (by decide +kernel) (by decide +kernel) hs) hp

end PL01.Family.TwoQuery.Slate.Plane
