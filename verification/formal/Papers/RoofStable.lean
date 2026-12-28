import Papers.RoofBatch
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
open MeasureTheory
open scoped ENNReal
variable {T : Rot E} {G F : Smooth E} {A₀ : Alg E} {N : ℕ}

variable {C : Chamber E ξ R} {D : Chamber E c R}

def count : ℕ → ℕ
  | 0 => 0
  | k+1 => count k+(k+1)
def Tall (C : Chamber E ξ R) (A₀ : Alg E) (k : ℕ) (q : ℝ) (T : Rot E) :=
  ∀ i < k, q ≤ (C.opt (issued C.fn A₀ i T)).2

lemma Next.predict (H : Next C D e κ y) (hy : 0<y) (hν : 0<ν) (ht : Tall C A₀ k q T)
    (hs : 0<k → (req κ y+ν*R)^2 ≤ 2*κ*q)
    (hv : ∀ i < k, Tiny ν e (C.Pᗮ.starProjection (C.opt (issued C.fn A₀ i T)).1)) :
    Tall D A₀ k q T ∧ issued D.fn A₀ k T=issued C.fn A₀ k T := by
  have h i (hi : i<k) := H.keep hy hν (ht i hi) (hs (by omega)) (hv i hi)
  have he j (hj : j≤k) : issued D.fn A₀ j T=issued C.fn A₀ j T :=
    issue_agree fun i hi => (h i (hi.trans_le hj)).1
  refine ⟨?_,he _ le_rfl⟩
  intro i hi
  rw [he i hi.le,(h i hi).2]
  exact ht i hi

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {U : Ω → Alg E}

def Stable (C : Chamber E ξ R) (N k d : ℕ) (ν q : ℝ) : Prop :=
  ∀ A₀ : Alg E, Allowed A₀ N → Often ν d (count k) (Tall C A₀ k q)

omit [BorelSpace E] in
lemma Stable.init (C : Chamber E ξ R) : Stable C N 0 d ν q :=
  fun _ _ => Often.trivial fun _ _ hi => (Nat.not_lt_zero _ hi).elim

lemma Next.predict_batch (H : Next C D e κ y) (hy : 0<y) (hν : 0<ν) (hk : k ≤ N)
    (hs : 0<k → (req κ y+ν*R)^2 ≤ 2*κ*q) (hd : d+2 ≤ finrank ℝ C.Pᗮ)
    (ht : Stable C N k d ν q) (ha : Allowed A₀ N) :
    Often ν d (count (k+1)) (fun T =>
      Tall D A₀ k q T ∧ Tiny ν e (C.Pᗮ.starProjection (issued D.fn A₀ k T))) := by
  apply ((ht _ ha).both (batch H.perp H.unit hd hν ha hk)).imp
  rintro T ⟨hu,hv,hw⟩
  obtain ⟨h,he⟩ := H.predict hy hν hu hs hv
  rw [he]
  exact ⟨h,hw⟩

end PL01.Family.Oracle.Ill.Roof
