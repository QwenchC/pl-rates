import Papers.BerylScreen
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
variable {f g : (ι → ℝ) → ℝ} {P Q : (ι → ℝ) → Prop}

variable [Fintype κ₀]
namespace Test
def any {B : κ₀ → (ι → ℝ) → Prop} (p : ∀ i,Test (B i)) :
    Test (fun x => ∃ i,B i x) where
  run n q := decide (∃ i,(p i).run n q=true)
  valid n q x hx h := by
    obtain ⟨i,hi⟩ := of_decide_eq_true h
    exact ⟨i,(p i).valid n q x hx hi⟩
  tends q x hx h := by
    obtain ⟨i,hi⟩ := h
    exact ((p i).tends q x hx hi).mono fun n e => decide_eq_true ⟨i,e⟩

def all {B : κ₀ → (ι → ℝ) → Prop} (p : ∀ i,Test (B i)) :
    Test (fun x => ∀ i,B i x) where
  run n q := decide (∀ i,(p i).run n q=true)
  valid n q x hx h i := (p i).valid n q x hx (of_decide_eq_true h i)
  tends q x hx h :=
    (eventually_all.mpr (fun i => (p i).tends q x hx (h i))).mono fun _ e => decide_eq_true e

def known (P : Prop) [Decidable P] : Test (ι:=ι) (fun _ => P) where
  run _ _ := decide P
  valid _ _ _ _ h := of_decide_eq_true h
  tends _ _ _ h := Eventually.of_forall fun _ => decide_eq_true h

def violation {B : κ₀ → (ι → ℝ) → Prop} (p : ∀ i, Test (fun x => ¬B i x)) :
    Test (fun x => ¬∀ i,B i x) := (any p).cast fun _ => not_forall.symm

def split (p : Test (fun x => ¬P x)) (q : Test (fun x => ¬Q x)) :
    Test (fun x => ¬(P x ∧ Q x)) := (p.or q).cast (fun _ => by tauto)

def implies (p : Test (fun x => ¬P x)) (q : Test Q) : Test (fun x => P x → Q x) :=
  (p.or q).cast (fun _ => by tauto)
end Test

namespace Pipe
@[macro_inline] def nle (p : Pipe f) (r : Pipe g) : Test (fun x => ¬f x≤g x) :=
  (r.lt p).cast fun _ => not_le.symm

@[macro_inline] def sum {B : κ₀ → (ι → ℝ) → ℝ} (p : ∀ i,Pipe (B i)) :
    Pipe (fun x => ∑ i,B i x) where
  run n q := ⟨∑ i,((p i).run n q).low,∑ i,((p i).run n q).high⟩
  valid n q x hx := by
    simp only [Window.holds,Rat.cast_sum]
    exact ⟨sum_le_sum (fun i _ => ((p i).valid n q x hx).1),
      sum_le_sum (fun i _ => ((p i).valid n q x hx).2)⟩
  tends q x hx := by
    simp only [Window.exactAt,Rat.cast_sum]
    exact ⟨tendsto_finsetSum _ (fun i _ => ((p i).tends q x hx).1),
      tendsto_finsetSum _ (fun i _ => ((p i).tends q x hx).2)⟩
end Pipe

end PL01.Family.Coin.Noise.Compute
