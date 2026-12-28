import Papers.BerylPipe
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}

structure Test (P : (ι → ℝ) → Prop) where
  run : ℕ → (ι → ℚ) → Bool
  valid : ∀ n q x,Near n q x → run n q=true → P x
  tends : ∀ q x,Tracks q x → P x → ∀ᶠ n in net,run n (q n)=true

variable {f g : (ι → ℝ) → ℝ} {P Q : (ι → ℝ) → Prop}

lemma orB {t s : Bool} : (t || s)=true ↔ t=true ∨ s=true := by simp
lemma andB {t s : Bool} : (t && s)=true ↔ t=true ∧ s=true := by simp

namespace Pipe
@[macro_inline] def lt (p : Pipe f) (r : Pipe g) : Test (fun x => f x<g x) where
  run n q := decide ((p.run n q).high<(r.run n q).low)
  valid n q x hx h := lt_of_le_of_lt (p.valid n q x hx).2
    ((show ((p.run n q).high:ℝ)<(r.run n q).low from by
       exact_mod_cast of_decide_eq_true h).trans_le (r.valid n q x hx).1)
  tends q x hx h := by
    obtain ⟨z,hz,hw⟩ := exists_between h
    filter_upwards [(p.tends _ _ hx).2.eventually (gt_mem_nhds hz),
      (r.tends _ _ hx).1.eventually (lt_mem_nhds hw)] with i hi hj
    apply decide_eq_true
    exact_mod_cast lt_trans hi hj

@[noinline] def checkEither (a b : Bool) : Bool := a || b

@[macro_inline] def ne (p : Pipe f) (r : Pipe g) : Test (fun x => f x≠g x) where
  run n q := checkEither ((p.lt r).run n q) ((r.lt p).run n q)
  valid n q x hx h := by
    rcases orB.mp h with h|h
    · exact ((p.lt r).valid _ _ _ hx h).ne
    exact ((r.lt p).valid _ _ _ hx h).ne'
  tends q x hx h := by
    rcases lt_or_gt_of_ne h with h|h
    · exact ((p.lt r).tends _ _ hx h).mono fun _ e => orB.mpr (Or.inl e)
    exact ((r.lt p).tends _ _ hx h).mono fun _ e => orB.mpr (Or.inr e)
end Pipe

namespace Test
@[macro_inline] def cast (p : Test P) (h : ∀ x,P x ↔ Q x) : Test Q where
  run := p.run
  valid n q x hx v := (h x).mp (p.valid n q x hx v)
  tends q x hx h₀ := p.tends q x hx ((h x).mpr h₀)

def and (p : Test P) (r : Test Q) : Test (fun x => P x ∧ Q x) where
  run n q := Bool.and (p.run n q) (r.run n q)
  valid n q x hx h :=
    ⟨p.valid n q x hx (andB.mp h).1,r.valid _ _ _ hx (andB.mp h).2⟩
  tends q x hx h := ((p.tends q x hx h.1).and (r.tends _ _ hx h.2)).mono
    fun _ e => andB.mpr e
def or (p : Test P) (r : Test Q) : Test (fun x => P x ∨ Q x) where
  run n q := Bool.or (p.run n q) (r.run n q)
  valid n q x hx h := (orB.mp h).imp (p.valid _ _ _ hx) (r.valid _ _ _ hx)
  tends q x hx h := by
    rcases h with h|h
    · exact (p.tends _ _ hx h).mono fun _ e => orB.mpr (Or.inl e)
    exact (r.tends _ _ hx h).mono fun _ e => orB.mpr (Or.inr e)
end Test

end PL01.Family.Coin.Noise.Compute
