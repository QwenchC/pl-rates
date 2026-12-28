import Papers.ScalarOps
/-! Order tests on successive powers encode the first quadrant without extra turns. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}
namespace Sector
variable {K t d s w h : ℝ} {m n : ℕ}

def Quarter (t : ℝ) := t∈Icc (0:ℝ) (π/2)
def RationalScale (K : ℝ) : Prop := 0<K ∧ ¬Irrational K
def Fold (K x y : ℝ) :=
  ∃ t, Quarter t ∧ Quarter (K*t) ∧ x=sin t ∧ y=sin (K*t)

lemma fraction (hK : RationalScale K) : ∃ m n : ℕ, 0<n ∧ K=(m:ℝ)/n := by
  obtain ⟨h,h'⟩ := hK
  obtain ⟨q,rfl⟩ := not_not.mp (show ¬¬ K∈Set.range (fun t : ℚ => (t:ℝ)) from h')
  have hn := (Rat.num_pos.mpr (Rat.cast_pos.mp h)).le
  refine ⟨q.num.toNat,q.den,q.den_pos,?_⟩
  change (q:ℝ)=_
  rw [Rat.cast_def]
  have he : ((q.num.toNat):ℝ)=(q.num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [he]

def powers (w : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => let p := powers w n
           (√(1-w^2)*p.1-w*p.2, √(1-w^2)*p.2+w*p.1)

lemma pow_spec (ht : Quarter t) (n : ℕ) :
    powers (sin t) n=(cos (n*t),sin (n*t)) := by
  have he : √(1-sin t^2)=cos t := by
    rw [← cos_arcsin,arcsin_sin (by linarith [ht.1,pi_pos]) ht.2]
  induction n with
  | zero => simp [powers]
  | succ n ih =>
    rw [powers,ih,he,Nat.cast_succ,add_mul,one_mul,cos_add,sin_add]
    simp only [Prod.mk.injEq];constructor <;> ring

def Within (w : ℝ) (n : ℕ) := ∀ i : Fin (n+1), 0≤(powers w i.val).1

lemma checked (h : Quarter t) (n : ℕ) : Within (sin t) n ↔ Quarter (n*t) := by
  have hn (k : ℕ) : 0≤(k:ℝ)*t := mul_nonneg (by positivity) h.1
  constructor
  · intro e
    refine ⟨hn n,?_⟩
    induction n with
    | zero => simp;positivity
    | succ n ih =>
      have he := ih (fun i => e i.castSucc)
      have hc := e (Fin.last (n+1))
      rw [pow_spec h,Fin.val_last] at hc
      by_contra! hg
      apply hc.not_gt (cos_neg_of_pi_div_two_lt_of_lt hg ?_)
      rw [Nat.cast_succ,add_mul];linarith [h.2,pi_pos]
  intro hc i
  rw [pow_spec h]
  apply cos_nonneg_of_mem_Icc
  refine ⟨by linarith [hn i.val,pi_pos],?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.isLt : (i.val:ℝ) ≤ n)
    h.1).trans hc.2

end Sector

end PL01.Family.RealSigns
