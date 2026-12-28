import Papers.SpireScale
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}

def Cold (M : Mat N) (A : Jet (Ix N)) : Prop :=
  A.v=(launch M).v ∧ A.L=1/Saddle.speed M ∧
  (∀ i,A.first i=A.len*Saddle.coef M Finset.univ i) ∧
  (∀ i j,A.second i j=A.len*Saddle.speed M*Saddle.coef M Finset.univ i*Saddle.coef M Finset.univ j)

lemma Cold.init (M : Mat N) : Cold M (launch M) := by simp [Cold,launch]

lemma Cold.after (h : Cold M A) (hp : 0<Saddle.speed M) (J : Finset (Ix N)) (x : ℝ) :
    Cold M (fly M 0 J A x) := by
  simp only [Cold,fly,mean_flat,moment_flat,zero_mul,add_zero,one_mul,rot_flat,dilation,div_one,
    h.1,h.2.1,h.2.2.1,h.2.2.2,launch]
  refine ⟨trivial,trivial,?_,?_⟩
  · intro i
    field_simp
  intro i j
  field_simp

lemma Cold.run (h : Cold M A) (hp : 0<Saddle.speed M) (J : Finset (Ix N)) (X : Row N)
    (xs : List (Ix N)) :
    Cold M (Saddle.run M 0 J A X xs) := by
  induction xs generalizing J A with
  | nil => exact h
  | cons i is ih =>
    rw [run_cons]
    exact ih (h.after hp _ _) _

lemma peak_piece_pos (hu : ∀ i,0<U i) {F : Finset (Ix N)} (hf : F.Nonempty)
    (hH : ∀ i∈F,0<H i) (w : Word F) :
    0<peak (piece U w H) w.val := by
  have hh (i) (hi : i∈F) : 0<piece U w H i := by
    rw [piece,ite_eq_left hi]
    have h₁ : 0<∑ j,U j*minor w H i j := by
      refine sum_pos' (fun j _ => mul_nonneg (hu j).le ?_) ⟨i,mem_univ i,
        mul_pos (hu i) (by simp [minor,hi,hH _ hi])⟩
      unfold minor
      split_ifs with hj
      · exact (hH _ hj).le
      · exact (hH _ hi).le
      exact le_rfl
    exact sqrt_pos.mpr (div_pos (by positivity) (sum_pos (fun j _ => hu _) univ_nonempty))
  have e : w.val≠[] := by
    obtain ⟨i,hi⟩ := hf
    have hm := (w.mem i).mpr hi
    rintro h
    rw [h] at hm
    exact List.not_mem_nil hm
  cases he : w.val with
  | nil => exact (e he).elim
  | cons i is => exact hh i ((w.mem i).mp (by rw [he];exact List.mem_cons_self))

end PL01.Family.Coin.Fixed.Core.Star
