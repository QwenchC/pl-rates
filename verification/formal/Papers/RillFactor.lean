import Papers.RillActual
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}
variable {T U P Q R S H : ℝ*}
variable {E : ℕ → Type} [∀ n,NormedAddCommGroup (E n)] [∀ n,InnerProductSpace ℝ (E n)]
  {f g l₁ l₂ : ∀ n,E n}

lemma Lim.divdot (u : Lim (len f)) (v : Lim (len g/S)) (hs : 0≤S) :
    Lim (f ⬝ g/S) := by
  refine (u.mul v).of_abs ?_
  rw [abs_div,abs_of_nonneg hs,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (dot_le f g) hs

lemma Lim.dotdiv (u : Lim (len f/S)) (v : Lim (len g)) (hs : 0≤S) :
    Lim (f ⬝ g/S) := by rw [dot_sym];exact v.divdot u hs

lemma Lim.pairdiv (u : Lim (len f/S)) (v : Lim (len g/S)) :
    Lim (f ⬝ g/S^2) := by
  refine (u.mul v).of_abs ?_
  rw [abs_div,abs_of_nonneg (sq_nonneg S),div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_right (dot_le f g) (sq_nonneg _)

lemma Lim.down (u : Lim (P/S^2)) (hs : Near S 0) (hp : 0<S) :
    Near (P/S) 0 := by
  apply (u.small' hs).also
  field_simp

lemma Lim.erase (u : Lim (P/S)) (hs : Near S 0) (hp : 0<S) :
    Near P 0 := by
  apply (u.small' hs).also
  rw [div_mul_cancel₀ _ hp.ne']

lemma Lim.cut (u : Lim T) (hs : 0<S) (h : |P|≤T*S) : Lim (P/S) := by
  apply u.of_abs
  rwa [abs_div,abs_of_pos hs,div_le_iff₀ hs]

lemma Lim.part (u : Lim T) (hs : 0<S) (hp : 0≤P) (h : P≤T*S) : Lim (P/S) :=
  u.cut hs (by rwa [abs_of_nonneg hp])

lemma Lim.tri (u : Lim T) (hs : 0<S) (hp : 0≤P) (h : P≤T*S^2) :
    Lim (P/S^2) := u.part (sq_pos_of_pos hs) hp h

lemma Lim.tilt (u : Lim (P/S)) (hs : Near S 0) : Near (P^2/S) 0 := by
  by_cases h : S=0
  · simp only [h,div_zero];exact zero
  exact (((u.pow 2).small' hs).also (by field_simp))

lemma Lim.of_div (u : Lim (P/S)) (h : Lim S) (hs : 0<S) : Lim P :=
  (u.mul h).also (div_mul_cancel₀ _ hs.ne')

lemma Lim.lower (v : Lim P) (hu : T≤P) (hv : 0≤T) : Lim T := v.of_nn hv hu

omit [∀ n,InnerProductSpace ℝ (E n)] in
lemma Lim.square (u : Lim (len f/S)) : Lim (len f^2/S^2) := by
  rw [←div_pow]
  exact u.pow 2

end PL01.Family.Coin.Noise.OracleGame.Micro
