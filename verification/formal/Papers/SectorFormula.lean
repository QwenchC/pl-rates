import Papers.AnglePowers
/-! Eliminating rational angle multiplication over any real coefficient ring. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}
namespace Sector
variable {K t d s w h : ℝ} {m n : ℕ}

def formula (m n : ℕ) (x y : ℝ) := ∃ w : ℝ, 0≤w ∧ w≤1 ∧ Within w m ∧ Within w n ∧
  x=(powers w n).2 ∧ y=(powers w m).2

lemma fold_iff (hn : 0<n) (h : K=(m:ℝ)/n) : Fold K x y ↔ formula m n x y := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · rintro ⟨t,ht,hs,rfl,rfl⟩
    have he : Quarter (t/n) := ⟨div_nonneg ht.1 (by positivity),(div_le_self ht.1 hn').trans ht.2⟩
    have e : (m:ℝ)*(t/n)=K*t := by rw [h];ring
    refine ⟨sin (t/n),sin_nonneg_of_nonneg_of_le_pi he.1 (by linarith [he.2,pi_pos]),
      sin_le_one _,?_,?_,?_,?_⟩ <;>
      simp only [checked he,pow_spec he,e,mul_div_cancel₀ _ (by positivity : (n:ℝ)≠0)] <;> assumption
  rintro ⟨w,ha,hb,hc,hd,rfl,rfl⟩
  let t := arcsin w
  have ht : Quarter t := ⟨arcsin_nonneg.mpr ha,arcsin_le_pi_div_two _⟩
  have hw : w=sin t := (sin_arcsin (by linarith) hb).symm
  have he : K*(n*t)=m*t := by rw [h];field_simp
  rw [hw,checked ht] at hc hd
  exact ⟨n*t,hd,he.symm ▸ hc,by rw [hw,pow_spec ht],by rw [hw,pow_spec ht,he]⟩

lemma powers_scalar (h : Scalar L R f) (n : ℕ) :
    Scalar L R (fun z => (powers (f z) n).1) ∧ Scalar L R (fun z => (powers (f z) n).2) := by
  induction n with
  | zero => exact ⟨.one,.zero⟩
  | succ n ih =>
    have hs := (Scalar.one.sub (h.pow 2)).sqrt
    exact ⟨(hs.mul ih.1).sub (h.mul ih.2),(hs.mul ih.2).add (h.mul ih.1)⟩

lemma within_good (h : Scalar L R f) (n : ℕ) : Good L R (fun z => Within (f z) n) :=
  Good.every (A:=fun z (i : Fin (n+1)) => 0≤(powers (f z) i.val).1)
    fun i => Scalar.zero.le (powers_scalar h i.val).1

theorem fold_good (hK : RationalScale K) (h : Scalar L R f) (k : Scalar L R g) :
    Good L R (fun z => Fold K (f z) (g z)) := by
  obtain ⟨m,n,hn,e⟩ := fraction hK
  simp only [fold_iff hn e,formula]
  apply Good.ex
  have hv := Scalar.snd L R
  exact (Scalar.zero.le hv).both ((hv.le .one).both ((within_good hv m).both
    ((within_good hv n).both ((h.fst.eq (powers_scalar hv n).2).both
    (k.fst.eq (powers_scalar hv m).2)))))

end Sector

end PL01.Family.RealSigns
