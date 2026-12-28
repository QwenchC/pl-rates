import Papers.TwinMotion
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X₀ Y₀ : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {X Y : Panel N} {R₀ : Device N k}

def baseEnergy (P : Panel N) := 1/(2*Saddle.mass P.1)
def correction (R : Device N k) (x : Laboratory N) :=
  Saddle.speed x.2.1*cap R x+x.1*cap R x^2/2

lemma values_split (h : Usable R₀ δ X) :
    height R₀ (δ,X)=baseEnergy X+δ*correction R₀ (δ,X) := by
  have hm := h.1.arc.choose_spec.mass_pos
  have he : Saddle.speed X.1^2/2=baseEnergy X := by
    unfold Saddle.speed baseEnergy
    rw [div_pow,sq_sqrt hm.le]
    ring
  rw [time_cap _ _ h,←he,timeCap,correction]
  ring

lemma part_identity (hs : symm M) (hr : Saddle.regular M Finset.univ)
    (ht : Saddle.regular (M+t • D) Finset.univ) :
    Saddle.mass (M+t • D)=Saddle.mass M-t*form D (weightsAt M) (weightsAt (M+t • D)) := by
  let W := weightsAt (M+t • D)
  have hx : form M (weightsAt M) W + t*form D (weightsAt M) W=Saddle.mass M := by
    have hw (i) : act (M+t • D) W i=1 := ht.active (mem_univ _)
    change _ = ∑ i,weightsAt M i
    rw [form,form,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi : act M W i+t*act D W i=1 := by
      rw [←hw i]
      simp only [act,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,mul_sum,sum_add_distrib]
    linear_combination weightsAt M i*hi
  have hf : form M (weightsAt M) W=Saddle.mass (M+t • D) := by
    rw [hs.flip,form]
    have hv (i) : act M (weightsAt M) i=1 := hr.active (mem_univ _)
    simp only [hv,mul_one]
    rfl
  rw [hf] at hx
  exact eq_sub_of_add_eq hx

lemma base_d (h : symm X.1) (hr : Saddle.regular X.1 Finset.univ)
    (hp : 0<Saddle.mass X.1) (Y : Panel N) :
    HasDerivAt (fun t : ℝ => baseEnergy (X+t • Y)) (linearCash N (bill0 X.1) Y) 0 := by
  let Q := fun t : ℝ => X.1+t • Y.1
  have hQ : ContDiffAt ℝ ω Q 0 := by unfold Q;fun_prop
  have hx : Q 0=X.1 := by simp [Q]
  have he : Saddle.regular (Q 0) Finset.univ := by rw [hx];exact hr
  have hc : ContDiffAt ℝ ω (fun t => weightsAt (Q t)) 0 := coef_cda hQ he
  have hu : ContDiffAt ℝ ω (fun t => form Y.1 (weightsAt X.1) (weightsAt (Q t))) 0 := by
    unfold form act
    fun_prop
  have hd : HasDerivAt (fun t => Saddle.mass (Q t)) (-form Y.1 (weightsAt X.1) (weightsAt X.1)) 0 := by
    have h₁ := ((hasDerivAt_id' (0:ℝ)).mul (hu.differentiableAt (by simp)).hasDerivAt).const_sub
      (Saddle.mass X.1)
    simp only [hx,one_mul,zero_mul,add_zero] at h₁
    apply h₁.congr_of_eventuallyEq
    filter_upwards [he.event hQ] with t ht
    exact part_identity h hr ht
  have hpos : 2*Saddle.mass (Q 0)≠0 := by rw [hx];positivity
  rw [cash_flat]
  convert! (hasDerivAt_const (0:ℝ) (1:ℝ)).div (hd.const_mul 2) hpos using 1
  simp only [hx,weightsAt,zero_mul,one_mul,zero_sub]
  field_simp

end PL01.Family.Coin.Fixed.Core.Star
