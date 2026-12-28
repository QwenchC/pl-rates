import Papers.ActionCompare
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}


variable {S : ℝ → ℝ}

def inflate (b c M t : ℝ) : ℝ := M*Real.exp (c*(b-t))

lemma inflate_cont (b c M : ℝ) : Continuous (inflate b c M) := by unfold inflate;fun_prop

lemma inflate_der (b c M t : ℝ) :
    HasDerivAt (inflate b c M) (-c*inflate b c M t) t := by
  convert! ((((hasDerivAt_id' t).const_sub b).const_mul c).exp).const_mul M using 1
  unfold inflate
  ring

lemma inflate_one (hM : 1≤M) (hC : 0≤C) (ht : t≤b) : 1≤ inflate b C M t :=
  one_le_mul_of_one_le_of_one_le hM (Real.one_le_exp_iff.mpr
    (mul_nonneg hC (sub_nonneg.mpr ht)))

lemma inflate_upper (hM : 1≤M) (hC : 0≤C) (ht : a≤t) :
    inflate b C M t≤ inflate b C M a := by
  unfold inflate
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub (le_refl b) ht) hC)) (zero_le_one.trans hM)

lemma make_tube {d v : ℝ} (hd : 0≤d) (hc : 0≤C) (hM : 1≤M) (ht : t≤b) (hs : 0<S t)
    (hl : l ≤ C*S t) (hv : v≤(u+ℓ*l)*S t+C*S t) (hS : HasDerivAt S v t) :
    ∃ v', HasDerivAt (fun t => S t*inflate b (C*(1+d)+1) M t) v' t ∧
      v'<(u+ℓ*l)*(S t*inflate b (C*(1+d)+1) M t)-l*d := by
  let c := C*(1+d)+1
  have h1 := inflate_one hM (show 0≤c by unfold c;positivity) ht
  have h2 := zero_lt_one.trans_le h1
  refine ⟨_,hS.mul (inflate_der b c M t),?_⟩
  have ha := mul_le_mul_of_nonneg_right hv h2.le
  have hb := mul_le_mul_of_nonneg_right hl hd
  have hz := mul_le_mul_of_nonneg_left h1 (show 0≤C*S t*d by positivity)
  change v*inflate b c M t+S t*(-c*inflate b c M t)<
    (u+ℓ*l)*(S t*inflate b c M t)-l*d
  have hj : c=C*(1+d)+1 := rfl
  linarith only [ha,hb,hz,mul_pos hs h2,congrArg (fun a => a*S t*inflate b c M t) hj]
end PL01.Family.PG.Action
