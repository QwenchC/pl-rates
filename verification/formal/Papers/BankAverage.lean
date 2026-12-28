import Papers.BankTangent
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave

lemma gamma_neg (ℓ z : ℝ) : gamma ℓ (-z)=gamma ℓ z := by rw [gamma,gamma,w_even,v_even]

lemma avg_lower (hl : 0≤ℓ) (D : B.Radial ∨ B.Straight) (ht : t∈B.arcSet) :
    R ℓ B.z*B.S (-B.z)+(t+B.z)*Mirror.origin B*((gamma ℓ B.z+gamma ℓ t)/2)
      ≤ R ℓ t*B.S t := by
  rcases ht.1.eq_or_lt with e|e
  · rw [← e,R_even,neg_add_cancel,zero_mul,zero_mul,add_zero]
  let d := (gamma ℓ t-gamma ℓ (-B.z))/(t- -B.z)
  have sub : Icc (-B.z) t ⊆ B.arcSet := Icc_subset_Icc_right ht.2
  have h := compare_derivs e.le (f':=fun x => (gamma ℓ (-B.z)+d*(x- -B.z))*Mirror.origin B)
    (g':=fun x => gamma ℓ x*P ℓ B.S B.F x)
    (fun x _ => primitive_d (-B.z) (gamma ℓ (-B.z)) (Mirror.origin B) d x)
    (g:=fun x => R ℓ x*B.S x) (fun _ hx => B.run.rsd (B.run.inside_arc (sub hx)))
    (fun x hx => mul_le_mul (roof_chord hl B.run.lt B.run.left (B.run.inside_arc ht) e hx)
      (B.run.end_P (sub hx)) (Mirror.origin_pos D).le (gp B.run.lt (B.run.inside_arc (sub hx))).le)
  have he : d*(t- -B.z)=gamma ℓ t-gamma ℓ (-B.z) :=
    div_mul_cancel₀ _ (sub_pos.mpr e).ne'
  unfold primitive at h
  rw [R_even,gamma_neg] at h
  rw [gamma_neg] at he
  linear_combination h - (t+B.z)*Mirror.origin B/2*he

lemma mid_in (ht : t∈B.arcSet) : (t-B.z)/2∈B.arcSet :=
  ⟨by linarith only [ht.1],by linarith only [ht.1,ht.2]⟩

lemma avg_upper (hl : 0≤ℓ) (D : B.Radial ∨ B.Straight) (ht : t∈B.arcSet) :
    R ℓ t*B.S t ≤ R ℓ B.z*B.S (-B.z)+(t+B.z)*P ℓ B.S B.F t*gamma ℓ ((t-B.z)/2) := by
  let a := (t-B.z)/2
  obtain ⟨d,hd⟩ := roof hl B.run.lt (B.run.inside_arc (mid_in ht))
  have sub : Icc (-B.z) t ⊆ B.arcSet := Icc_subset_Icc_right ht.2
  have h := compare_derivs ht.1 (f:=fun x => R ℓ x*B.S x)
    (f':=fun x => gamma ℓ x*P ℓ B.S B.F x) (g':=fun x => (gamma ℓ a+d*(x-a))*P ℓ B.S B.F t)
    (fun _ hx => B.run.rsd (B.run.inside_arc (sub hx)))
    (fun x _ => primitive_d a (gamma ℓ a) (P ℓ B.S B.F t) d x)
    (fun x hx => mul_le_mul (hd x (B.run.inside_arc (sub hx)))
      (B.run.high (sub hx) ht hx.2).2.2 ((Mirror.origin_pos D).le.trans (B.run.end_P (sub hx)))
      ((gp B.run.lt (B.run.inside_arc (sub hx))).le.trans (hd x (B.run.inside_arc (sub hx)))))
  unfold primitive a at h
  rw [R_even] at h
  linarith only [h]

end PL01.Family.PG.Transfer.Seed.Bank
