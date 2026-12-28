import Papers.Active
/-! Paper IV. Minimizing the support function on the circle produces a two-point
combination parallel to the minimizing normal. This avoids any polygon assumption. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

open Metric
variable {S : Set R2} {d n g : R2} {m : ℝ}


lemma zero_cross (hx : x ≤ 0) (hy : 0 ≤ y) :
    ∃ s ∈ Icc (0:ℝ) 1, (1-s)*x+s*y=0 := by
  have hf : ContinuousOn (fun s : ℝ => (1-s)*x+s*y) (Icc 0 1) := by fun_prop
  exact intermediate_value_Icc zero_le_one hf (show (0:ℝ) ∈ _ from
    ⟨by simp [hx],by simp [hy]⟩)

lemma square_perturb (hn : ‖n‖=1) (hd : ‖d‖=1) (ho : ⟪n,d⟫=0) (t : ℝ) :
    m ≤ m*‖n+t • d‖ + t^2*|m| := by
  have he : ‖n+t • d‖^2=1+t^2 := by
    rw [norm_add_sq_real,hn,norm_smul,hd,Real.norm_eq_abs,real_inner_smul_right,ho,mul_one,sq_abs]
    ring
  have h0 := norm_nonneg (n+t • d)
  have h1 : 1 ≤ ‖n+t • d‖ := by nlinarith [sq_nonneg t]
  have h2 : ‖n+t • d‖ ≤ 1+t^2 := by nlinarith
  rcases le_total 0 m with hm|hm
  · rw [abs_of_nonneg hm]
    nlinarith [mul_le_mul_of_nonneg_left h1 hm,mul_nonneg (sq_nonneg t) hm]
  rw [abs_of_nonpos hm]
  nlinarith [mul_le_mul_of_nonpos_left h2 hm]

lemma contact_dir (hs : IsCompact S) (h0 : S.Nonempty) (hn : ‖n‖=1)
    (hm : ∀ d : R2,peak S n*‖d‖ ≤ peak S d) (hd : ‖d‖=1) (ho : ⟪n,d⟫=0) :
    ∃ x ∈ S, ⟪n,x⟫=peak S n ∧ 0 ≤ ⟪d,x⟫ := by
  apply select_active (f:=fun x => ⟪n,x⟫) (g:=fun x => ⟪d,x⟫) (k:=|peak S n|) hs
    (by fun_prop) (by fun_prop) (fun x hx => under hs hx n)
  apply Eventually.of_forall
  intro t
  obtain ⟨x,hx,he⟩ := reaches hs h0 (n+t • d)
  refine ⟨x,hx,?_⟩
  have h := square_perturb (m:=peak S n) hn hd ho t
  rw [inner_add_left,real_inner_smul_left] at he
  linarith only [h,he,hm (n+t • d)]

def rot (n : R2) : R2 := !₂[-n 1,n 0]

lemma rot_unit (hn : ‖n‖=1) : ‖rot n‖=1 ∧ ⟪n,rot n⟫=0 := by
  constructor
  · have h : ‖rot n‖^2=‖n‖^2 := by rw [norm2,norm2]; simp [rot];ring
    nlinarith [norm_nonneg (rot n)]
  rw [dot];simp [rot];ring

lemma circle (hn : ‖n‖=1) (g : R2) :
    ‖g‖^2=⟪n,g⟫^2+⟪rot n,g⟫^2 := by
  have h : (n 0)^2+(n 1)^2=1 := by rw [← norm2,hn,one_pow]
  rw [norm2,dot,dot]
  change _ = _+(-n 1*g 0+n 0*g 1)^2
  linear_combination -((g 0)^2+(g 1)^2)*h

lemma pair_bottom (hs : IsCompact S) (h0 : S.Nonempty) (hn : ‖n‖=1)
    (hm : ∀ d : R2,peak S n*‖d‖ ≤ peak S d) (hc : PairBound S b) :
    b ≤ (peak S n)^2 := by
  obtain ⟨hd,ho⟩ := rot_unit hn
  obtain ⟨y,hy,ky,ly⟩ := contact_dir hs h0 hn hm hd ho
  obtain ⟨x,hx,kx,lx⟩ := contact_dir hs h0 hn hm (d:= -rot n)
    (by rw [norm_neg,hd]) (by rw [inner_neg_right,ho,neg_zero])
  rw [inner_neg_left,neg_nonneg] at lx
  obtain ⟨s,hs',hz⟩ := zero_cross lx ly
  have h := hc x hx y hy s hs'
  rw [circle hn,mix,inner_add_right,real_inner_smul_right,real_inner_smul_right,kx,ky,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,hz] at h
  linarith only [h]

theorem interior (hs : IsCompact S) (h0 : S.Nonempty) (hc : PairBound S b)
    (hg : ∀ d : R2, ⟪d,g⟫ ≤ peak S d) (hl : ‖g‖^2<b) :
    ∃ r : ℝ,0<r ∧ ∀ d : R2,r*‖d‖ ≤ peak S d := by
  obtain ⟨n,hn,hm⟩ := bottom hs h0
  have hb := pair_bottom hs h0 hn hm hc
  have ha := abs_real_inner_le_norm n g
  rw [hn,one_mul] at ha
  exact ⟨_,by nlinarith only [abs_le.mp ha,hg n,hb,hl,norm_nonneg g],hm⟩

end PL01.Family.PG.Fan
