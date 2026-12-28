import Family.IPSegment
/-! Evaluating the elementary primitive, including the vertical tangent. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

namespace PairTest
open intervalIntegral

variable {s t q k G H J W b : ℝ}

def curve (H J z : ℝ) := H*z+J*ordinate z

def primitive (H J z : ℝ) :=
  H*z^2/2+J*((arcsin z+z*ordinate z)/2)

lemma prim_deriv (H J : ℝ) (hs : 0 < s) (hs' : s < 1) :
    HasDerivAt (primitive H J) (curve H J s) s := by
  have hp : 0 < 1-s^2 := by nlinarith
  have hc := Real.hasDerivAt_arcsin (x:=s) (by linarith) (ne_of_lt hs')
  have hx : HasDerivAt (fun z : ℝ => z^2) (2*s) s := by
    convert! (hasDerivAt_id' s).pow 2 using 1;norm_num
  have hy : HasDerivAt ordinate (-(2*s)/(2*ordinate s)) s :=
    (hx.const_sub 1).sqrt hp.ne'
  have hh := (((hx.const_mul H).div_const 2).add
    (((hc.add ((hasDerivAt_id' s).mul hy)).div_const 2).const_mul J))
  convert! hh using 1
  unfold curve ordinate
  have ho := sqrt_pos_of_pos hp
  field_simp
  linarith only [congrArg (fun x => J*x) (sq_sqrt hp.le)]

lemma prim_int (H J : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (∫ r in s..t, curve H J r)=primitive H J t - primitive H J s := by
  have h1 : Continuous (primitive H J) := by unfold primitive ordinate;fun_prop
  have h2 : Continuous (curve H J) := by unfold curve ordinate;fun_prop
  exact integral_eq_sub_of_hasDerivAt_of_le hst h1.continuousOn
    (fun _ h => prim_deriv H J (hs.trans_lt h.1) (h.2.trans_le ht)) (h2.intervalIntegrable s t)

def split (q u k : ℝ) := max q (min 1 (u/k))

def evalArc (H J u k q : ℝ) :=
  let d := split q u k
  (d-q)*curve H J u+k⁻¹*(primitive H J k-primitive H J (k*d))

lemma closed_int (H J u : ℝ) (hk : 0 < k) (hk' : k ≤ 1) (hq : q ∈ Icc (0:ℝ) 1) :
    (∫ r in q..1, curve H J (max u (k*r)))=evalArc H J u k q := by
  let d := split q u k
  let f := fun r => curve H J (max u (k*r))
  have hd : q ≤ d := le_max_left _ _
  have hd' : d ≤ 1 := max_le hq.2 (min_le_left _ _)
  have hc : Continuous f := by unfold f curve ordinate;fun_prop
  have lo : (∫ r in q..d, f r)=(d-q)*curve H J u := by
    rcases hd.eq_or_lt with eq|lt
    · rw [eq,integral_same,sub_self,zero_mul]
    rw [←smul_eq_mul,←integral_const]
    apply integral_congr
    rw [uIcc_of_le hd]
    intro r h
    have h1 : min 1 (u/k) > q := (lt_max_iff.mp lt).resolve_left (lt_irrefl _)
    have h2 : d ≤ u/k := max_le (h1.le.trans (min_le_right _ _)) (min_le_right _ _)
    have h3 := (le_div_iff₀ hk).mp (h.2.trans h2)
    dsimp only [f]
    rw [max_eq_left (by linarith only [h3] : k*r ≤ u)]
  have hi : (∫ r in d..1, f r)=(∫ r in d..1, curve H J (k*r)) := by
    rcases hd'.eq_or_lt with eq|lt
    · rw [eq,integral_same,integral_same]
    apply integral_congr
    rw [uIcc_of_le hd']
    intro r h
    have h1 : min 1 (u/k) ≤ d := le_max_right _ _
    have h2 : u/k ≤ d := (min_le_iff.mp h1).resolve_left (not_le.mpr lt)
    have h3 := (div_le_iff₀ hk).mp (h2.trans h.1)
    dsimp only [f]
    rw [max_eq_right (by linarith only [h3] : u ≤ k*r)]
  change (∫ r in q..1, f r)=_
  rw [←integral_add_adjacent_intervals (hc.intervalIntegrable q d)
    (hc.intervalIntegrable d 1),lo,hi,integral_comp_mul_left (curve H J) hk.ne',
    mul_one,smul_eq_mul,prim_int H J (mul_nonneg hk.le (hq.1.trans hd))
      (by nlinarith only [hk,hd']) hk']
  rfl

def score (x y : Site E) (a : ℝ) :=
  let R := x.radius a
  let b := a*R
  let q := min 1 (‖chord x.g y.g (bar x.g y.g)‖/b)
  let H := ⟪x.g,y.g⟫/‖x.g‖
  q^2*(b*R/2) + R*evalArc H (√(‖y.g‖^2-H^2)) (H/‖y.g‖) (b/‖x.g‖) q

def checkPair (a : ℝ) (x y : Site E) : Prop :=
  0 ≤ x.rest ∧ a*x.radius a ≤ ‖x.g‖ ∧ y.test 0 x.y ≤ score x y a

omit [CompleteSpace E] in
lemma eval_profile {g w : E} (hb : 0 < b) (hg : b ≤ ‖g‖) (hq : q ∈ Icc (0:ℝ) 1) :
    (∫ r in q..1, profile g w b r)=
      evalArc (⟪g,w⟫/‖g‖) (√(‖w‖^2-(⟪g,w⟫/‖g‖)^2)) ((⟪g,w⟫/‖g‖)/‖w‖) (b/‖g‖) q := by
  have hp := hb.trans_le hg
  rw [←closed_int _ _ _ (div_pos hb hp) ((div_le_one hp).mpr hg) hq]
  apply integral_congr
  intro r _
  simp only [profile,rate,height,curve,div_mul_eq_mul_div]

omit [CompleteSpace E] in
lemma check_iff {a : ℝ} (ha : 0 < a) (x y : Site E) :
    scalar a x y ↔ checkPair a x y := by
  dsimp only [scalar,checkPair]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  unfold score budget
  dsimp only
  rcases (Site.radius_nn x a).eq_or_lt with e|p
  · simp [←e]
  have hb := mul_pos ha p
  have hq : min 1 (‖chord x.g y.g (bar x.g y.g)‖/(a*x.radius a)) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg (norm_nonneg _) hb.le),min_le_left _ _⟩
  rw [eval_profile hb h hq]

/-- One projection onto the gradient segment and two arcsines per
ordered pair. All divisions by zero are interpreted as zero. -/
theorem closed_test {p : ℝ} (hp : 0 < p) (hp' : p < 1) (x y : Site E) :
    (∃ F : Smooth E, Realizes F p 0 {x,y}) ↔
    checkPair (p/(1-p)) x y ∧ checkPair (p/(1-p)) y x := by
  have ha := div_pos hp (sub_pos.mpr hp')
  rw [criterion hp hp',check_iff ha,check_iff ha]
