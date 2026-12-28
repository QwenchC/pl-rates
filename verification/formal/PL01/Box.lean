import PL01.Envelope
/-! A smooth convex global PL function exceeding the strongly convex rate. -/
open Set
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Box
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def H (s : ℝ) : ℝ := 9/16 * (1-s)^2
def A (y : ℝ) : ℝ := 9/16 + 4*y
def root (s : ℝ) : ℝ := (H s - 9/16)/4
def S : Set (Plane × ℝ) := {u |
  u.1 0 ∈ Icc (0:ℝ) 1 ∧ u.1 1 ∈ Icc (-1:ℝ) 1 ∧ A (u.1 1) ≤ u.2 ∧
  2*H (u.1 0) - A (u.1 1) ≤ u.2}

theorem cvxH (s t u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1) :
    H (u*s+v*t) ≤ u*H s + v*H t := by
  unfold H
  have h : v = 1-u := by linarith
  subst v
  nlinarith only [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (s-t))]

theorem cvxS : Convex ℝ S := by
  intro x hx y hy u v hu hv he
  obtain ⟨hs,ht,hA,hB⟩ := hx
  obtain ⟨hs',ht',hA',hB'⟩ := hy
  simp only [S,mem_ofPred,Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have h : A (u*x.1 1 + v*y.1 1) = u*A (x.1 1)+v*A (y.1 1) := by
    unfold A
    linarith
  refine ⟨convex_Icc (0:ℝ) 1 hs hs' hu hv he, convex_Icc (-1:ℝ) 1 ht ht' hu hv he, ?_, ?_⟩
  · rw [h]
    exact add_le_add (mul_le_mul_of_nonneg_left hA hu) (mul_le_mul_of_nonneg_left hA' hv)
  · rw [h]
    linarith only [cvxH (x.1 0) (y.1 0) u v hu hv he,
      mul_le_mul_of_nonneg_left hB hu, mul_le_mul_of_nonneg_left hB' hv]

def graph (r : ℝ × ℝ) : Plane × ℝ :=
  (!₂[r.1,r.2], max (A r.2) (2*H r.1 - A r.2))

lemma att (x : Plane) : ∃ u ∈ S, IsMinOn (cost 0 x) S u := by
  let rect := Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have cc : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have ne : rect.Nonempty := ⟨(0,0),by norm_num [rect]⟩
  have ct : Continuous (fun p : ℝ × ℝ => (!₂[p.1,p.2] : Plane)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have c : Continuous (fun p => cost 0 x (graph p)) := by
    unfold cost energy graph H A
    simp only [zero_div, zero_mul, sub_zero]
    fun_prop
  obtain ⟨r, ⟨h1,h2⟩,h⟩ := cc.exists_isMinOn ne c.continuousOn
  refine ⟨graph r,⟨h1,h2,le_max_left _ _,le_max_right _ _⟩,isMinOn_iff.mpr ?_⟩
  intro v hv
  have hg := isMinOn_iff.mp h (v.1 0,v.1 1) ⟨hv.1,hv.2.1⟩
  refine hg.trans ?_
  have eq : (!₂[v.1 0,v.1 1] : Plane) = v.1 := by
    ext i
    fin_cases i <;> rfl
  simp only [cost,energy,graph,eq,zero_div,zero_mul,sub_zero]
  exact add_le_add_left (max_le hv.2.2.1 hv.2.2.2) _

def model : Lift Plane where
  S := S
  m := 0
  cap := by norm_num
  cvx := cvxS
  att := att

theorem H_bounds {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ H s ∧ H s ≤ 9/16 := by
  unfold H
  constructor
  · positivity
  · nlinarith [hs.1,hs.2]

lemma ON {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ((!₂[s,root s] : Plane),H s) ∈ S := by
  have hh := H_bounds hs
  refine ⟨hs,?_,?_,?_⟩
  · change -1 ≤ root s ∧ root s ≤ 1
    unfold root
    constructor <;> linarith
  · change A (root s) ≤ H s
    unfold root A
    linarith
  · change 2*H s-A (root s) ≤ H s
    unfold root A
    linarith

lemma at_root {u : Plane × ℝ} {g : Plane} (h : Support S 0 u g)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    u.2 + g 0 * (s-u.1 0) + g 1 * (root s-u.1 1) ≤ H s := by
  have e := h _ (ON hs)
  simp only [zero_smul, add_zero, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, PiLp.sub_apply, Pi.star_apply, star_trivial] at e
  change u.2 + ((s-u.1 0)*g 0 + (root s-u.1 1)*g 1) ≤ H s at e
  linarith

lemma ridge_pl {s c u v : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hc : H s ≤ c)
    (h : ∀ t ∈ Icc (0:ℝ) 1, c + u * (t-s) + v * (root t-root s) ≤ H t) :
    2*c ≤ u^2+v^2 := by
  have eq : c = H s := by linarith [show c ≤ H s by simpa using h s hs]
  subst c
  have hl : 0 ≤ (1-s) * (-u + (9/32)*(1-s)*v - (9/8)*(1-s)) := by
    apply along_line (C := H s * (1-v/4))
    intro t ht h1
    have hm : s+t*(1-s) ∈ Icc (0:ℝ) 1 := by
      constructor <;> nlinarith [hs.1,hs.2]
    have hh := h _ hm
    unfold root H at hh
    unfold H
    linarith only [hh]
  have hs' := hs.2
  rcases hs'.eq_or_lt with rfl | hlt
  · norm_num [H]
    positivity
  have hu := nonneg_of_mul_nonneg_right hl (sub_pos.mpr hlt)
  have hr : 0 ≤ 9/8 - (1+(9/32*(1-s))^2) := by nlinarith [hs.1]
  have hsq : (9/8*(1-s))^2 ≤ (-u+9/32*(1-s)*v)^2 :=
    pow_le_pow_left₀ (by nlinarith) (by linarith) 2
  unfold H
  linarith only [hsq,sq_nonneg (9/32*(1-s)*u+v),mul_nonneg hr
    (add_nonneg (sq_nonneg u) (sq_nonneg v))]

theorem pl_aux (u : Plane × ℝ) (hu : u ∈ S) (g : Plane) (hg : Support S 0 u g) :
    2*(1:ℝ)*energy 0 u ≤ ‖g‖^2 := by
  have hs := hu.1
  have hy := hu.2.1
  have h := at_root hg hs
  simp only [sub_self,mul_zero,add_zero] at h
  have hh := H_bounds hs
  have hv : u.2 ≤ 9/16+4 := by
    have hh1 := hg (graph (u.1 0, u.1 1)) ⟨hs,hy,le_max_left _ _,le_max_right _ _⟩
    have he : (graph (u.1 0,u.1 1)).1 = u.1 := by
      ext i
      fin_cases i <;> rfl
    rw [he,sub_self,inner_zero_right,add_zero] at hh1
    refine hh1.trans (max_le ?_ ?_) <;> unfold A <;> dsimp <;> linarith [hy.1,hy.2]
  simp only [energy,zero_div,zero_mul,sub_zero,mul_one,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rcases lt_trichotomy (u.1 1) (root (u.1 0)) with hl | he | hr
  · have hc := hu.2.2.2
    unfold A at hc
    generalize hn : root (u.1 0) = r at hl h
    unfold root at hn
    have hl' : (g 1 + 4) * (r-u.1 1) ≤ 0 := by linarith
    have hh' := nonpos_of_mul_nonpos_left hl' (sub_pos.mpr hl)
    nlinarith [sq_nonneg (g 0)]
  · apply ridge_pl hs
    · linarith [hu.2.2.1,hu.2.2.2]
    · intro t ht
      rw [← he]
      exact at_root hg ht
  · have hc := hu.2.2.1
    unfold A at hc
    generalize hn : root (u.1 0) = r at hr h
    unfold root at hn
    have hr' : (4-g 1) * (u.1 1-r) ≤ 0 := by linarith
    have hh' := nonpos_of_mul_nonpos_left hr' (sub_pos.mpr hr)
    nlinarith [sq_nonneg (g 0)]

theorem nonnegE (u : Plane × ℝ) (hu : u ∈ S) : 0 ≤ energy 0 u := by
  simp only [energy, zero_div, zero_mul, sub_zero]
  linarith [hu.2.2.1,hu.2.2.2,(H_bounds hu.1).1]

def x₀ : Plane := !₂[0,4]
def x₁ : Plane := !₂[0,-4/3]

theorem initial :
    model.grad x₀ = x₀ ∧ model.value x₀ = 137/16 := by
  let u : Plane × ℝ := (0,9/16)
  have hu : u ∈ model.S := by
    change u ∈ S
    norm_num [u,S,H,A]
  have hs : Support model.S model.m u (x₀-u.1) := by
    intro v hv
    change v ∈ S at hv
    have h := hv.2.2.1
    unfold A at h
    change 9/16 + ⟪x₀-(0 : Plane) + (0:ℝ) • (0 : Plane),v.1-0⟫ ≤ v.2
    norm_num [x₀,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
    linarith
  have h := model.hit x₀ hu hs
  refine ⟨by simpa [u] using h.1,h.2.trans ?_⟩
  change cost 0 x₀ u = _
  norm_num [cost,energy,u,x₀,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

lemma post_lower (v : Plane × ℝ) (hv : v ∈ S) : 721/720 ≤ cost 0 x₁ v := by
  have h := hv.2.2.1
  have h' := hv.2.2.2
  unfold A at h
  unfold H A at h'
  norm_num [cost,energy,x₁,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  linarith only [h,h',sq_nonneg (v.1 0-3/5),sq_nonneg (v.1 1)]

theorem counterexample :
    ∃ (f : Plane → ℝ) (g : Plane → Plane) (x : Plane),
      (∀ z, HasGradientAt f (g z) z) ∧
      (∀ z y, ‖g z - g y‖ ≤ ‖z-y‖) ∧ ConvexOn ℝ univ f ∧
      (∀ z, 0 ≤ f z) ∧ (∃ z, f z = 0) ∧
      (∀ z, 2*(1/2:ℝ)*f z ≤ ‖g z‖^2) ∧
      0 < f x ∧ 1/9 < (721/6165:ℝ) ∧
      721/6165 ≤ f (x - (4/3:ℝ) • g x) / f x := by
  refine ⟨model.value,model.grad,x₀, model.gradient,model.lip,
    model.convex_of_nonpos (by change (0:ℝ) ≤ 0; exact le_rfl),
    model.nonneg nonnegE,?_,?_,?_,by norm_num,?_⟩
  · let u : Plane × ℝ := (!₂[1,root 1],H 1)
    have h : u ∈ model.S := ON (by norm_num)
    have hmin := isMinOn_iff.mp (model.minimal u.1) u h
    have he : cost model.m u.1 u = 0 := by
      change cost 0 u.1 u = 0
      norm_num [cost,energy,u,H]
    exact ⟨u.1,le_antisymm (hmin.trans he.le) (model.nonneg nonnegE _)⟩
  · have h := model.pl (a:=1) (by norm_num) pl_aux
    norm_num at h ⊢
    exact h
  · rw [initial.2]
    norm_num
  · have hx : x₀ - (4/3:ℝ) • x₀ = x₁ := by
      ext i
      fin_cases i <;> norm_num [x₀,x₁]
    have hb : 721/720 ≤ model.value x₁ := post_lower (model.pt x₁) (model.mem x₁)
    rw [initial.1,hx,initial.2]
    linarith

#print axioms counterexample
end PL01.Box
