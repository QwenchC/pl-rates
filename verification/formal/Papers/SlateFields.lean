import Papers.SlateFrame
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}
variable {L₀ : Frame A} {M N : ℂ → ℂ} {f₀ g₀ : ℝ}

noncomputable def realPhi (q : ℕ) (v : ℝ) :=
  ∑' i,(-v)^i/(↑(2*(i+q)+1:ℕ):ℝ)

lemma Link.quot (H : Link L₀ X M f₀) (H' : Link L₀ Y N g₀) (V : Correct A L₀.z L₀.u Z γ) :
    Link L₀ (A.quot X Y Z) (fun t => M t/N t) (f₀/g₀) := by
  intro he
  have h := he
  simp only [Grid.quot,Grid.inflate,Grid.sub,Grid.mul,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,⟨⟨⟨hx,⟨⟨⟨hy,_⟩,_⟩,_⟩⟩,_⟩,_⟩⟩,hl⟩ := h
  obtain ⟨_,d,r⟩ := H hx
  obtain ⟨e,d',r'⟩ := H' hy
  exact ⟨H.correct.quot L₀.sm L₀.dom H'.correct V he,
    d.div d' (e.ne_zero L₀.sm L₀.dom hl),fun f => by simp only [r f,r' f,ofReal_div]⟩

lemma sqrt_real {a : ℝ} (ha : 0<a) : Complex.sqrt (a:ℂ)=(Real.sqrt a:ℂ) := by
  open ComplexOrder in
    simpa using Complex.sqrt_of_nonneg (show (0:ℂ)≤a from (RCLike.ofReal_nonneg (K:=ℂ)).mpr ha.le)

lemma Link.root (H : Link L₀ X M f₀) (V : Correct A L₀.z L₀.u Y γ) :
    Link L₀ (A.root X Y) (fun t => Complex.sqrt (M t)) (Real.sqrt f₀) := by
  intro he
  have h := he
  simp only [Grid.root,Grid.inflate,Grid.sub,Bool.and_eq_true,decide_eq_true_eq] at h
  have hx : X.ok=true := h.1.1.1.2.1.1.1
  obtain ⟨e,d,r⟩ := H hx
  have hr := e.pos_re L₀.sm L₀.dom h.1.2
  refine ⟨H.correct.root L₀.sm L₀.dom V he,
    (Complex.differentiableAt_sqrt (Or.inl hr)).comp _ d,?_⟩
  intro hh
  rw [r hh,Complex.ofReal_re] at hr
  simp only [r hh,sqrt_real hr]

lemma Link.phi (H : Link L₀ X M f₀) (q n : ℕ) :
    Link L₀ (A.phi X q n) (fun t => phi q (M t)) (realPhi q f₀) := by
  intro he
  have h := he
  simp only [Grid.phi,Jet.enlarge,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨e,d,r⟩ := H h.2.1
  have hs := (e.small L₀.dom h.2.2).trans_lt (by norm_num : (1:ℝ)/2<1)
  exact ⟨H.correct.phi L₀.sm L₀.dom q n he,(phi_diff q hs).comp _ d,
    fun hh => by simp only [r hh,phi_real,realPhi]⟩

end PL01.Family.TwoQuery.Slate
