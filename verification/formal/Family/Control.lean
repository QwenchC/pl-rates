import Family.Hinge
/-! A necessary gradient relation with dimension-free error controlled by the one-step deficit. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {d r w S t j Q W R : ℝ}


lemma delta_bound (F : Smooth E) (o : E) (W : ℝ)
    (h : TopQuad F o W) (z : E) :
    ‖errorVec F o z‖^2/2 ≤ delta F o W z := by
  let v := (1/2:ℝ) • (F.g z-(z-o))
  have hl := (abs_le.mp (F.quadratic z v)).1
  have ht := h (z+v)
  rw [show z+v-o=z-o+v by abel,norm_add_sq_real] at ht
  have he : 2*‖v‖^2 +2*⟪z-o,v⟫-2*⟪F.g z,v⟫= -‖errorVec F o z‖^2/2 := by
    rw [add_sub_assoc,← mul_sub,← inner_sub_left,← neg_sub (F.g z),inner_neg_left]
    unfold v errorVec
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    ring
  unfold delta
  linarith only [hl,ht,he]

lemma degenerate (h : Strong F κ.lower) (hn : ∀ x, 0 ≤ F.f x) (hj : 0 ≤ j) (hQ : d^2 ≤ Q)
    (he : 2*F.f x ≤ ‖F.g x‖^2) (z : E) :
    let y := PL01.step F (1+d) x
    Estimate F κ j y (link κ d (F.g x) (F.g y)) z (center F x 0) 0
      (2*(Q*F.f x-F.f y)) := by
  intro y
  have hh := le_antisymm he (F.descent hn x)
  have hu := upper_quad F x
  rw [hh,sub_self] at hu
  have hc : center F x 0=x-F.g x := add_zero _
  have hb : delta F (center F x 0) 0 y ≤ 2*(Q*F.f x-F.f y) := by
    rw [delta,hc,show y-(x-F.g x)= -(d • F.g x) by unfold y step;module,
      norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← hh]
    linarith only [mul_le_mul_of_nonneg_right hQ (hn x)]
  refine ⟨delta_bound F _ _ (by rwa [hc]) _,delta_bound F _ _ (by rwa [hc]) _,hb,?_⟩
  have ha := κ.ha
  have hv := linked (w:=0) h x 0 d (by linarith only [congrArg (fun s => κ.a*s) hh]) 0
  simp only [mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_div,gap,zero_add,add_zero,inner_zero_right,
    norm_zero] at hv
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hj (sub_nonpos.mpr hv))).trans hb

omit [CompleteSpace E] in
lemma embed_gap (κ : Param) (g : E) (w S : ℝ) (u : E) :
    gap κ (embed g) w S (embed u) = gap κ g w S u := by
  rw [gap,gap,embed_norm]
  have eq : ⟪embed g,embed u⟫ = ⟪g,u⟫ := by
    change ⟪toLp 2 (g,(0:ℝ)),toLp 2 (u,(0:ℝ))⟫ = _
    simp [prod_inner_apply]
  rw [eq]

lemma tilt_bound {g : WithLp 2 (E × ℝ)} {c b₀ : ℝ}
    (C : Barrier g κ w S c b₀) (D : C.EndData d)
    (hg : g=embed (F.g x)) (hQ : ‖C.Z S+d • g‖^2 ≤ Q*‖g‖^2)
    (hr : (w-κ.a*S)^2=Q*w^2)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2)
    (pl : PL F κ.p) (hf : Strong F κ.lower) (z : E) :
    let y := PL01.step F (1+d) x
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ o W,
    Estimate F κ D.j y (link κ d (F.g x) (F.g y)) z o W (2*(Q*F.f x-F.f y)+ε*K) := by
  intro y
  subst g
  have ha := κ.ha
  let B := |errorAt F x y S| + |errorAt F x z S|
  let K := D.l*(1/(min κ.A κ.a*w))*S
  refine ⟨K+D.j*S^2+(1+D.j)*B,?_⟩
  intro ε he he'
  obtain ⟨η,hη,hη',⟨Y⟩⟩ := full_path hf C.time C.stop hval pl he he'
  let o := center F x (Y.Y S)
  let W := (w-κ.a*S)^2/κ.a
  have err (s : E) (h : |errorAt F x s S| ≤ B) :
      ‖errorVec F o s‖^2/2 ≤ delta F o (W+ε*B) s := by
    have hh := Y.at_point C.time hη hη' he' s
    change _ ≤ delta F o W s + _ at hh
    unfold delta at hh ⊢
    linarith only [hh,mul_le_mul_of_nonneg_left h he.le]
  refine ⟨o,W+ε*B,err _ (le_add_of_nonneg_right (abs_nonneg _)),
    err _ (le_add_of_nonneg_left (abs_nonneg _)),?_,?_⟩
  all_goals
    have hu := C.distance_penalty D (Y:=Y.toWalk.up) he
    change ‖embed (Y.Y S)+d • embed (F.g x)‖^2 + D.j*gap κ (embed (F.g x)) w S (embed (Y.Y S)) ≤
      _ + ε*K at hu
    rw [← map_smul,← map_add,embed_norm,embed_gap] at hu
    rw [embed_norm,← map_smul] at hQ
    have eq : W+Q*‖F.g x‖^2=2*Q*F.f x := by
      unfold W
      rw [hr]
      field_simp
      linear_combination -Q * hval
    have ey : delta F o W y + D.j*gap κ (F.g x) w S (Y.Y S) ≤ 2*(Q*F.f x-F.f y)+ε*K := by
      rw [delta,show y-o= -(Y.Y S+d • F.g x) by unfold y o step center;module,norm_neg]
      linarith only [eq,hu,hQ]
    have de (s : E) : delta F o (W+ε*B) s=delta F o W s+ε*B := by unfold delta;ring
    rw [de]
  · have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have ht := Y.obs S (right_mem_Icc.mpr C.time.le)
    unfold gap at ey
    linarith only [ey,mul_le_mul_of_nonneg_left ht D.jp,mul_nonneg (mul_nonneg he.le D.jp) hB]
  rw [de (y+_)]
  have hv : delta F o W (y+link κ d (F.g x) (F.g y)) ≤
      gap κ (F.g x) w S (Y.Y S)+κ.n*‖errorVec F o y‖^2 :=
    linked hf x (Y.Y S) d hval S
  linarith only [ey,mul_le_mul_of_nonneg_left hv D.jp,
    mul_nonneg (mul_nonneg he.le D.jp) (sq_nonneg S)]

theorem Pattern.stability (C : Pattern κ d r) (hz : 0 < C.z)
    (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u) (x : E) (ht : t ∈ Icc (0:ℝ) 1) :
    let y := PL01.step F (1+d) x
    let v := link κ d (F.g x) (F.g y)
    ‖F.g (y+t • v)-F.g y-t • v‖^2 ≤
      8*tiltWeight κ (C.z/C.v) t*(r^2*F.f x-F.f y) := by
  intro y v
  have hv' := hz.trans C.later
  have hj := div_pos hz hv'
  rcases le_or_gt (2*F.f x) (‖F.g x‖^2) with h|h
  · have hh := (degenerate hf hn hj.le C.d_bound h (y+t • v)).control hj ht
    refine hh.trans ?_
    exact le_of_eq (by ring)
  have ha := κ.ha
  let w := Real.sqrt (2*κ.a*F.f x-κ.a*‖F.g x‖^2)
  have hp : 0 < 2*κ.a*F.f x-κ.a*‖F.g x‖^2 := by linarith only [mul_lt_mul_of_pos_left h ha]
  have hw : 0 < w := Real.sqrt_pos.mpr hp
  have hv : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2 := by
    unfold w
    rw [Real.sq_sqrt hp.le]
    ring
  have hm : w ≤ ‖F.g x‖ := by
    apply (sq_le_sq₀ hw.le (norm_nonneg _)).mp
    have hh := pl x
    rw [Param.p] at hh
    field_simp at hh
    linarith only [hv,hh]
  have hg := hw.trans_le hm
  let D := up_axes (F.g x) hg
  let c := ‖F.g x‖/(M C.z*w)
  have hc : 0 < c := div_pos hg (mul_pos (Mpos _) hw)
  have he : c • C.g D w = embed (F.g x) := by
    change c • (M C.z*w) • ‖F.g x‖⁻¹ • toLp 2 (F.g x,(0:ℝ)) = toLp 2 (F.g x,(0:ℝ))
    rw [smul_smul,show c*(M C.z*w) = ‖F.g x‖ from
      div_mul_cancel₀ _ (mul_pos (Mpos _) hw).ne',smul_smul,mul_inv_cancel₀ hg.ne',one_smul]
  have he' := (mul_eq_zero.mp C.flat).resolve_left hz.ne'
  have hρ : C.ρ=r := by rw [C.end₂,he',mul_zero,add_zero]
  have hP : C.P=r := by linarith only [C.end₁,he']
  have hQ : ‖(C.barrier D hw hc).Z (C.time w)+d • c • C.g D w‖^2 ≤
      r^2*‖c • C.g D w‖^2 := by
    rw [C.terminal_norm D hw hc,norm_smul,Real.norm_eq_abs,abs_of_pos hc,C.gnorm D hw,hP]
    simp only [mul_pow,Msq]
    exact le_of_eq (by ring)
  have hr : (w-κ.a*C.time w)^2=r^2*w^2 := by rw [C.final_w,hρ,mul_pow]
  obtain ⟨K,hK⟩ := tilt_bound (C.barrier D hw hc) (C.terminal D hw hc) he hQ hr hv pl hf (y+t • v)
  have hJ : (C.terminal D hw hc).j=C.z/C.v := by
    change C.z*r*w/C.B w (C.time w) = _
    rw [C.B_end hw,hρ]
    have := C.rpos
    field_simp
  rw [hJ] at hK
  apply drop_error (k:=4*tiltWeight κ (C.z/C.v) t*K)
  intro ε he he'
  obtain ⟨o,W,hE⟩ := hK ε he he'
  refine (hE.control hj ht).trans ?_
  exact le_of_eq (by ring)

#print axioms Pattern.stability
end PL01.Family
