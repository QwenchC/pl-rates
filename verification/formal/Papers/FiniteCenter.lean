import Family.Pencil
/-! A single center for an arbitrary finite set of simultaneous tests. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {d r w S t j Q W R : ℝ}

variable {ε η : ℝ}
def SharesFinite (F : Smooth E) (κ : Param) (x : E) (d Q j : ℝ) :=
  ∀ U : Set E, U.Finite → ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ o : E,
    let W := excess F x Q
    (-ε*K ≤ slack F κ W o x ∧
    (∀ u ∈ U, -ε*K ≤ slack F κ W o u) ∧
    ‖step F (1+d) x-o‖^2+j*slack F κ W o x ≤ Q*‖F.g x‖^2+ε*K)

lemma simultaneous_finite {g : WithLp 2 (E × ℝ)} {c b₀ : ℝ}
    (C : Barrier g κ w S c b₀) (D : C.EndData d)
    (hg : g=embed (F.g x)) (hQ : ‖C.Z S+d • g‖^2 ≤ Q*‖g‖^2)
    (hr : (w-κ.a*S)^2=Q*w^2)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2)
    (pl : PL F κ.p) (hf : Strong F κ.lower) : SharesFinite F κ x d Q D.j := by
  intro U hU
  subst g
  have ha := κ.ha
  let K := D.l*(1/(min κ.A κ.a*w))*S
  obtain ⟨B,hB⟩ := (hU.image (fun u => |capError κ F x u S|)).bddAbove
  let M := max K (max |capError κ F x x S| B)
  refine ⟨M,?_⟩
  intro ε he he'
  obtain ⟨η,hη,hη',⟨Y⟩⟩ := full_path hf C.time C.stop hval pl he he'
  let o := center F x (Y.Y S)
  have hW : excess F x Q=(w-κ.a*S)^2/κ.a := by
    rw [excess,hr]
    field_simp
    linear_combination Q*hval
  refine ⟨o,?_⟩
  intro W
  unfold W
  rw [hW]
  have err (s : E) (h : |capError κ F x s S| ≤ M) :
      -ε*M ≤ slack F κ ((w-κ.a*S)^2/κ.a) o s :=
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr he.le)).trans (Y.contact hf C.time hη hη' he' s)
  refine ⟨err _ ((le_max_left _ _).trans (le_max_right _ _)),
    fun u hu => err _ ((hB (mem_image_of_mem _ hu)).trans
      ((le_max_right _ _).trans (le_max_right _ _))),?_⟩
  have hu := C.distance_penalty D (Y:=Y.toWalk.up) he
  change ‖embed (Y.Y S)+d • embed (F.g x)‖^2 + D.j*gap κ (embed (F.g x)) w S (embed (Y.Y S)) ≤
    _ + ε*K at hu
  rw [← map_smul,← map_add,embed_norm,embed_gap] at hu
  rw [embed_norm,← map_smul] at hQ
  rw [show step F (1+d) x-o= -(Y.Y S+d • F.g x) by unfold o step center;module,norm_neg,
    start_slack _ _ hval]
  exact hu.trans (add_le_add hQ (mul_le_mul_of_nonneg_left (le_max_left _ _) he.le))

theorem Pattern.share_finite (C : Pattern κ d r) (hz : 0 < C.z)
    (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    SharesFinite F κ x d (r^2) (C.z/C.v) := by
  have hv' := hz.trans C.later
  rcases le_or_gt (2*F.f x) (‖F.g x‖^2) with h|h
  · have hh := le_antisymm h (F.descent hn x)
    have hu := upper_quad F x
    rw [hh,sub_self] at hu
    intro U hU
    refine ⟨0,?_⟩
    intro ε _ _
    refine ⟨x-F.g x,?_⟩
    dsimp only [excess]
    rw [hh,sub_self,mul_zero,mul_zero,mul_zero,add_zero]
    have h0 : slack F κ 0 (x-F.g x) x=0 := by simp only [slack,sub_sub_cancel,hh,sub_self,norm_zero];ring
    rw [h0,mul_zero,add_zero]
    refine ⟨le_refl _,fun _ _ => slack_nn hf hu _,?_⟩
    rw [show PL01.step F (1+d) x-(x-F.g x)= -(d • F.g x) by unfold PL01.step;module,
      norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_right C.d_bound (sq_nonneg _)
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

  have hJ : (C.terminal D hw hc).j=C.z/C.v := by
    change C.z*r*w/C.B w (C.time w) = _
    rw [C.B_end hw,hρ]
    have := C.rpos
    field_simp
  rw [← hJ]
  exact simultaneous_finite (C.barrier D hw hc) (C.terminal D hw hc) he hQ hr hv pl hf


end PL01.Family
