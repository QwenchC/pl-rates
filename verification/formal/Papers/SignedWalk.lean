import Papers.FlowLimit
/-! Necessary path for either sign, in the original Hilbert space. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Flow
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a m t s u v r b x y : ℝ} {F : Smooth E} {S : Set (Site E)}
variable {P Q : ℕ → E × ℝ} {i j n : ℕ}
variable {K : Set (E × ℝ)} {z : Site E}

variable {T : ℝ}

omit [CompleteSpace E] in
lemma Stack.high (D : Stack a m z K) (hu : 0 ≤ u) (n : ℕ) :
    energy m (D.entry u n) ≤ a*(u*z.radius a+time n)^2/2 := by
  have h := (D.step n).toDescent.cut_spec hu
  have ha := (D.step n).ha
  have hR : rad a m (D.path n 0)=z.radius a := by rw [D.start,rad,Site.energy_lift,Site.radius]
  rw [hR] at h
  rw [entry,rad_energy ha ((D.step n).nn (D.tick u n))]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rad_nn _ _ _) h 2) ha.le) (by norm_num)

lemma Stack.wall (D : Stack a m z K) (hu : 0 ≤ u) (w : Site E) (h : Support K m (w.lift m) w.g) :
    w.test m (D.limit u) ≤ a*(u*z.radius a)^2/2 := by
  have hc : Continuous (w.test m) := by unfold Site.test;fun_prop
  have ht : Tendsto (fun n => a*(u*z.radius a+time n)^2/2) grid (𝓝 (a*(u*z.radius a)^2/2)) := by
    simpa only [add_zero] using (((zero.const_add (u*z.radius a)).pow 2).const_mul a).div_const 2
  apply le_of_tendsto_of_tendsto ((hc.tendsto _).comp (D.converges hu)) ht
  apply Eventually.of_forall
  intro n
  have hw := h.weak ((D.step n).mem (D.tick u n))
  rw [Site.energy_lift] at hw
  exact hw.trans (D.high hu n)

def Track (a m T : ℝ) (S : Set (Site E)) (z : Site E) (X : ℝ → E) :=
  X T=z.y ∧ (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ T → ‖X u-X v‖ ≤ v-u) ∧
  ∀ w ∈ S, ∀ t ∈ Icc (0:ℝ) T, w.test m (X t) ≤ a*t^2/2

theorem signed_path (ha : 0 < a) (hm : m ≤ 1/2)
    (h : Realizes F (a/(1+a)) (-m/(1-m)) S) (hz : z ∈ S)
    (ht : 0 ≤ T) (he : z.rest=a*T^2/2) : ∃ X, Track a m T S z X := by
  have H := necessary ha hm h
  rcases ht.eq_or_lt with rfl|ht
  · refine ⟨fun _ => z.y,rfl,fun u v _ huv _ => by simpa using sub_nonneg.mpr huv,?_⟩
    intro w hw t tt
    have hl := (H.contact w hw).weak (H.first z hz)
    rw [Site.energy_lift,Site.energy_lift,he,← (le_antisymm tt.2 tt.1)] at hl
    exact hl
  choose P hp h0 using construct ha hm h hz
  let D : Stack a m z (above F m) := ⟨P,hp,h0⟩
  have hR : z.radius a=T := by
    rw [Site.radius,he,show 2*(a*T^2/2)/a=T^2 by field_simp,sqrt_sq ht.le]
  refine ⟨fun t => D.limit (t/T),by simp only [div_self ht.ne',D.end_eq],?_,?_⟩
  · intro u v hu huv _
    have hi := D.lip (div_nonneg hu ht.le) (div_le_div_of_nonneg_right huv ht.le)
    rwa [hR,← sub_div,div_mul_cancel₀ _ ht.ne'] at hi
  intro w hw t hq
  have hi := D.wall (div_nonneg hq.1 ht.le) w (H.contact w hw)
  rwa [hR,div_mul_cancel₀ _ ht.ne'] at hi

end PL01.Family.Interp.Flow
