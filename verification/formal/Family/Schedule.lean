import Family.Mark
/-! Strict failure of the product bound for incompatible finite stepsize schedules. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}

namespace Schedule
open Ultra
variable [CompleteSpace E] {F : Smooth E} {x y : E} {h : ℝ}

def run (F : Smooth E) (x : E) : List ℝ → E
  | [] => x
  | h :: l => run F (step F h x) l

def product (κ : Param) (l : List ℝ) : ℝ := (l.map (gain κ)).prod

@[simp] lemma empty_product (κ : Param) : product κ []=1 := rfl
@[simp] lemma cons_product (κ : Param) (h : ℝ) (l : List ℝ) :
    product κ (h::l)=gain κ h*product κ l := rfl

lemma product_pos (κ : Param) (l : List ℝ) : 0 < product κ l := by
  induction l with
  | nil => exact zero_lt_one
  | cons a l ih => exact mul_pos (gain_pos κ a) ih

lemma bound (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u)
    (x : E) (l : List ℝ) : F.f (run F x l) ≤ product κ l*F.f x := by
  induction l generalizing x with
  | nil => rw [run,empty_product,one_mul]
  | cons h l ih =>
    rw [run,cons_product,mul_comm (gain _ _),mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left (upper pl hf hn x h) (product_pos κ l).le)

lemma every_hit (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u)
    (hx : 0 < F.f x) {l : List ℝ} (he : F.f (run F x l)=product κ l*F.f x)
    (hh : h ∈ l) (hh' : h ≠ 0) : ‖F.g x‖^2=2*energy κ h*F.f x := by
  induction l generalizing x with
  | nil => simp at hh
  | cons a t ih =>
    let y := step F a x
    have ha : F.f y = gain κ a*F.f x := by
      apply le_antisymm (upper pl hf hn x a)
      apply le_of_mul_le_mul_left _ (product_pos κ t)
      rw [run,cons_product,mul_comm (gain _ _),mul_assoc] at he
      exact he ▸ bound pl hf hn y t
    have ht : F.f (run F y t)=product κ t*F.f y := by
      rw [ha,← mul_assoc,mul_comm (product κ t)]
      exact he
    have hy : 0 < F.f y := ha.symm ▸ mul_pos (gain_pos κ a) hx
    rcases List.mem_cons.mp hh with rfl|hm
    · exact (tight_energy pl hf hn hx hh' rfl ha).1
    have hb := ih hy ht hm
    by_cases hz : a=0
    · simpa only [y,hz,step,zero_smul,sub_zero] using hb
    have hc := tight_energy pl hf hn hx hz (show y=step F a x from rfl) ha
    have eq := mul_right_cancel₀ hy.ne' (hc.2.symm.trans hb)
    rw [← eq]
    exact hc.1

def code (v : Point) : List ℝ → Point
  | [] => v
  | h :: t => code (v.shift v.grad (-h)) t

lemma decode (F : Smooth E) (x : E) (v : Point) (l : List ℝ) :
    x+(code v l).offset F x=run F (x+v.offset F x) l := by
  induction l generalizing v with
  | nil => rfl
  | cons a t ih =>
    simp only [code,run,ih,Point.shift,Point.offset,step,neg_smul,sub_eq_add_neg,add_assoc]

def scores (κ : Param) (l : List ℝ) : Set ℝ :=
  {r | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V)
    (F : Smooth V) (x : V), PL F κ.p ∧ Strong F κ.lower ∧ (∀ u,0 ≤ F.f u) ∧ 0 < F.f x ∧
    r=F.f (run F x l)/F.f x}

def worst (κ : Param) (l : List ℝ) := sSup (scores.{0} κ l)

theorem greatest (κ : Param) (l : List ℝ) : IsGreatest (scores.{0} κ l) (worst κ l) := by
  have h : scores.{0} κ l = ratios.{0} κ.p κ.lower (code .start l) := by
    simp only [scores,ratios,decode,Point.offset,add_zero]
  rw [worst,h,ratios_eq]
  exact Point.attain _ (Ultra.inhabited κ)

lemma worst_le (κ : Param) (l : List ℝ) : worst κ l ≤ product κ l := by
  obtain ⟨V,_,_,_,F,x,hp,hl,hn,hx,he⟩ := (greatest κ l).1
  rw [he,div_le_iff₀ hx]
  exact bound hp hl hn x l

def Compatible (κ : Param) (l : List ℝ) : Prop :=
  ∀ h ∈ l, h ≠ 0 → ∀ s ∈ l, s ≠ 0 → energy κ h=energy κ s

theorem necessary {l : List ℝ} (he : worst κ l=product κ l) : Compatible κ l := by
  obtain ⟨V,_,_,_,F,x,hp,hl,hn,hx,hy⟩ := (greatest κ l).1
  rw [he,eq_div_iff hx.ne'] at hy
  intro h hh hn' s hs hs'
  have h1 := every_hit hp hl hn hx hy.symm hh hn'
  have h2 := every_hit hp hl hn hx hy.symm hs hs'
  exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) (mul_right_cancel₀ hx.ne' (h1.symm.trans h2))

theorem strict {l : List ℝ} (h : ¬ Compatible κ l) : worst κ l < product κ l :=
  lt_of_le_of_ne (worst_le κ l) (fun he => h (necessary he))

theorem distinct {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (hne : z ≠ w) :
    worst κ [1+critical κ z,1+critical κ w] < rho κ z^2*rho κ w^2 := by
  suffices h : ¬ Compatible κ [1+critical κ z,1+critical κ w] by
    simpa only [cons_product,empty_product,mul_one,critical_gain κ hz,critical_gain κ hw] using strict h
  intro he
  have h0 := he (1+critical κ z) (by simp) (by linarith [critical_pos κ hz.le])
    (1+critical κ w) (by simp) (by linarith [critical_pos κ hw.le])
  rw [critical_energy κ hz,critical_energy κ hw] at h0
  exact hne ((energyAt_strict κ).injOn hz.le hw.le h0)

end Schedule
#print axioms Schedule.greatest
#print axioms Schedule.necessary
#print axioms Schedule.strict
#print axioms Schedule.distinct
end PL01.Family
