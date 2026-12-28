import Papers.NoiseOriginal
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

def Plan.raw (c : ℝ) (A : Plan) : Input :=
  ⟨√A.T,A.fee,A.α,A.U/c,A.Xc/c,A.row,fun v => {A.turn v with b := (A.turn v).b/√A.T}⟩

lemma decode (F : Valid c A) :
    Feasible c (A.raw c) ∧ score c A≤(A.raw c).value c := by
  have ht := sq_sqrt F.t
  have hu : c*(A.U/c)=A.U := by
    by_cases hc : c=0
    · subst c;simp;nlinarith only [F.disk,sq_nonneg A.Xc]
    exact mul_div_cancel₀ _ hc
  have hx : c*(A.Xc/c)=A.Xc := by
    by_cases hc : c=0
    · subst c;simp;nlinarith only [F.disk,sq_nonneg A.U]
    exact mul_div_cancel₀ _ hc
  constructor
  · refine ⟨sqrt_nonneg _,F.cost,F.extra,?_,F.pos,?_,F.cross,F.far,fun _ => F.rad,
      ?_,?_,?_,fun _ => F.floor,fun _ => F.source⟩
    · by_cases hc : c=0
      · simp [Plan.raw,hc]
      simp only [Plan.raw,div_pow,← add_div]
      exact (div_le_one (sq_pos_of_ne_zero hc)).mpr F.disk
    · intro i hi
      have h := F.goal i hi
      unfold Target at h
      simp only [Plan.raw]
      linear_combination h+a*X*(i:ℝ)*X*hx
    · intro he v hv
      change 0<√A.T at he
      simp only [Plan.raw]
      rw [le_div_iff₀ he]
      linear_combination F.rate v hv+κ*(1-(v:ℝ))*ht
    · intro he v hv
      change 0<√A.T at he
      simp only [Plan.raw]
      rw [mul_comm (√A.T),mul_assoc,mul_div_cancel₀ _ he.ne']
      exact F.tip v hv
    intro he v hv w hw
    change 0<√A.T at he
    simp only [Plan.raw]
    rw [← mul_sub,← mul_assoc,div_mul_cancel₀ _ he.ne']
    exact F.step v hv w hw
  have hr : A.root≤√(√A.T) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (sqrt_nonneg _)]
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [ht,← pow_mul]
    exact F.bound
  simp only [Plan.raw,Input.value,score,gain]
  have hp := lp
  linear_combination L*hr-m*hu-n*hx

def rawValues (c : ℝ) : Set ℝ := {x | ∃ I, Feasible c I ∧ I.value c=x}

theorem exact_model (hc : 0≤c) : sSup (rawValues c)=H c := by
  have hb : ∀ x∈rawValues c,x≤H c := by
    rintro _ ⟨I,F,rfl⟩
    exact (encode F).2 ▸ score_le (encode F).1 hc
  have he := (decode (idle_ok hc)).1
  refine le_antisymm (csSup_le ⟨_,_,he,rfl⟩ hb) (H_bound hc ?_)
  intro A F
  exact le_csSup_of_le (s:=rawValues c) ⟨_,hb⟩ ⟨_,(decode F).1,rfl⟩ (decode F).2

end PL01.Family.Coin.Noise
