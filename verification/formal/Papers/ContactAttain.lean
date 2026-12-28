import Papers.ContactActive
import Papers.ContactMiddle
/-! IV §§4–6. Construct an actual finite penalty on the whole plane and one
infinite sequence of proximal iterates for every interior inverse step. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

def Attained (p ℓ β D : ℝ) : Prop :=
  ∃ (A : Split R2) (x : ℕ → R2), A.Data p ℓ ∧ A.D=univ ∧ A.F 0=0 ∧
    0<A.F (x 0) ∧ (∀ j,A.Update β (x j) (x (j+1))) ∧
    ∀ N,A.F (x N)=D^(2*N)*A.F (x 0)

def Upper (p ℓ β D : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ A : Split E,A.Data p ℓ → ∀ P Q,A.Update β P Q → A.F Q ≤ D^2*A.F P

lemma Attained.ratio (H : Attained p ℓ β D) (N : ℕ) : D^(2*N) ∈ Outer.ratios p ℓ β N := by
  obtain ⟨A,x,ha,hd,h0,hx,hu,he⟩ := H
  have hf : IsGLB (A.F '' A.D) 0 :=
    IsLeast.isGLB ⟨⟨0,hd.symm ▸ mem_univ _,h0⟩,by rintro _ ⟨z,hz,rfl⟩;exact ha.nn z hz⟩
  exact ⟨R2,inferInstance,inferInstance,inferInstance,A,x,ha,hf,hd.symm ▸ mem_univ _,hx,
    fun i _ => hu i,by rw [he,mul_div_cancel_right₀ _ hx.ne']⟩

lemma Attained.sharp (H : Attained p ℓ β D) (U : Upper p ℓ β D) (N : ℕ) :
    IsGreatest (Outer.ratios p ℓ β N) (D^(2*N)) := by
  refine ⟨H.ratio N,?_⟩
  rintro q ⟨E,_,_,_,B,x,hB,_,_,hx,hu,rfl⟩
  rw [pow_mul,div_le_iff₀ hx]
  exact Outer.iterate (sq_nonneg _) (U E B hB) hu

theorem Seed.attained (B : Seed p ℓ β L) (hb : 0<β) : Attained p ℓ β L⁻¹ := by
  let k := √((p-ℓ)/(1-p))
  have h1 := sub_pos.mpr B.run.gap
  have h2 := sub_pos.mpr B.run.hu
  have hk : 0<k := sqrt_pos.mpr (div_pos h1 h2)
  have he : (1-p)*k^2=p-ℓ := by
    rw [show k=√((p-ℓ)/(1-p)) from rfl,sq_sqrt (by positivity),mul_div_cancel₀ _ h2.ne']
  have S := B.similar hk he
  obtain ⟨x,_,hx,hs,hr⟩ := S.horizons (B.contact hk he) hb
  exact ⟨_,x,S.valid.1,S.valid.2.2,S.valid.2.1,hx,hs,hr⟩

namespace Frame.Join
variable {F : Frame p ℓ} (j : F.Join t)
include j

theorem middle_lower (hx : β∈Ioo (F.rβ 0) (cut ℓ)) : Attained p ℓ β (F.amp t β) := by
  obtain ⟨B⟩ := j.seed hx
  rw [amp,one_div]
  exact B.attained (by linarith [hx.1,F.radial_zero.1])

theorem all_lower (hb : 0<β) (N : ℕ) : F.amp t β^(2*N) ∈ Outer.ratios p ℓ β N := by
  by_cases h : β∈Ioo (F.rβ 0) (cut ℓ)
  · exact (j.middle_lower h).ratio N
  exact ((j.exact_ends hb h).worst N).1

theorem all_sharp (hb : 0<β)
    (H : β∈Ioo (F.rβ 0) (cut ℓ) → Upper p ℓ β (F.amp t β)) (N : ℕ) :
    IsGreatest (Outer.ratios p ℓ β N) (F.amp t β^(2*N)) := by
  by_cases h : β∈Ioo (F.rβ 0) (cut ℓ)
  · exact (j.middle_lower h).sharp (H h) N
  exact (j.exact_ends hb h).worst N
end Frame.Join
end PL01.Family.PG.Transfer
