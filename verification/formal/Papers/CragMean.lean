import Papers.CragIndex
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
open Finset
variable {ι : Type} [Fintype ι] {f g ρ : ι → ℝ}

def avg (ρ f : ι → ℝ) := ∑ i,ρ i*f i
lemma avg_add (ρ f g : ι → ℝ) : avg ρ (fun i => f i+g i)=avg ρ f+avg ρ g := by
  simp only [avg,mul_add,sum_add_distrib]
lemma avg_sub (ρ f g : ι → ℝ) : avg ρ (fun i => f i-g i)=avg ρ f-avg ρ g := by
  simp only [avg,mul_sub,sum_sub_distrib]
lemma avg_scale (ρ f : ι → ℝ) (t : ℝ) : avg ρ (fun i => t*f i)=t*avg ρ f := by
  simp only [avg,mul_sum,mul_left_comm t]
lemma avg_right (ρ f : ι → ℝ) (t : ℝ) : avg ρ (fun i => f i*t)=avg ρ f*t := by
  simp only [avg,sum_mul,mul_assoc]
lemma avg_dvd (ρ f : ι → ℝ) (t : ℝ) : avg ρ (fun i => f i/t)=avg ρ f/t := by
  simp only [div_eq_mul_inv,avg_right]
@[fun_prop] lemma avg_cont {X : Type} [TopologicalSpace X] {p f : X → ι → ℝ}
    (h₁ : ∀ i, Continuous (fun x => p x i)) (h₂ : ∀ i, Continuous (fun x => f x i)) :
    Continuous (fun x => avg (p x) (f x)) := by
  unfold avg
  exact continuous_finsetSum _ fun i _ => (h₁ i).mul (h₂ i)

def Prob (ρ : ι → ℝ) := ρ∈stdSimplex ℝ ι
namespace Prob
variable (H : Prob ρ)
include H
lemma pos (i : ι) : 0≤ρ i := H.1 i
lemma total : ∑ i,ρ i=1 := H.2

lemma const (t : ℝ) : avg ρ (fun _ => t)=t := by rw [avg,←sum_mul,H.total,one_mul]
lemma compare (h : ∀ i,0<ρ i → f i≤g i) : avg ρ f≤avg ρ g := by
  apply sum_le_sum
  intro i _
  rcases (H.pos i).eq_or_lt with h₁|h₁
  · rw [←h₁,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h i h₁) h₁.le
lemma congr (h : ∀ i,0<ρ i → f i=g i) : avg ρ f=avg ρ g :=
  le_antisymm (H.compare fun i hi => (h i hi).le) (H.compare fun i hi => (h i hi).ge)
lemma ge (h : ∀ i,0<ρ i → t≤f i) : t≤avg ρ f :=
  (H.const t).symm.trans_le (H.compare h)
lemma le (h : ∀ i,0<ρ i → f i≤ t) : avg ρ f≤ t :=
  (H.compare h).trans_eq (H.const t)
lemma same (h : ∀ i,0<ρ i → f i=t) : avg ρ f=t :=
  (H.congr h).trans (H.const t)
lemma find : ∃ i,0<ρ i := by
  by_contra! he
  have h := sum_nonpos (s:=univ) (fun i _ => he i)
  rw [H.total] at h
  exact one_pos.not_ge h
lemma at_min (h : ∀ i,avg ρ f≤f i) (i : ι) (hi : 0<ρ i) : f i=avg ρ f := by
  have h₀ : avg ρ (fun j => f j-avg ρ f)=0 := by rw [avg_sub,H.const,sub_self]
  have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (H.pos j)
    (sub_nonneg.mpr (h j)))).mp h₀ i (mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hi.ne')
end Prob

end PL01.Family.Coin.Noise.OracleGame.Ladder
