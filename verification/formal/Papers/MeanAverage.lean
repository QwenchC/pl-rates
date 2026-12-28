import Papers.MeanPrepared
import Papers.NoiseAttain
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

open MeasureTheory
variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
variable {A : Plan}

/-- The uniform quantifiers of VI §4 (average), with the paper's original
weights b=1/(1+z) restored in the objective and conclusion. -/
def Uniform (M : Menu) :=
  ∀ ε>0,∃ k : ℝ,1≤k ∧ ∀ J≥k,∃ s : Finset ℚ,Menu.Within s J ∧
    ∀ t : Finset ℚ,s ⊆ t → Menu.Within t J → ∀ z≥0,∀ μ : Measure Label,
      Minimizes M t z μ →
        1/(1+z)*M.target z-ε ≤ 1/(1+z)*(price (bary μ)+β*radius (bary μ)^2+M.α*idx (bary μ))

theorem Prepared.uniform (F : Prepared M) : Uniform M := fun _ he => distributions F he

def build (c : ℝ) (A : Plan) (d ε u w ν : ℝ) (p : Label) (f g : ℝ × ℝ) : Menu :=
  raiseMenu (catalogue c A (family (cutoff A d ε) (trace A d ε u) p f g w) p) ν

theorem fixed_mean (F : Valid c A) (hc : 0≤c) (hd : 0<d) (he : d^2=A.T)
    (hε : 0<ε) (hu : u∈Ioo (0:ℝ) 1) (hw : 0≤w) (hn : 0<ν) :
    ∃ (p : Label) (f g : ℝ × ℝ), Star c A p ∧ (0,f)∈curve A d ε u ∧ (u,g)∈curve A d ε u ∧
      Prepared (build c A d ε u w ν p f g) ∧ Uniform (build c A d ε u w ν p f g) := by
  have B : Adjusted c A d ε u := ⟨F,hd,he,hε,hu⟩
  obtain ⟨p,f,g,hs,hf,hg,h⟩ := B.prepare hc hw hn
  exact ⟨p,f,g,hs,hf,hg,h,h.uniform⟩

lemma pos_root (F : Valid c A) (hc : 0≤c) (h : score c A=H c) : 0<A.root := by
  have hg := lower hc
  rw [← h,score] at hg
  exact pos_of_mul_pos_right (show 0<Noise.L*A.root from by
    linarith only [hg,loss F hc,cpos]) lp.le

theorem average_at_maximum (hc : 0≤c) (hε : 0<ε) (hu : u∈Ioo (0:ℝ) 1)
    (hw : 0≤w) (hn : 0<ν) :
    ∃ (A : Plan) (d : ℝ) (p : Label) (f g : ℝ × ℝ), Valid c A ∧ score c A=H c ∧
      0<d ∧ d^2=A.T ∧ Star c A p ∧ (0,f)∈curve A d ε u ∧ (u,g)∈curve A d ε u ∧
      Prepared (build c A d ε u w ν p f g) ∧ Uniform (build c A d ε u w ν p f g) := by
  obtain ⟨A,F,hA⟩ := attained hc
  have ht : 0<A.T := (pow_pos (pos_root F hc hA) 4).trans_le F.bound
  have hd := sqrt_pos.mpr ht
  have he := sq_sqrt ht.le
  obtain ⟨p,f,g,hf⟩ := fixed_mean F hc hd he hε hu hw hn
  exact ⟨A,_,p,f,g,F,hA,hd,he,hf⟩

end PL01.Family.Coin.Noise.Mean
