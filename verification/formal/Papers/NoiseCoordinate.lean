import Papers.NoiseUniform
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {J K' : Finset ℚ}

def slack (c : ℝ) (i : ℚ) :=
  (1+(i:ℝ))*(2*budget c)+(i:ℝ)*budget c -
    a*X*(c*Y+(i:ℝ)*(-c)*X-c*√(Y^2+(i:ℝ)^2*X^2))
def rowCap (c : ℝ) (i : ℚ) := slack c i/(1-β)
def turnCap (c : ℝ) := 2*budget c/(1-a)
namespace Part
variable (F : Part c J A)
include F
lemma turn_size (hc : 0≤c) (hs : 0≤ score c A) (hu : uses J v) (hv : v∈Ioo (0:ℚ) 1) :
    (A.turn v).k∈Icc (0:ℝ) (turnCap c) ∧
    (A.turn v).b∈Icc (0:ℝ) (turnCap c/v) ∧
    (A.turn v).r∈Icc (0:ℝ) (1+2*turnCap c) := by
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv.1
  have h₁ : (v:ℝ)<1 := by exact_mod_cast hv.2
  have hb := (mul_nonneg (mul_nonneg kp.le F.nnT)
    (sub_nonneg.mpr h₁.le)).trans (F.rate v hu hv)
  have ht := F.tip v hu hv
  have hl := F.floor v hu hv
  simp only [Plan.bend] at hl
  have h₂ := mul_nonneg hv'.le hb
  have h₃ := sq_nonneg (A.turn v).r
  have hk : (A.turn v).k≤ turnCap c := by
    rw [turnCap,le_div_iff₀ (sub_pos.mpr au)]
    have ha := ap
    linear_combination hl+a*ht+a*h₂+(F.size hc hs).2.2.1.2
  exact ⟨⟨by linarith only [ht,h₂,h₃],hk⟩,
    ⟨hb,(le_div_iff₀ hv').mpr (by linarith only [ht,h₃,hk])⟩,
    F.rad v hu hv,by linarith only [below_square (A.turn v).r,ht,h₂,hk]⟩

lemma row_size (hc : 0≤c) (hs : 0≤ score c A) (hu : uses J i) (hi : 0< i) :
    (A.row i).l∈Icc (0:ℝ) (slack c i) ∧
    (A.row i).p∈Icc (-slack c i-β*rowCap c i) ((1+(i:ℝ))*(2*budget c)) ∧
    (A.row i).r∈Icc (0:ℝ) (1+rowCap c i) ∧
    (A.row i).e∈Icc (0:ℝ) (slack c i/(i:ℝ)) := by
  have hp : 0<(i:ℝ) := by exact_mod_cast hi
  obtain ⟨_,_,hf,ha,_,hx⟩ := F.size hc hs
  obtain ⟨hl,hr,he⟩ := F.pos _ hu hi
  have ht := F.goal i hu hi
  have hg := F.far _ hu hi
  simp only [Target,Cross,Plan.far,sub_zero,zero_mul] at hg ht
  have hw := ap
  have hX := xp
  have hb : 0<1-β := by unfold β;linarith only [au]
  have h₀ : (A.row i).p+β*(A.row i).r^2≥ -slack c i+(1+(i:ℝ))*(2*budget c) := by
    unfold slack
    linear_combination ht+(i:ℝ)*ha.2+a*X*(i:ℝ)*X*hx.1
  have hm : (A.row i).p+(A.row i).r^2+(A.row i).l+(i:ℝ)*(A.row i).e≤
      (1+(i:ℝ))*(2*budget c) := by
    linear_combination hg+(1+(i:ℝ))*hf.2+(i:ℝ)*hl+(i:ℝ)^2*he
  have h₁ := mul_nonneg hp.le he
  have h₂ := mul_nonneg hb.le (sq_nonneg (A.row i).r)
  have h₃ : (A.row i).r^2≤rowCap c i := by
    rw [rowCap,le_div_iff₀ hb]
    linarith only [hm,h₀,hl,h₁]
  have h₄ := mul_nonneg (show 0≤1+(i:ℝ) by positivity) (hf.1.trans hf.2)
  refine ⟨⟨hl,by linarith only [hm,h₀,h₁,h₂]⟩,⟨?_,?_⟩,
    ⟨hr,(below_square _).trans (by linarith only [h₃])⟩,he,(le_div_iff₀ hp).mpr ?_⟩
  · linarith only [h₀,h₄,mul_le_mul_of_nonneg_left h₃ bp.le]
  · linarith only [hm,sq_nonneg (A.row i).r,hl,h₁]
  linarith only [hm,h₀,hl,h₂]
end Part

end PL01.Family.Coin.Noise
