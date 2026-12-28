import Papers.MeanData
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
namespace Prepared
variable (F : Prepared M)
include F

lemma nn (hp : p∈M.all) : 0≤ idx p := by
  rcases hp with h|⟨i,h,rfl⟩
  · exact (F.zero p h).ge
  rw [label_idx]
  exact_mod_cast (mem_Ioi.mp h).le

lemma cl_nn (hp : p∈closure M.all) : 0≤ idx p :=
  closure_minimal (t:={p | 0≤ idx p}) (fun _ h => F.nn h)
    (isClosed_le continuous_const idx_cont) hp

lemma cl_goal (hp : p∈closure M.all) : M.target (idx p)≤M.gain p :=
  closure_minimal (t:={p | M.target (idx p)≤M.gain p}) (fun _ h => F.goal _ h)
    (isClosed_le ((target_cont _).comp idx_cont) (gain_cont _)) hp

lemma margin (hj : 0<j) (hp : p∈M.all) :
    (1+(j:ℝ))*((j:ℝ)-idx p)*(M.row j).e ≤ slack p (M.label j) := by
  have ht : 0<(j:ℝ) := by exact_mod_cast hj
  have h := F.source j hj p hp
  have hv := F.ν
  have hu := F.nn hp
  rw [Edge,label_idx] at h
  have h₁ := nonneg_of_mul_nonneg_right ((show 0≤M.ν*(j:ℝ)*((j:ℝ)-idx p)^2 by positivity).trans h)
    (show 0<(1+idx p)*(1+(j:ℝ)) by positivity)
  change 0≤(j:ℝ)*slack p (M.label j)-(1+(j:ℝ))*((j:ℝ)-idx p)*((j:ℝ)*(M.row j).e) at h₁
  apply le_of_mul_le_mul_left _ ht
  linarith only [h₁]

lemma upper_row (hf : zeroRow L 0 0∈M.zeros) (hi : 0< i) :
    (M.row i).l+(M.row i).p+(M.row i).r^2+(i:ℝ)*(M.row i).e≤(1+(i:ℝ))*L := by
  have he := F.margin hi (p:=zeroRow L 0 0) (Or.inl hf)
  have hl := (F.rows i hi).1
  have hn := (F.rows i hi).2.2
  have hp : 0<(i:ℝ) := by exact_mod_cast hi
  simp only [slack,zeroRow,idx,price,height,radius,Menu.label] at he
  linear_combination he+(i:ℝ)*hl+(i:ℝ)^2*hn

omit F in
lemma compact_aux (l : ℝ)
    (hl : ∀ i : ℚ, 0< i → (M.row i).l+(M.row i).p+(M.row i).r^2+(i:ℝ)*(M.row i).e≤(1+(i:ℝ))*l)
    (hpos : ∀ i>0,0≤(M.row i).l ∧ 0≤(M.row i).r ∧ 0≤(M.row i).e)
    (hgoal : ∀ i>0,M.target (idx (M.label i))≤M.gain (M.label i)) (hJ : 0≤J) :
    IsCompact (M.ordinary J) := by
  have hn : (Icc (0:ℝ) J).Nonempty := nonempty_Icc.mpr hJ
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn hn
    (f:=fun x => M.target x-M.α*x) (by fun_prop)
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn hn (f:=fun x => (1+x)*l) (by fun_prop)
  let a₁ := M.target s-M.α*s
  let a₂ := (1+t)*l
  let R := (a₂-a₁)/(1-β)
  let K : Set Label := Icc 0 J ×ˢ Icc 0 (a₂-a₁) ×ˢ Icc (a₁-β*R) a₂ ×ˢ
    Icc 0 (1+R) ×ˢ Icc 0 (a₂-a₁)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨i,h₀,rfl⟩
  have hi := h₀.1
  have he : 0<(i:ℝ) := by exact_mod_cast hi
  have hx : (i:ℝ)∈Icc 0 J := ⟨he.le,h₀.2⟩
  obtain ⟨hl₀,hr,hb⟩ := hpos i hi
  have hn₀ := mul_nonneg he.le hb
  have hm : (M.row i).l+(M.row i).p+(M.row i).r^2+(i:ℝ)*(M.row i).e≤a₂ :=
    (hl i hi).trans (ht hx)
  have hg : a₁≤(M.row i).p+β*(M.row i).r^2 := by
    have hq := hgoal i hi
    have hw : a₁≤M.target i-M.α*i := hs hx
    simp only [Menu.label,idx,Menu.gain,price,radius] at hq
    linarith only [hw,hq]
  have hβ : 0<1-β := by rw [β];linarith only [au]
  have hB := mul_nonneg hβ.le (sq_nonneg (M.row i).r)
  have hR : (M.row i).r^2≤R := by
    rw [show R=(a₂-a₁)/(1-β) from rfl,le_div_iff₀ hβ]
    linarith only [hg,hm,hl₀,hn₀]
  have hs₀ : (M.row i).r≤1+R := by
    nlinarith only [hR,sq_nonneg ((M.row i).r-1/2)]
  have hp : (M.row i).p∈Icc (a₁-β*R) a₂ :=
    ⟨by linarith only [hg,mul_le_mul_of_nonneg_left hR bp.le],
     by linarith only [hm,hl₀,hn₀,sq_nonneg (M.row i).r]⟩
  exact ⟨hx,⟨hl₀,by change (M.row i).l≤a₂-a₁;linarith only [hm,hg,hB,hn₀]⟩,hp,⟨hr,hs₀⟩,
    hn₀,by change (i:ℝ)*(M.row i).e≤a₂-a₁;linarith only [hm,hg,hB,hl₀]⟩

lemma compact_rows (hJ : 0≤J) : IsCompact (M.ordinary J) := by
  obtain ⟨l,hl⟩ := F.far
  exact compact_aux l (fun _ hi => F.upper_row hl hi) F.rows (fun _ hi => F.goal _ (M.mem hi)) hJ

lemma compact_labels (hJ : 0≤J) : IsCompact (M.points J) := F.compact.union (F.compact_rows hJ)

end Prepared

end PL01.Family.Coin.Noise.Mean
