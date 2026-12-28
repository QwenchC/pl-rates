import Family.Pivot
/-! Two consecutive pieces and the budget for moving the vertex two places. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Choice

variable (κ : Param) (D : Axes E) {i j : ℕ} {u : E × ℝ}

local notation "C" => (zig κ)
local notation "r" => (rho κ (starZ κ))
local notation "Sg" => (Pattern.chain (zig κ) D)

lemma ratioMag (i : ℕ) : κ.seqC*(κ.d*mag κ i)=mag κ (i+1) := by
  rw [magSucc,← mul_assoc,Param.seqC,div_mul_cancel₀ _ κ.dpos.ne']

lemma denMag (i : ℕ) : κ.d/r*mag κ (i+1)=κ.d*mag κ i := by
  rw [magSucc,← mul_assoc,div_mul_cancel₀ _ (C).rpos.ne']

lemma ratio_lt : starZ κ < κ.d/r := (lt_div_iff₀ (C).rpos).mpr (cz κ)

lemma ratio_le : κ.d/r < κ.seqC :=
  ((div_lt_one (C).rpos).mpr (crit_gap_high κ (star_spec κ).1.le)).trans κ.cgt

lemma δStep (i : ℕ) (p : E) :
    δ κ D i p=κ.seqC*X κ D (i+1) p-Y κ D (i+1) p := by
  rw [(exchange κ D i p).1,(exchange κ D i p).2,mul_add,ratioMag]
  unfold δ deficit
  ring

lemma δPair (i : ℕ) (p : E) :
    δ κ D (i+2) p=δ κ D i p+(κ.seqC-κ.d/r)*mag κ (i+2) := by
  rw [δStep κ D i p,δ,deficit,(exchange κ D (i+1) p).1,(exchange κ D (i+1) p).2,
    sub_mul,denMag]
  ring

lemma δMono (i : ℕ) (p : E) : δ κ D i p ≤ δ κ D (i+2) p := by
  rw [δPair]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (ratio_le κ).le) (magPos κ _).le)

lemma tiltPair (i : ℕ) (p : E) :
    tilt κ D i p+allowance κ (mag κ i) ≤ tilt κ D (i+2) p := by
  have hr := (C).rpos
  have he : mag κ (i+2) ≤ mag κ i := by
    apply le_trans _ (show mag κ (i+1) ≤ mag κ i by
      rw [magSucc];exact mul_le_of_le_one_left (magPos κ i).le (C).rlt.le)
    rw [magSucc]
    exact mul_le_of_le_one_left (magPos κ (i+1)).le (C).rlt.le
  have hh := pairBalance κ (magPos κ (i+2)).le he
  have hxy : Y κ D (i+2) p=Y κ D i p+(mag κ (i+2)+κ.d*mag κ i) := by
    rw [(exchange κ D (i+1) p).2,(exchange κ D i p).1]
    ring
  have hδ := δPair κ D i p
  unfold tilt buffer
  unfold buffer deficit at hh
  unfold δ at hδ
  rw [hδ,hxy]
  linarith only [hh]

lemma δArc (hu : u ∈ (Sg).block i) : δ κ D i u.1 ≤ 0 := by
  obtain ⟨t,ht,hx,hy⟩ := onChart κ D hu
  rw [δ,deficit,hx,hy]
  linarith only [secant κ ((C).basis D i) (pow_pos (C).rpos i) ht]

lemma δEnd (i : ℕ) : δ κ D i ((C).basePt D (i+1))=0 := by
  rw [δStep,X,Y,sub_self,inner_zero_left,inner_zero_left,mul_zero,sub_zero]

lemma pastRaw (hu : u ∈ (Sg).block j) (h : j < i) : u ∈ (Sg).K ∧ r^i ≤ u.2 :=
  ⟨subset_closure (mem_iUnion.mpr ⟨_,hu⟩),
    (pow_le_pow_of_le_one (C).rpos.le (C).rlt.le (Nat.succ_le_of_lt h)).trans ((Sg).interval j u hu).1⟩

lemma tiltArc (hu : u ∈ (Sg).block i) :
    -allowance κ (mag κ (i+1)) ≤ tilt κ D (i+1) u.1 := by
  obtain ⟨h1,h2⟩ := pastRaw κ D hu (Nat.lt_succ_self _)
  have hx := (pastAlign κ D (i+1) h1 h2).2
  have hy : Y κ D (i+1) u.1 ≤ mag κ (i+1) := by
    rw [(exchange κ D i u.1).2]
    exact add_le_of_nonpos_left (arcLengths κ D hu).1
  apply nearBalance κ hx
  unfold deficit
  linarith only [hx,mul_le_mul_of_nonneg_left hy (widthPos κ).le]

lemma tiltTwo (hu : u ∈ (Sg).block i) :
    -allowance κ (mag κ (i+2)) ≤ tilt κ D (i+2) u.1 := by
  obtain ⟨h1,h2⟩ := pastRaw κ D hu (show i < i+2 by omega)
  apply nearBalance κ (pastAlign κ D (i+2) h1 h2).2
  change δ κ D (i+2) u.1 ≤ _
  rw [δPair]
  exact (add_le_of_nonpos_left (δArc κ D hu)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (ratio_lt κ).le _) (magPos κ (i+2)).le)

lemma tiltBound (i : ℕ) (hu : u ∈ (Sg).block j) (h : j < i) :
    -allowance κ (mag κ i) ≤ tilt κ D i u.1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases (show i=j+1 ∨ i=j+2 ∨ j+2 < i by omega) with he|he|he
    · subst i;exact tiltArc κ D hu
    · subst i;exact tiltTwo κ D hu
    obtain ⟨a,rfl⟩ : ∃ a, i=a+2 := ⟨i-2,by omega⟩
    have h0 : 0 ≤ allowance κ (mag κ (a+2)) :=
      mul_nonneg (mul_nonneg (half_pos κ.dpos).le (widthPos κ).le) (magPos κ _).le
    linarith only [ih a (by omega) (by omega),tiltPair κ D a u.1,h0]

lemma tiltBeyond (hu : u ∈ (Sg).block j) (h : j+2 < i) :
    0 ≤ tilt κ D i u.1 := by
  obtain ⟨a,rfl⟩ : ∃ a, i=a+2 := ⟨i-2,by omega⟩
  linarith only [tiltBound κ D a hu (by omega),tiltPair κ D a u.1]

lemma pastOne (hu : u ∈ (Sg).block i) (hd : 0 < δ κ D (i+1) u.1) :
    κ.seqB*δ κ D (i+1) u.1^2 < (κ.seqC-starZ κ)^2*gain κ D (i+1) u := by
  obtain ⟨h1,h2⟩ := pastRaw κ D hu (Nat.lt_succ_self _)
  obtain ⟨hy,hx⟩ := pastAlign κ D (i+1) h1 h2
  obtain ⟨hb,he⟩ := pastScore κ D hu
  exact past_near κ hy hx hb he hd

lemma pastTwo (hu : u ∈ (Sg).block i) (hd : 0 < δ κ D (i+2) u.1) :
    κ.seqB*δ κ D (i+2) u.1^2 < (κ.seqC-starZ κ)^2*gain κ D (i+2) u := by
  have hδ : δ κ D (i+2) u.1 ≤ δ κ D (i+2) ((C).basePt D (i+1)) := by
    rw [δPair,δPair,δEnd]
    exact add_le_add_left (δArc κ D hu) _
  have hg : gain κ D (i+2) ((Sg).data (i+1)) ≤ gain κ D (i+2) u :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right
      ((Sg).behind (show i < i+2 by omega) hu) _) (by norm_num)
  have h := pastOne κ D ((Sg).left (i+1)) (hd.trans_le hδ)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hδ 2) κ.seqBpos.le)
    (h.trans_le (mul_le_mul_of_nonneg_left hg (sq_nonneg _)))

lemma pastStrict (hu : u ∈ (Sg).block j) (h : j < i) (hd : 0 < δ κ D i u.1) :
    κ.seqB*δ κ D i u.1^2 < (κ.seqC-starZ κ)^2*gain κ D i u := by
  rcases (show i=j+1 ∨ i=j+2 ∨ j+2 < i by omega) with he|he|he
  · subst i;exact pastOne κ D hu hd
  · subst i;exact pastTwo κ D hu hd
  obtain ⟨h1,h2⟩ := pastRaw κ D hu h
  exact past_far κ (tiltBeyond κ D hu he) (pastXY κ D i h1 h2).1 hd

#print axioms pastStrict
end Choice
end PL01.Family
