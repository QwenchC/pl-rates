import Papers.Normalize
/-! Paper II §11. Graded grids of every positive integer size. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Interp.Table
variable {n k : ℕ} {a m t : ℝ} {q : ℕ → ℝ}
variable {A : Fin (n+1) → Fin (n+1) → ℝ} {d : Fin (n+1) → Site E}
variable {Y : Fin (n+1) → ℕ → E} {X : Fin (n+1) → ℝ → E}

variable {j : ℕ} {r : ℝ}

def nodeTime (k j : ℕ) : ℝ := 1-((j:ℝ)/(k:ℝ))^2

lemma mesh (hk : 0 < k) : Partition (2/(k:ℝ)) k (nodeTime k) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨by simp [nodeTime],by simp [nodeTime,hp.ne'],?_,?_⟩
  · intro j hj
    have h : (j:ℝ) ≤ (k:ℝ) := by exact_mod_cast hj
    unfold nodeTime
    refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (sq_nonneg _)⟩
    rw [div_pow,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ (by positivity) h 2
  · intro j hj
    have h : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hj
    simp only [nodeTime,Nat.cast_add,Nat.cast_one,mem_Icc]
    constructor <;> field_simp <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) j]

lemma cost (hk : 0 < k) : Graded (2/(k:ℝ)^2) k (nodeTime k) := by
  intro j _
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [nodeTime,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith

def upperSet (A : Fin (n+1) → Fin (n+1) → ℝ) (a m : ℝ) (k : ℕ) : Set ℝ :=
  {v | ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℝ D)
    (_ : CompleteSpace D) (f : Fin (n+1) → Site D) (Z : Fin (n+1) → ℕ → D),
    Matches A f ∧ (f 0).x = 0 ∧ (f 0).val = 1 ∧
    Grid a m f k (nodeTime k) Z ∧ v = (f (Fin.last n)).val}

def lowerSet (A : Fin (n+1) → Fin (n+1) → ℝ) (a m : ℝ) (k : ℕ) : Set ℝ :=
  {v | ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℝ D)
    (_ : CompleteSpace D) (f : Fin (n+1) → Site D) (Z : Fin (n+1) → ℕ → D),
    Matches A f ∧ (f 0).x = 0 ∧ (f 0).val = 1 ∧
    InnerGrid a m f k (nodeTime k) Z ∧ v = (f (Fin.last n)).val}

def trueSet (A : Fin (n+1) → Fin (n+1) → ℝ) (a m : ℝ) : Set ℝ :=
  {v | ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℝ D)
    (_ : CompleteSpace D) (f : Fin (n+1) → Site D) (F : Smooth D),
    Matches A f ∧ (f 0).x = 0 ∧ (f 0).val = 1 ∧
    Realizes F (a/(1+a)) (-m/(1-m)) (range f) ∧ v = (f (Fin.last n)).val}

theorem include_lower (ha : 0<a) (hm : m≤0) (hs : 0≤a+m) (hk : 0<k) :
    lowerSet A a m k ⊆ trueSet A a m := by
  rintro _ ⟨D,_,_,_,f,Z,h,hx,hv,hg,rfl⟩
  obtain ⟨F,hF⟩ := hg.sufficient ha hm hs (mesh hk)
  exact ⟨D,_,_,_,f,F,h,hx,hv,hF,rfl⟩

theorem include_true (ha : 0<a) (hm : m≤0) (hs : 0≤a+m) (hk : 0<k) :
    trueSet A a m ⊆ upperSet A a m k := by
  rintro _ ⟨D,_,_,hc,f,F,h,hx,hv,hg,rfl⟩
  obtain ⟨X,hX⟩ := (walks_iff ha hm hs f).mp ⟨F,hg⟩
  exact ⟨D,_,_,hc,f,_,h,hx,hv,hX.grid (mesh hk),rfl⟩

lemma upper_bound (hm : m≤0) (hk : 0<k) : BddAbove (upperSet A a m k) := by
  refine ⟨2*(scale A (Fin.last n))^2,?_⟩
  rintro _ ⟨D,_,_,_,f,Z,h,_,hv,hg,rfl⟩
  obtain ⟨h1,h2⟩ := bounds hm (mesh hk) hg h hv (Fin.last n)
  unfold Site.rest at h2
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2,h2,sq_nonneg (scale A (Fin.last n))]

omit [CompleteSpace E] in
lemma ren_walks (G : Walks a m d X) (b : E) (t : ℝ) :
    Walks a m (fun i => ren b t (d i)) (fun i j => shift b t (X i j)) := by
  refine ⟨fun i => by rw [energy]; exact mul_nonneg (sq_nonneg _) (G.nn i),
    fun i => by rw [center,G.tip],?_,?_,fun hm i j => by rw [G.common hm i j]⟩
  · intro i u hu v hv
    rw [norm_delta,rad,mul_left_comm |u-v|]
    exact mul_le_mul_of_nonneg_left (G.travel i u hu v hv) (abs_nonneg _)
  · intro i u hu j
    rw [wall,energy,mul_left_comm (u^2)]
    exact mul_le_mul_of_nonneg_left (G.test i u hu j) (sq_nonneg _)

lemma true_nonempty (ha : 0<a) (hm : m≤0) (hs : 0≤a+m) :
    (trueSet A a m).Nonempty := by
  obtain ⟨e,X,c,_,_,hw,he,he0,_⟩ := reference A ha hs
  obtain ⟨hx,hv⟩ := rescale_start e he0
  obtain ⟨F,hF⟩ := (walks_iff ha hm hs _).mpr
    ⟨_,ren_walks hw (e 0).x (weight (e 0).val)⟩
  exact ⟨_,ℝ,_,_,_,_,F,recenter he _ _,hx,hv,hF,rfl⟩

lemma true_bound (ha : 0<a) (hm : m≤0) (hs : 0≤a+m) :
    BddAbove (trueSet A a m) :=
  (upper_bound hm (by decide : 0<1)).mono (include_true ha hm hs (by decide))

end Interp.Table
end PL01.Family
