import Papers.NoiseCompare
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {J K' : Finset ℚ}

/-- We always keep the half index to bound the size of each relaxation.
The remaining finitely many indices can be chosen in any order. -/
def uses (J : Finset ℚ) (i : ℚ) := i=1/2 ∨ i∈J

structure Part (c : ℝ) (J : Finset ℚ) (A : Plan) : Prop where
  cost : 0 ≤ A.fee
  extra : 0 ≤ A.α
  root : 0 ≤ A.root
  bound : A.root^4 ≤ A.T
  disk : A.U^2+A.Xc^2 ≤ c^2
  pos : ∀ i,uses J i → 0< i → 0 ≤ (A.row i).l ∧ 0 ≤ (A.row i).r ∧ 0 ≤ (A.row i).e
  goal : ∀ i,uses J i → 0< i → Target c A.Xc A.α i (A.row i)
  cross : ∀ i,uses J i → 0< i → ∀ j,uses J j → 0<j → Cross i j (A.row i) (A.row j)
  far : ∀ j,uses J j → 0<j → Cross 0 j A.far (A.row j)
  rad : ∀ v,uses J v → v∈Ioo (0:ℚ) 1 → 0 ≤ (A.turn v).r
  rate : ∀ v,uses J v → v∈Ioo (0:ℚ) 1 → κ*A.T*(1-v) ≤ (A.turn v).b
  tip : ∀ v,uses J v → v∈Ioo (0:ℚ) 1 → (v:ℝ)*(A.turn v).b+(A.turn v).r^2/2 ≤ (A.turn v).k
  step : ∀ v,uses J v → v∈Ioo (0:ℚ) 1 → ∀ w,uses J w → w∈Ioo (0:ℚ) 1 →
    (A.turn w).k+((A.turn w).r-(A.turn v).r)^2/2 ≤ (A.turn v).k+(A.turn v).b*((w:ℝ)-v)
  floor : ∀ v,uses J v → v∈Ioo (0:ℚ) 1 → 0 ≤ (A.bend v).l
  source : ∀ v,uses J v → v∈Ioo (0:ℚ) 1 → ∀ j,uses J j → 0<j → Cross 0 j (A.bend v) (A.row j)

def partialValues (c : ℝ) (J : Finset ℚ) := {x : ℝ | ∃ A, Part c J A ∧ score c A=x}
def upperValue (c : ℝ) (J : Finset ℚ) := sSup (partialValues c J)

lemma Valid.part (F : Valid c A) (J : Finset ℚ) : Part c J A :=
  ⟨F.cost,F.extra,F.root,F.bound,F.disk,fun i _ => F.pos i,fun i _ => F.goal i,
    fun i _ h j _ => F.cross i h j,fun j _ => F.far j,fun v _ => F.rad v,
    fun v _ => F.rate v,fun v _ => F.tip v,fun v _ h w _ => F.step v h w,
    fun v _ => F.floor v,fun v _ h j _ => F.source v h j⟩

lemma Part.less (F : Part c J A) (h : K'≤J) : Part c K' A := by
  have u (i : ℚ) (e : uses K' i) : uses J i := e.imp_right fun he => h he
  exact ⟨F.cost,F.extra,F.root,F.bound,F.disk,fun i e => F.pos i (u i e),fun i e => F.goal i (u i e),
    fun i e hi j f => F.cross i (u i e) hi j (u j f),fun j f => F.far j (u j f),
    fun v e => F.rad v (u v e),fun v e => F.rate v (u v e),fun v e => F.tip v (u v e),
    fun v e hv w f => F.step v (u v e) hv w (u w f),fun v e => F.floor v (u v e),
    fun v e hv j f => F.source v (u v e) hv j (u j f)⟩

end PL01.Family.Coin.Noise
