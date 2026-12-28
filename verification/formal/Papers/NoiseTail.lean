import Papers.NoiseExact
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

/-- The rational target and cross conditions for the problem at infinity. -/
structure Ray where
  fee : ℝ
  u : ℝ
  x : ℝ
  row : ℚ → Row

def Ray.far (R : Ray) : Row := ⟨R.fee,0,0,0⟩
def Ray.val (R : Ray) := m*(R.u+1)+n*R.x-R.fee

structure SectionOK (J : Set ℚ) (R : Ray) : Prop where
  cost : 0≤R.fee
  disk : R.u^2+R.x^2≤1
  pos : ∀ i∈J,0≤(R.row i).l ∧ 0≤(R.row i).r ∧ 0≤(R.row i).e
  goal : ∀ i∈J,Target 1 R.x 0 i (R.row i)
  cross : ∀ i∈J,∀ j∈J,Cross i j (R.row i) (R.row j)
  far : ∀ j∈J,Cross 0 j R.far (R.row j)

abbrev Short := SectionOK (Ioc (0:ℚ) 1)
abbrev Long := SectionOK (Ioi (0:ℚ))
def rates : Set ℝ := {x | ∃ R,Short R ∧ R.val=x}
def slope := sSup rates

variable {R : Ray} {J : Set ℚ}

lemma SectionOK.gain (F : SectionOK J R) : R.val+R.fee≤B := by
  have h := disk_le (x:=R.u) (y:=R.x) (c:=1) (by simpa using F.disk) zero_le_one
  rw [Ray.val,B]
  linarith only [h]

lemma bounded_rates : BddAbove rates := by
  refine ⟨B,?_⟩
  rintro _ ⟨R,F,rfl⟩
  linarith only [F.gain,F.cost]

lemma Short_le (F : Short R) : R.val≤ slope := le_csSup bounded_rates ⟨_,F,rfl⟩

def Ray.plan (R : Ray) : Plan :=
  ⟨0,0,R.fee,0,R.u,R.x,R.row,fun _ => ⟨0,0,0⟩⟩
lemma Long_valid (F : Long R) : Valid 1 R.plan := by
  refine ⟨F.cost,le_rfl,le_rfl,by simp [Ray.plan],by simpa [Ray.plan] using F.disk,
    fun i h => F.pos i h,fun i h => F.goal i h,fun i h j e => F.cross i h j e,
    fun j h => F.far j h,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ _ => le_rfl
  · simp [Ray.plan]
  · simp [Ray.plan]
  · simp [Ray.plan]
  · intro v _;simpa [Ray.plan,Plan.bend] using F.cost
  intro v _ j hj
  rw [show R.plan.bend v=R.far by simp [Ray.plan,Plan.bend,Ray.far]]
  exact F.far j hj

lemma along (F : Long R) (hc : 0≤c) : C+c*R.val ≤ H c := by
  have f := ideal_ok (c:=0) le_rfl (by simp only [bill,zero_mul];exact div_nonneg (mul_nonneg (sub_nonneg.mpr au.le) spos.le) (by norm_num))
  have h := conic f (Long_valid F) le_rfl zero_le_one zero_le_one hc rpos.le
    (by simp [ideal,Ray.plan])
  have he := score_le h (by positivity)
  rw [score_mix,ideal_value] at he
  have h1 : score 1 R.plan=R.val := by simp [Ray.plan,score,gain,Ray.val];ring
  rw [h1] at he
  simp only [ideal,Ray.plan,one_mul,mul_zero,zero_add,mul_one,sub_self,add_zero,zero_mul] at he
  exact he

end PL01.Family.Coin.Noise
