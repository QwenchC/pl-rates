import Papers.NoiseThreshold
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {R : Ray}

/-- Unscaled data of §4. At the rational fraction v the actual bend coordinate
is h=d*v, and (turn v).b denotes λ_h. -/
structure Input where
  d : ℝ
  fee : ℝ
  α : ℝ
  u : ℝ
  x : ℝ
  row : ℚ → Row
  turn : ℚ → Turn

def Input.value (c : ℝ) (I : Input) :=
  L*√I.d-I.fee-2*a*I.α+c*(m*(I.u+1)+n*I.x)

def Input.far (I : Input) : Row := ⟨I.fee,0,0,0⟩
def Input.bend (I : Input) (v : ℚ) : Row :=
  let t := I.turn v
  ⟨I.fee-t.k+a*t.r^2/2,-β*t.r^2,t.r,0⟩

structure Feasible (c : ℝ) (I : Input) : Prop where
  d : 0≤I.d
  fee : 0≤I.fee
  extra : 0≤I.α
  disk : I.u^2+I.x^2≤1
  pos : ∀ i>0,0≤(I.row i).l ∧ 0≤(I.row i).r ∧ 0≤(I.row i).e
  target : ∀ i : ℚ, 0 < i → c*a*X*(Y+(i:ℝ)*I.x*X-√(Y^2+(i:ℝ)^2*X^2)) ≤
    (I.row i).p+β*(I.row i).r^2+(i:ℝ)*I.α
  cross : ∀ i>0,∀ j>0,Cross i j (I.row i) (I.row j)
  far : ∀ j>0,Cross 0 j I.far (I.row j)
  rad : 0<I.d → ∀ v∈Ioo (0:ℚ) 1,0≤(I.turn v).r
  rate : 0<I.d → ∀ v∈Ioo (0:ℚ) 1,κ*(I.d-I.d*v)≤(I.turn v).b
  tip : 0<I.d → ∀ v∈Ioo (0:ℚ) 1,I.d*v*(I.turn v).b+(I.turn v).r^2/2≤(I.turn v).k
  step : 0<I.d → ∀ v∈Ioo (0:ℚ) 1,∀ w∈Ioo (0:ℚ) 1,
    (I.turn w).k+((I.turn w).r-(I.turn v).r)^2/2≤
      (I.turn v).k+(I.turn v).b*(I.d*w-I.d*v)
  floor : 0<I.d → ∀ v∈Ioo (0:ℚ) 1,0≤(I.bend v).l
  source : 0<I.d → ∀ v∈Ioo (0:ℚ) 1,∀ j>0,Cross 0 j (I.bend v) (I.row j)

def Input.code (c : ℝ) (I : Input) : Plan :=
  ⟨√I.d,I.d^2,I.fee,I.α,c*I.u,c*I.x,I.row,
   fun v => if 0<I.d then {I.turn v with b:=I.d*(I.turn v).b} else ⟨0,0,0⟩⟩

lemma encode {I : Input} (F : Feasible c I) :
    Valid c (I.code c) ∧ score c (I.code c)=I.value c := by
  constructor
  · refine ⟨F.fee,F.extra,sqrt_nonneg _,?_,?_,F.pos,?_,F.cross,F.far,?_,?_,?_,?_,?_,?_⟩
    · change (√I.d)^4 ≤ I.d^2
      rw [show (√I.d)^4=((√I.d)^2)^2 by ring,sq_sqrt F.d]
    · simp only [Input.code,mul_pow,← mul_add]
      exact mul_le_of_le_one_right (sq_nonneg _) F.disk
    · intro i hi
      simp only [Target,Input.code]
      linear_combination F.target i hi
    · intro v hv
      by_cases e : 0<I.d
      · simpa [Input.code,e] using F.rad e v hv
      simp [Input.code,e]
    · intro v hv
      rcases F.d.eq_or_lt with e|e
      · simp [Input.code,← e]
      simp only [Input.code,ite_eq_left e]
      have hp := F.d
      linear_combination I.d*F.rate e v hv
    · intro v hv
      rcases F.d.eq_or_lt with e|e
      · simp [Input.code,← e]
      simp only [Input.code,ite_eq_left e]
      linear_combination F.tip e v hv
    · intro v hv w hw
      rcases F.d.eq_or_lt with e|e
      · simp [Input.code,← e]
      simp only [Input.code,ite_eq_left e]
      linear_combination F.step e v hv w hw
    · intro v hv
      rcases F.d.eq_or_lt with e|e
      · simpa [Input.code,Plan.bend,← e] using F.fee
      simpa [Input.code,Plan.bend,Input.bend,e] using F.floor e v hv
    intro v hv j hj
    rcases F.d.eq_or_lt with e|e
    · simpa [Input.code,Plan.bend,Input.far,← e] using F.far j hj
    simpa [Input.code,Plan.bend,Input.bend,e] using F.source e v hv j hj
  simp only [Input.code,score,gain,Input.value]
  ring

end PL01.Family.Coin.Noise
