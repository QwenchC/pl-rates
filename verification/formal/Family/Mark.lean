import Family.LargeHit
/-! Classification by normalized gradient energy including both transition points. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}

namespace Schedule
variable {h z : ℝ}

def gain (κ : Param) (h : ℝ) := if h ≤ 0 then (1-h)^2 else (factor κ h)^2

/-- For nonzero h this is the normalized gradient energy at either end of a tight step. -/
def energy (κ : Param) (h : ℝ) :=
  if h ≤ 0 ∨ 1+boundary κ ≤ h then 1 else
  if h ≤ 1+critical κ 0 then κ.p else energyAt κ (critSolve κ (h-1))

def Small (κ : Param) (h : ℝ) := 0 < h ∧ h ≤ 1+critical κ 0
def Large (κ : Param) (h : ℝ) := h < 0 ∨ 1+boundary κ ≤ h

lemma casesOf (κ : Param) (hh : h ≠ 0) :
    Small κ h ∨ Large κ h ∨ ∃ z > 0, h=1+critical κ z := by
  rcases lt_or_gt_of_ne hh with ht|ht
  · exact .inr (.inl (.inl ht))
  rcases le_or_gt (1+boundary κ) h with hl|hl
  · exact .inr (.inl (.inr hl))
  rcases le_or_gt h (1+critical κ 0) with hs|hs
  · exact .inl ⟨ht,hs⟩
  obtain ⟨hz,he⟩ := critSolve_spec κ (by linarith only [hs] : critical κ 0 ≤ h-1)
    (by linarith only [hl])
  refine .inr (.inr ⟨_,?_,show h=1+critical κ (critSolve κ (h-1)) by rw [he];ring⟩)
  exact (critical_mono κ |>.lt_iff_lt (le_refl (0:ℝ)) hz).mp (by linarith only [hs,he])

lemma gain_pos (κ : Param) (h : ℝ) : 0 < gain κ h := by
  unfold gain
  split_ifs with hh
  · exact pow_pos (by linarith) _
  apply pow_pos
  rcases le_or_gt h 1 with h'|h'
  · rw [factor,ite_eq_left h']
    change 0 < 1-κ.p*h
    linarith only [κ.pl_lt,mul_le_mul_of_nonneg_left h' κ.pl_pos.le]
  rcases lt_or_ge h (1+boundary κ) with h1|h1
  · exact (sub_pos.mpr h').trans ((le_max_right _ _).trans_lt (middle_gap κ h' h1))
  rw [factor_high κ (by linarith : boundary κ ≤ h-1)]
  exact sub_pos.mpr h'

lemma Small.energy_eq (H : Small κ h) : energy κ h=κ.p := by
  have hx := critical_lt κ (show 0 ≤ (0:ℝ) by norm_num)
  rw [energy,ite_eq_right (not_or.mpr ⟨H.1.not_ge,by linarith only [H.2,hx]⟩),ite_eq_left H.2]

lemma Large.energy_eq (H : Large κ h) : energy κ h=1 := by
  rw [energy,ite_eq_left (H.imp_left LT.lt.le)]

lemma Large.gain_eq (H : Large κ h) : gain κ h=(1-h)^2 := by
  rcases H with hh|hh
  · rw [gain,ite_eq_left hh.le]
  rw [gain,ite_eq_right (by linarith [boundary_pos κ] : ¬h ≤ 0),factor_high κ (by linarith : boundary κ ≤ h-1)]
  ring

lemma critical_energy (κ : Param) (hz : 0 < z) :
    energy κ (1+critical κ z)=energyAt κ z := by
  have h1 := critical_pos κ hz.le
  have h2 := critical_lt κ hz.le
  have h3 := critical_mono κ (le_refl (0:ℝ)) hz.le hz
  rw [energy,ite_eq_right (not_or.mpr ⟨by linarith only [h1],by linarith only [h2]⟩),
    ite_eq_right (by linarith only [h3] : ¬1+critical κ z ≤ 1+critical κ 0),add_sub_cancel_left]
  obtain ⟨ht,he⟩ := critSolve_spec κ h3.le h2
  exact congrArg (energyAt κ) ((critical_mono κ).injOn ht hz.le he)

lemma critical_gain (κ : Param) (hz : 0 < z) :
    gain κ (1+critical κ z)=rho κ z^2 := by
  rw [gain,ite_eq_right (by linarith [critical_pos κ hz.le] : ¬1+critical κ z ≤ 0),
    factor_crit κ hz.le]

lemma energyAt_gt (κ : Param) (hz : 0 < z) : κ.p < energyAt κ z := by
  have h := energyAt_strict κ (le_refl (0:ℝ)) hz.le hz
  simpa [energyAt,Param.p] using h

lemma energyAt_lt (κ : Param) (z : ℝ) : energyAt κ z < 1 := by
  have ha := κ.ha
  rw [energyAt,div_lt_iff₀ (by positivity)]
  linarith

lemma equal_iff (κ : Param) {s : ℝ} (hh : h ≠ 0) (hs : s ≠ 0) :
    energy κ h=energy κ s ↔ (Small κ h ∧ Small κ s) ∨ (Large κ h ∧ Large κ s) ∨ h=s := by
  constructor
  · intro he
    rcases casesOf κ hh with H|H|⟨z,hz,rfl⟩ <;> rcases casesOf κ hs with B|B|⟨w,hw,rfl⟩
    · exact .inl ⟨H,B⟩
    · rw [H.energy_eq,B.energy_eq] at he;exact (κ.pl_lt.ne he).elim
    · rw [H.energy_eq,critical_energy κ hw] at he;exact ((energyAt_gt κ hw).ne he).elim
    · rw [H.energy_eq,B.energy_eq] at he;exact (κ.pl_lt.ne he.symm).elim
    · exact .inr (.inl ⟨H,B⟩)
    · rw [H.energy_eq,critical_energy κ hw] at he;exact ((energyAt_lt κ w).ne he.symm).elim
    · rw [critical_energy κ hz,B.energy_eq] at he;exact ((energyAt_gt κ hz).ne he.symm).elim
    · rw [critical_energy κ hz,B.energy_eq] at he;exact ((energyAt_lt κ z).ne he).elim
    · rw [critical_energy κ hz,critical_energy κ hw] at he
      rw [(energyAt_strict κ).injOn hz.le hw.le he]
      exact .inr (.inr rfl)
  rintro (⟨H,B⟩|⟨H,B⟩|rfl)
  · rw [H.energy_eq,B.energy_eq]
  · rw [H.energy_eq,B.energy_eq]
  · rfl

variable [CompleteSpace E] {F : Smooth E} {x y : E}

lemma upper (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u) (x : E) (h : ℝ) :
    F.f (step F h x) ≤ gain κ h*F.f x := by
  rw [gain]
  split_ifs with hh
  · exact outside (.inl hh) hn x
  simpa using (normalized_rate κ (lt_of_not_ge hh)).upper F pl hf hn x 1

theorem tight_energy (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u)
    (hx : 0 < F.f x) (hh : h ≠ 0) (hy : y=step F h x) (hit : F.f y=gain κ h*F.f x) :
    ‖F.g x‖^2=2*energy κ h*F.f x ∧ ‖F.g y‖^2=2*energy κ h*F.f y := by
  rcases casesOf κ hh with H|H|⟨z,hz,rfl⟩
  · rw [H.energy_eq]
    rw [gain,ite_eq_right H.1.not_ge] at hit
    rcases le_or_gt h 1 with hb|hb
    · rw [factor,ite_eq_left hb] at hit
      exact small_hit pl hf hx H.1 hb hy hit
    apply short_hit pl hf hx (d:=h-1) (by linarith only [hb]) (by linarith only [H.2])
    · rwa [add_sub_cancel]
    · rwa [add_sub_cancel]
  · rw [H.energy_eq,mul_one]
    rw [H.gain_eq] at hit
    exact large_hit pl hf hn H hy hit
  rw [critical_gain κ hz] at hit
  rw [critical_energy κ hz]
  have hp : Peak κ z F x y := ⟨hz,pl,hf,hn,hx,hy,hit⟩
  exact ⟨hp.gradient_energy,hp.next_energy⟩

end Schedule
#print axioms Schedule.equal_iff
#print axioms Schedule.tight_energy
end PL01.Family
