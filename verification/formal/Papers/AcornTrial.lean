import Papers.AcornData
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

def trial (x : ℝ) : Point Upper.cfg := fun i => (rows i.val).value.eval x
lemma trial_cont : Continuous trial := continuous_pi (fun _ => Seven.eval_ct _)
lemma entries (i : ℕ) (h : Upper.cfg.n≤ i) : rows i=Pack.nil := by
  change 6≤ i at h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

lemma expand_args (V : ℝ → Point Upper.cfg)
    (hv : ∀ i,Along (fun t => V t i) (rows i.val).value) (i : ℕ) :
    Along (fun t => args t (V t) i) (argPack i).value := by
  cases i with
  | zero =>
    rw [argPack,Pack.point_ok]
    exact Along.time
  | succ j =>
    rw [argPack]
    by_cases h : j<Upper.cfg.n
    · simp only [args,Slate.extend,dite_eq_left h]
      exact hv ⟨j,h⟩
    simp only [args,Slate.extend,dite_eq_right h,entries _ (le_of_not_gt h),Pack.nil_ok]
    exact Along.scalar _

lemma trial_args (i : ℕ) : Along (fun t => args t (trial t) i) (argPack i).value :=
  expand_args trial (fun _ => Along.poly _) i

lemma junction : trial 0=Upper.path 0 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := Upper.Start.solution
  funext i
  change Fin 6 at i
  change (rows i.val).value.eval 0=Upper.path 0 i
  rw [Seven.at_zero]
  fin_cases i
  · change (rows 0).value.a0=Upper.Start.Z.X
    rw [h₀]
    norm_num [rows,Pack.value,Seven.map,Pack.scale,Pack.bot,Row.read,Pack.c,Upper.Data.c]
    ring
  · change (rows 1).value.a0=Upper.Start.Z.B
    rw [h₁]
    norm_num [rows,Pack.value,Seven.map,Pack.scale,Pack.bot,Row.read,Pack.c,Upper.Data.c]
  · change (rows 2).value.a0=Upper.Start.Z.Z
    rw [h₂]
    norm_num [rows,Pack.value,Seven.map,Pack.scale,Pack.bot,Row.read,Pack.c,Upper.Data.c]
    ring
  · change (rows 3).value.a0=Upper.Start.Z.U
    rw [h₃]
    norm_num [rows,Pack.value,Seven.map,Pack.scale,Pack.bot,Row.read,Pack.c,Upper.Data.c]
  · change (rows 4).value.a0=Upper.Start.Z.K
    rw [h₄]
    norm_num [rows,Pack.value,Seven.map,Pack.scale,Pack.bot,Row.read,Pack.c,Upper.Data.c]
  · change (rows 5).value.a0=Upper.Start.Z.V
    rw [h₅]
    norm_num [rows,Pack.value,Seven.map,Pack.scale,Pack.bot,Row.read,Pack.c,Upper.Data.c]
    ring

end PL01.Family.TwoQuery.Slate.Expansion

