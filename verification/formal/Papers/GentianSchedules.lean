import Papers.GentianLower
import Family.Schedule
import Family.PairSample
import PL01.Orbit
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Interp.Table.Example
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {k j : ℕ} {h b : ℝ} {d : Fin 3 → Site E} {Y : Fin 3 → ℕ → E}

open Schedule Check
/-- Every real Hilbert-space objective gives a normalized table. Compressing only
    after forming all three observations removes any dimension restriction. -/
theorem samples (F : Smooth E) (hp : PL F (1/2)) (hl : Strong F 0)
    (hn : ∀ u,0≤F.f u) (x : E) (hx : 0<F.f x) (h b : ℝ) :
    F.f (run F x [h,b])/F.f x ∈trueSet (plan h b) 1 0 := by
  let f : E → Site E := fun y => ⟨y,F.f y,F.g y⟩
  let z : Fin 3 → Site E := ![f x,f (PL01.step F h x),f (PL01.step F b (PL01.step F h x))]
  have hz : Matches (plan h b) z := follows_iff.mpr ⟨rfl,rfl⟩
  obtain ⟨o,_,ho,_⟩ := orbit_limit (h:=1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hp hn x
  have hr : Realizes F ((1:ℝ)/(1+1)) (-0/(1-0)) (range z) := by
    norm_num
    refine ⟨hl,?_,IsLeast.isGLB ⟨⟨o,ho⟩,by rintro _ ⟨u,rfl⟩;exact hn u⟩,?_⟩
    · simpa using hp
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> exact ⟨rfl,rfl⟩
  obtain ⟨W,hw⟩ := (walks_iff (a:=1) (m:=0) one_pos le_rfl (by norm_num) z).mp ⟨F,hr⟩
  have h₀ : 0<(z 0).val := hx
  let q := weight (z 0).val
  let t := (z 0).x
  have hv := rescale_start z h₀
  obtain ⟨L,hL⟩ := shrink (fun i => ren t q (z i))
  apply (compressed one_pos le_rfl (by norm_num)).mpr
  refine ⟨_,_,project_table (recenter hz t q) L,?_,hv.2,
    project_walk hL le_rfl (ren_walks hw t q),?_⟩
  · change L (ren t q (z 0)).x=0
    exact (congrArg L hv.1).trans (map_zero _)
  exact (rescale_val h₀ t (z 2)).symm

theorem schedule_set (h b : ℝ) :
    scores.{0} C [h,b]=trueSet (plan h b) 1 0 := by
  ext r
  constructor
  · rintro ⟨D,_,_,_,F,x,hp,hl,hn,hx,rfl⟩
    rw [C_p] at hp
    rw [C_lower] at hl
    exact samples F hp hl hn x hx h b
  rintro ⟨D,_,_,_,z,F,hz,_,hv,hr,rfl⟩
  obtain ⟨hl,hp,hm,hf⟩ := hr
  refine ⟨D,_,_,_,F,(z 0).x,?_,?_,fun u => hm.1 (mem_range_self u),?_,?_⟩
  · rw [C_p];norm_num at hp;exact hp
  · rw [C_lower];simpa using hl
  · rw [(hf _ (mem_range_self _)).1,hv];norm_num
  have ha : PL01.step F h (z 0).x=(z 1).x := by
    rw [PL01.step,(hf _ (mem_range_self _)).2,(follows_iff.mp hz).1]
  have hb : PL01.step F b (z 1).x=(z 2).x := by
    rw [PL01.step,(hf _ (mem_range_self _)).2,(follows_iff.mp hz).2]
  rw [run,run,run,ha,hb,(hf _ (mem_range_self _)).1,(hf _ (mem_range_self _)).1,hv,div_one]
  rfl

theorem exact (h b : ℝ) : Schedule.worst C [h,b]=subopt h b := by
  rw [Schedule.worst,schedule_set]
  rfl

end PL01.Family.Interp.Table.Example
