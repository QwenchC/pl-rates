import Papers.ProfileAtan
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Profile
variable {p z v t c q x y r : ℝ} {Q Z : ℝ → ℝ}

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
def approx (t : ℝ) := c₀*t+c₀^3*t^4/3-c₀^5*t^6/5+c₀^5*t^7/3
def qterm (t : ℝ) := c₀^4*t^4+4*c₀^6*t^7/3-c₀^6*t^8/4-4*c₀^8*t^9/5+(13*c₀^8-c₀^10)*t^10/4
def benefit (t : ℝ) := c₀^2*t^4/4-(5-c₀^2)*c₀^4*t^6/4
abbrev right := 𝓝[>] (0:ℝ)

lemma from_factor {f g : ℝ → ℝ} {n : ℕ} (hg : Continuous g)
    (he : ∀ t,f t=t^n*g t) :
    f =O[right] (fun t : ℝ => t^n) := by
  have h := (hg.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi 0) |>.tendsto).isBigO_one ℝ
  exact ((isBigO_refl (fun t : ℝ => t^n) right).mul h).congr (fun t => (he t).symm)
    (fun _ => mul_one _)

lemma residual :
    (fun t => approx t-t*(c₀+(approx t^3/3-approx t^5/5))) =O[right] (fun t : ℝ => t^8) := by
  let f := fun t : ℝ =>
    c₀^25*t^28/1215 - c₀^25*t^27/405 + 2*c₀^25*t^26/675 - 2*c₀^25*t^25/1125 + c₀^25*t^24/1875 -
    c₀^25*t^23/15625 + c₀^23*t^25/243 - 4*c₀^23*t^24/405 + 2*c₀^23*t^23/225 - 4*c₀^23*t^22/1125 +
    c₀^23*t^21/1875 + 5*c₀^21*t^22/243 - 2*c₀^21*t^21/45 + 8*c₀^21*t^20/225 - 14*c₀^21*t^19/1125 +
    c₀^21*t^18/625 + 14*c₀^19*t^19/243 - 8*c₀^19*t^18/81 + 38*c₀^19*t^17/675 - 4*c₀^19*t^16/375 +
    37*c₀^17*t^16/243 - 91*c₀^17*t^15/405 + 8*c₀^17*t^14/75 - 2*c₀^17*t^13/125 - c₀^15*t^14/81 +
    358*c₀^15*t^13/1215 - 209*c₀^15*t^12/675 + 31*c₀^15*t^11/375 - c₀^13*t^11/27 + 203*c₀^13*t^10/405 -
    31*c₀^13*t^9/75 + 2*c₀^13*t^8/25 - 4*c₀^11*t^8/27 + 91*c₀^11*t^7/135 - 23*c₀^11*t^6/75 -
    19*c₀^9*t^5/81 + 31*c₀^9*t^4/45 - c₀^9*t^3/5 - 4*c₀^7*t^2/9 + 8*c₀^7*t/15
  apply from_factor (g:=f) (by unfold f;fun_prop)
  intro t
  unfold approx f
  ring

lemma correction :
    (fun t => approx t^4*(1-benefit t)-qterm t) =O[right] (fun t : ℝ => t^11) := by
  let f := fun t : ℝ =>
    -c₀^26*t^23/324 + c₀^26*t^22/135 - c₀^26*t^21/150 + c₀^26*t^20/375 - c₀^26*t^19/2500 +
    5*c₀^24*t^23/324 - c₀^24*t^22/27 + c₀^24*t^21/30 - 52*c₀^24*t^20/2025 + 109*c₀^24*t^19/4500 -
    c₀^24*t^18/75 + c₀^24*t^17/375 - c₀^22*t^21/324 + 28*c₀^22*t^20/405 - 53*c₀^22*t^19/450 +
    26*c₀^22*t^18/375 - 1559*c₀^22*t^17/22500 + 4*c₀^22*t^16/45 - 7*c₀^22*t^15/150 + c₀^22*t^14/125 -
    c₀^20*t^18/81 + 253*c₀^20*t^17/810 - 329*c₀^20*t^16/675 + 197*c₀^20*t^15/750 - 1763*c₀^20*t^14/10125 +
    2402*c₀^20*t^13/16875 - c₀^20*t^12/25 - c₀^18*t^15/18 + 34*c₀^18*t^14/45 - 1133*c₀^18*t^13/1350 +
    98*c₀^18*t^12/375 - 11807*c₀^18*t^11/40500 + 4*c₀^18*t^10/15 - 3*c₀^18*t^9/50 - 10*c₀^16*t^12/81 +
    2863*c₀^16*t^11/1620 - 389*c₀^16*t^10/225 + 73*c₀^16*t^9/150 - 1358*c₀^16*t^8/3375 + c₀^16*t^7/5 -
    91*c₀^14*t^9/324 + 1058*c₀^14*t^8/405 - 2191*c₀^14*t^7/1350 + 4*c₀^14*t^6/25 - c₀^14*t^5/2 +
    c₀^14*t^4/5 - 10*c₀^12*t^6/27 + 3097*c₀^12*t^5/810 - 31*c₀^12*t^4/15 + 6*c₀^12*t^3/25 - c₀^12*t^2/3 -
    c₀^10*t^3/2 + 452*c₀^10*t^2/135 - 4*c₀^10*t/5 - c₀^8/3
  apply from_factor (g:=f) (by unfold f;fun_prop)
  intro t
  unfold approx benefit qterm f
  ring

end PL01.Family.TwoQuery.Profile
