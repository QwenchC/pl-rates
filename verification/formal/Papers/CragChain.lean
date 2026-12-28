import Papers.CragPitch
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

namespace Origin
variable (O : Origin S)

include O
theorem linked : Linked S := by
  obtain ⟨i,j,hi,hj,hj',h₁,h₂⟩ := O.ends
  obtain ⟨n,hn,hδ,hμ⟩ := size S hi j
  let B := grid i j n '' Iic n
  let F := O.knot i '' B
  have hB : B.Finite := (finite_Iic n).image _
  have small (x) (hx : x∈B) : x∈Icc i j := by
    obtain ⟨m,hm,rfl⟩ := hx
    exact grid_range hj.le hn hm
  have band (x) (hx : x∈B) : x∈Ioo (0:ℚ) 1 :=
    ⟨hi.trans_le (small _ hx).1,(small _ hx).2.trans_lt hj'⟩
  have hL : i∈B := ⟨0,Nat.zero_le _,grid_zero _ _ _⟩
  have hR : j∈B := ⟨n,mem_Iic.mpr le_rfl,grid_end _ _ hn⟩
  have hr : Chain S F (O.knot i i) (O.knot i j) := by
    refine ⟨hB.image _,mem_image_of_mem _ hL,mem_image_of_mem _ hR,
      by rw [O.position,sub_self,mul_zero],h₁,?_,?_,?_,?_,?_,?_,fun _ hz => O.cover hi hj hj' h₂ hn hδ hμ hz⟩
    · apply le_trans _ (O.stiffness i (band _ hL))
      apply mul_le_mul_of_nonneg_left _ kp.le
      linarith only [h₂,mul_nonneg O.dp.le (show (0:ℝ)≤ i by exact_mod_cast hi.le)]
    · rintro _ ⟨x,hx,rfl⟩;exact O.keep _ (band _ hx)
    · rintro _ ⟨x,hx,rfl⟩;exact O.positive _ (band _ hx)
    · rintro _ ⟨x,hx,rfl⟩
      rw [O.position,O.position]
      have ha := small _ hx
      exact ⟨mul_nonneg O.dp.le (sub_nonneg.mpr (by exact_mod_cast ha.1)),
        mul_le_mul_of_nonneg_left (sub_le_sub (by exact_mod_cast ha.2) le_rfl) O.dp.le⟩
    · rintro _ ⟨x,hx,rfl⟩ e
      rw [O.position] at e
      have he : x=i := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left O.dp.ne')
      rw [he]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact O.lines i (band _ hx) (band _ hy)
  exact hr.connect (by rintro _ ⟨x,hx,rfl⟩; exact O.ahead i (band x hx))
    (by rintro _ ⟨x,hx,rfl⟩;exact O.reserve hi (band x hx)) (O.normal i i) (O.normal i j)
end Origin

end PL01.Family.Coin.Noise.OracleGame.Ladder
