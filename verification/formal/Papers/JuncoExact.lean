import Papers.JuncoMachine
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}
open PL01.Family.Bounds
variable {a b c d : ℤ}

def params (a : ℤ) := (a:ℝ)/60
def col (a b : ℤ) (e : Bool) := seq (params a) (params b) (u e) (v e)

namespace Record
structure Correct (a b c : ℤ) (e : Bool) (i : ℕ) (r : Record) : Prop where
  pos : 0<(r.den:ℝ)
  encode : r.coeff.Encodes (col a b e i) ((r.den:ℝ)*q c^i)
  sumL : (r.l:ℝ)=partialValue (fun j => (col a b e j).s) (q c) i*r.den
  sumR : (r.r:ℝ)=partialValue (fun j => (col a b e j).v) (q c) i*r.den

lemma correct (a b c : ℤ) (e : Bool) (i : ℕ) : Correct a b c e i (run a b c e i) := by
  induction i with
  | zero =>
    refine ⟨by norm_num [run],?_,by simp [partialValue,run],by simp [partialValue,run]⟩
    cases e <;> constructor <;> norm_num [run,base,col,seq,Coeff.initial,u,v]
  | succ i ih =>
    rw [run]
    let w := run a b c e i
    have hf : 0<(fac i:ℝ) := by
      rw [fac];push_cast
      have h := plus
      positivity
    have ht : w.coeff.Encodes (col a b e i) ((w.den:ℝ)*q c^i) := ih.encode
    constructor
    · simp only [update,Int.cast_mul];exact mul_pos ih.pos hf
    · have he : ((w.den*fac i:ℤ):ℝ)*q c^(i+1)=(w.den*q c^i)*c*60*((i:ℝ)+1) := by
        rw [fac,pow_succ]
        push_cast
        have hd := plus
        unfold q
        field_simp
      change (w.coeff.step a b c i).Encodes _ (((w.den*fac i:ℤ):ℝ)*q c^(i+1))
      rw [he]
      exact Digits.step_ok a b c i ht
    · simp only [update,Int.cast_mul,Int.cast_add,ih.sumL,ih.encode.s,
        partialValue,Finset.sum_range_succ]
      ring
    · simp only [update,Int.cast_mul,Int.cast_add,ih.sumR,ih.encode.v,
        partialValue,Finset.sum_range_succ]
      ring
end Record

end PL01.Family.PG.Transfer.Columns
