import Papers.SlateTax
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

def center (w h n : ℕ) := radix h*repeatOnes w n
def changeBase (w h k n x : ℕ) := x+center w k n-center w h n
def centered (w h n pos neg : ℕ) := pos+center w h n-neg

lemma centered_ok (hh : h<w) (he : (x:ℤ)-y=evalZ w n F)
    (hb : ∀ i< n,-(radix h:ℤ)≤F i ∧ F i<(radix h:ℤ)) :
    Signed w h n (centered w h n x y) F := by
  refine ⟨hh,?_,hb⟩
  have hv := bump_eval hh (fun i hi => (hb _ hi).1)
  have hs : ((center w h n):ℤ)=radix h*(repeatOnes w n:ℤ) := by simp [center]
  unfold centered
  omega

lemma changeBase_ok (hh : k<w) (D : Signed w h n x F)
    (hs : taxi n F<radix k) : Signed w k n (changeBase w h k n x) F := by
  apply centered_ok hh (y:=center w h n)
  · rw [D.value,center,Nat.cast_mul];ring
  intro i hi
  have he := (taxi_bound hi F).trans_lt hs
  omega

lemma eval_sum (w n : ℕ) (F G : ℕ → ℤ) :
    evalZ w n (fun i => F i+G i)=evalZ w n F+evalZ w n G := by
  simp only [evalZ,add_mul,sum_add_distrib]
lemma eval_diff (w n : ℕ) (F G : ℕ → ℤ) :
    evalZ w n (fun i => F i-G i)=evalZ w n F-evalZ w n G := by
  simp only [evalZ,sub_mul,sum_sub_distrib]
lemma eval_mul (w n : ℕ) (F : ℕ → ℤ) (k : ℤ) :
    evalZ w n (fun i => k*F i)=k*evalZ w n F := by
  rw [evalZ,evalZ,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc ..
lemma eval_congr (hfg : ∀ i< n,F i=G i) (w : ℕ) : evalZ w n F=evalZ w n G :=
  sum_congr rfl fun _ hi => by rw [hfg _ (mem_range.mp hi)]
lemma taxi_congr (hfg : ∀ i< n,F i=G i) : taxi n F=taxi n G :=
  sum_congr rfl fun _ hi => by rw [hfg _ (mem_range.mp hi)]
lemma Signed.centered (D : Signed w h n x F) : (x:ℤ)-center w h n=evalZ w n F := by
  rw [D.value,center,Nat.cast_mul];ring
lemma Signed.congr (D : Signed w h n x F) (hfg : ∀ i< n,F i=G i) : Signed w h n x G :=
  ⟨D.wide,by rw [D.value,eval_congr hfg],fun i hi => by rw [← hfg i hi];exact D.limits _ hi⟩

end PL01.Family.TwoQuery.Slate
