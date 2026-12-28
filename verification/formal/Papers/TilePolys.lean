import Papers.SignPlots
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
def quota (ℓ u : ℝ) :=
  65/112+7/32*(ℓ-u)+2/5*u
def bias (q ℓ u : ℝ) :=
  q*(1-3/2*(ℓ-u))
def shape (m : ℝ) :=
  105-42*m-18*m^2-10*m^3
def lead (q ℓ : ℝ) :=
  2*q*(1-ℓ)*(315-shape (ℓ*q))
def trail (q ℓ : ℝ) :=
  315*(1+q)*(1-ℓ*q)-2*q*(1-ℓ)*shape (ℓ*q)
def obstruct (q ℓ : ℝ) :=
  lead q ℓ ^ 2*(1-ℓ*q)-(1-q)*trail q ℓ ^ 2-1
def front (q y : ℝ) :=
  1+1/2*q*(1+y)
def rear (q y h : ℝ) :=
  1+q*y+h*(1-q*y^2)
def speed (q y h : ℝ) :=
  q-2*h*q*y
def rise (y a : ℝ) :=
  1+y-y*a
def slide (q y a : ℝ) :=
  a-q*y*(1+y)
def omega (q ℓ u y a d : ℝ) :=
  let w := 1-q*y^2
  let b := 1+y
  (w*(a-b*d)-q*b^2)*(1-ℓ*q*y^2)+u*w*a^2+3*q*y*(1-ℓ)*b*a
def disc (q ℓ x y a d : ℝ) :=
  let i := rise y a
  let j := slide q y a
  (j-q*i)^2*(1+x)^2*(1-q*y^2)*(1-ℓ*q*y^2)-
    (j-q*y*i)^2*(1+x-d*x*(1-y))^2*(1-q)*(1-ℓ*q)
def floorV (ℓ u : ℝ) :=
  (1-ℓ)*(1-u)*1/2
def part (q ℓ y a m : ℝ) :=
  (q*rise y a+m*slide q y a)*((1+y)*(1-ℓ*q*y^2)+ℓ*y*(1-q*y^2)*a)
def bright (q ℓ u y a m : ℝ) :=
  part q ℓ y a m+floorV ℓ u*(1-q*y^2)*a*(q*rise y a+m*y*slide q y a)
def dark (q ℓ u y a d m : ℝ) :=
  part q ℓ y a m+(1-m*y)*omega q ℓ u y a d+(1-ℓ)*m*y*(1-q*y^2)*a^2
def darkA (q ℓ u y a d m : ℝ) :=
  dark q ℓ u y a d m+(1-q*y^2)*slide q y a*((1-m*y)*floorV ℓ u*a)
def darkB (q ℓ u y a d m : ℝ) :=
  dark q ℓ u y a d m+(1-q*y^2)*slide q y a*(floorV ℓ u*a+m*(1+y))
def major (q ℓ y : ℝ) :=
  2*(1-q)*(1-ℓ*q)+q*(1+ℓ-2*ℓ*q)*(1-y^2)
def short (q ℓ y a g : ℝ) :=
  2*(1-q)*g-major q ℓ y*(1-q*y^2)*a*(a-1+q*y)
def long (q ℓ y a g : ℝ) :=
  (1+q*y)*(2*(1-q))*g-major q ℓ y*(1-q*y^2)*a*((1+q*y)*a-q*(1-y^2))
namespace Calc
def quota (ℓ u : Plot) :=
  (frac 65 112)+(frac 7 32)*(ℓ-u)+(frac 2 5)*u
def bias (q ℓ u : Plot) :=
  q*(1-(frac 3 2)*(ℓ-u))
def shape (m : Plot) :=
  105-42*m-18*m^2-10*m^3
def lead (q ℓ : Plot) :=
  2*q*(1-ℓ)*(315-shape (ℓ*q))
def trail (q ℓ : Plot) :=
  315*(1+q)*(1-ℓ*q)-2*q*(1-ℓ)*shape (ℓ*q)
def obstruct (q ℓ : Plot) :=
  lead q ℓ ^ 2*(1-ℓ*q)-(1-q)*trail q ℓ ^ 2-1
def front (q y : Plot) :=
  1+(frac 1 2)*q*(1+y)
def rear (q y h : Plot) :=
  1+q*y+h*(1-q*y^2)
def speed (q y h : Plot) :=
  q-2*h*q*y
def rise (y a : Plot) :=
  1+y-y*a
def slide (q y a : Plot) :=
  a-q*y*(1+y)
def omega (q ℓ u y a d : Plot) :=
  let w := 1-q*y^2
  let b := 1+y
  (w*(a-b*d)-q*b^2)*(1-ℓ*q*y^2)+u*w*a^2+3*q*y*(1-ℓ)*b*a
def disc (q ℓ x y a d : Plot) :=
  let i := rise y a
  let j := slide q y a
  (j-q*i)^2*(1+x)^2*(1-q*y^2)*(1-ℓ*q*y^2)-
    (j-q*y*i)^2*(1+x-d*x*(1-y))^2*(1-q)*(1-ℓ*q)
def floorV (ℓ u : Plot) :=
  (1-ℓ)*(1-u)*(frac 1 2)
def part (q ℓ y a m : Plot) :=
  (q*rise y a+m*slide q y a)*((1+y)*(1-ℓ*q*y^2)+ℓ*y*(1-q*y^2)*a)
def bright (q ℓ u y a m : Plot) :=
  part q ℓ y a m+floorV ℓ u*(1-q*y^2)*a*(q*rise y a+m*y*slide q y a)
def dark (q ℓ u y a d m : Plot) :=
  part q ℓ y a m+(1-m*y)*omega q ℓ u y a d+(1-ℓ)*m*y*(1-q*y^2)*a^2
def darkA (q ℓ u y a d m : Plot) :=
  dark q ℓ u y a d m+(1-q*y^2)*slide q y a*((1-m*y)*floorV ℓ u*a)
def darkB (q ℓ u y a d m : Plot) :=
  dark q ℓ u y a d m+(1-q*y^2)*slide q y a*(floorV ℓ u*a+m*(1+y))
def major (q ℓ y : Plot) :=
  2*(1-q)*(1-ℓ*q)+q*(1+ℓ-2*ℓ*q)*(1-y^2)
def short (q ℓ y a g : Plot) :=
  2*(1-q)*g-major q ℓ y*(1-q*y^2)*a*(a-1+q*y)
def long (q ℓ y a g : Plot) :=
  (1+q*y)*(2*(1-q))*g-major q ℓ y*(1-q*y^2)*a*((1+q*y)*a-q*(1-y^2))
def pack : Radix := ⟨208,10,12⟩
def thin : Radix := ⟨196,11,20⟩
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Tile
