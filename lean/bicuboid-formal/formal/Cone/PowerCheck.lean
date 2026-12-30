import Cone.Tiny

namespace HexMesh.Cone.Sweep.Params
noncomputable section
open Filter Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable (p : Params)

/- Two seams. The order of corners in the second sweep is reversed to
keep the red corners first. Each x,y is the local expression of the two
poles, in the starting frame of that side. -/

def skip1 : Cut := ⟨true,false,false⟩
def skip2 : Cut := ⟨false,true,false⟩
def skip3 : Cut := ⟨false,false,true⟩
def skip0 : Cut := uncut

def x00 (e : ℝ) : Rate :=
  ⟨-(2*e^2*p.x + 2*e*p.v + e - 2)/2,
    e*(4*e*p.x + 4*p.v + 1)/4,
    -(4*e^2*p.x - e^2 + e - 4)/(4*e),
    -(4*e^2*p.x + 4*e*p.v + e - 8)/4⟩
def y00 (e : ℝ) : Rate :=
  ⟨-e*(4*e*p.x - 4*p.m + 4*p.v + 1)/4,
    e^2*p.x - e*p.m + e*p.v + 1,
    -e*(-4*p.m^2 - p.m + 4*p.x - 1)/4,
    -e^2*p.x + e*p.m - e*p.v + 1⟩
def s00 (e : ℝ) : Rate :=
  ⟨1,
    p.m + 1,
    -p.m + 8/e,
    e^2⟩

def x01 (e : ℝ) : Rate :=
  ⟨-e*(4*e*p.m^2 + e*p.m + e - 4*p.m + 4*p.v + 1)/4,
    (4*e^2*p.m^2 + e^2*p.m + e^2 - 4*e*p.m + 4*e*p.v + 4)/4,
    e^2*p.m*(-4*p.m^2 - p.m + 4*p.x - 1)/4,
    -(4*e^2*p.m^2 + e^2*p.m + e^2 - 4*e*p.m + 4*e*p.v - 4)/4⟩
def y01 (e : ℝ) : Rate :=
  ⟨-e*(e + 4*p.v + 1)/4,
    (e^2 + 4*e*p.v + 4)/4,
    p.m*(4*e^2*p.x - e^2 + e - 4)/4,
    -(e^2 + 4*e*p.v - 4)/4⟩
def s01 (e : ℝ) : Rate :=
  ⟨1,
    1,
    8/(e*p.m),
    1⟩

def x10 (e : ℝ) : Rate :=
  ⟨e*(-p.m + 4*p.v)/(4*p.m),
    e/4,
    e*(4*e*p.m*p.x + p.m - 4*p.v)/(4*p.m),
    -e*p.v + 1⟩
def y10 (e : ℝ) : Rate :=
  ⟨(-e*p.m + 4*e*p.v + 4*e + 4*p.m + 4)/(4*p.m),
    (e - 4)/4,
    (4*e^2*p.m*p.x - 3*e*p.m - 4*e*p.v - 4*e - 4*p.m - 4)/(4*p.m),
    -e*p.v - e + 1⟩
def s10 (e : ℝ) : Rate :=
  ⟨1,
    1,
    16*p.m/e,
    1⟩

def x11 (e : ℝ) : Rate :=
  ⟨(4*e^3*p.x + 4*e^2*p.m*p.x - e^2*p.m + 4*e^2*p.v + 4*e^2*p.x + e*p.m - 4*e*p.v - 4*e - 4*p.m - 4)/(4*(e*p.m + e + 1)),
    -(4*e^2*p.m*p.x - e^2*p.m - e^2 + e*p.m - 4*e*p.v - e - 4*p.m)/(4*(e*p.m + e + 1)),
    -(4*e^2*p.m*p.x - 3*e*p.m - 4*e*p.v - 4*e - 4*p.m - 4)/(4*(e*p.m + e + 1)),
    -(4*e^3*p.m*p.x + 4*e^2*p.m*p.v + e^2*p.m - 8*e*p.m + 4*e*p.v - 4*e - 4)/(4*(e*p.m + e + 1))⟩
def y11 (e : ℝ) : Rate :=
  ⟨e*(4*e^2*p.x + 4*e*p.m*p.x - e*p.m + 4*e*p.v + 4*e*p.x + p.m - 4*p.v)/(4*(e*p.m + e + 1)),
    -e*(4*e*p.m*p.x - e*p.m - e + p.m - 4*p.v - 1)/(4*(e*p.m + e + 1)),
    -e*(4*e*p.m*p.x + p.m - 4*p.v)/(4*(e*p.m + e + 1)),
    -(4*e^3*p.m*p.x + 4*e^2*p.m*p.v + e^2*p.m - 4*e*p.m + 4*e*p.v - 4*e - 4)/(4*(e*p.m + e + 1))⟩
def s11 (e : ℝ) : Rate :=
  ⟨1,
    -p.m + 8/e,
    p.m + 1,
    e^2⟩

def x20 (e : ℝ) : Rate :=
  ⟨-e*(4*e*p.x - p.m + 4*p.v)/(4*p.m),
    -e*p.x/p.m,
    e*(e*p.x + p.v)/p.m,
    -e^2*p.x - e*p.v + 1⟩
def y20 (e : ℝ) : Rate :=
  ⟨-e*(-4*p.a*e*p.m^2 + 64*e*p.l*p.m*p.x - 4*e*p.l*p.m + 4*e*p.l*p.x - 16*p.l*p.m^2 + 64*p.l*p.m*p.v - p.l*p.m + 4*p.l*p.v)/(4*p.l*p.m*(16*p.m + 1)),
    -e*(-p.b*e*p.m + 16*p.l*p.m*p.x - p.l*p.m + p.l*p.x)/(p.l*p.m*(16*p.m + 1)),
    e*(16*e*p.l*p.m*p.x - e*p.l*p.m + e*p.l*p.x - e*p.m^2 + 16*p.l*p.m*p.v + p.l*p.v)/(p.l*p.m*(16*p.m + 1)),
    -(16*e^2*p.l*p.m*p.x - e^2*p.l*p.m + e^2*p.l*p.x - e^2*p.m*p.d + 16*e*p.l*p.m*p.v + e*p.l*p.v - 16*p.l*p.m - p.l)/(p.l*(16*p.m + 1))⟩
def s20 (e : ℝ) : Rate :=
  ⟨16*p.m/e,
    1 + 16*p.m/e,
    1,
    1⟩

def x21 (e : ℝ) : Rate :=
  ⟨e*(64*p.a*e*p.l*p.m*p.x + 4*p.a*e*p.l*p.x - 4*p.a*e*p.m^2 + 64*p.a*p.l*p.m*p.v + 4*p.a*p.l*p.v - 4*e*p.l*p.m + 16*p.l^2*p.m + p.l^2)/(4*p.l^2*(16*p.m + 1)),
    (16*p.b*e^2*p.l*p.m*p.x + p.b*e^2*p.l*p.x - p.b*e^2*p.m^2 + 16*p.b*e*p.l*p.m*p.v + p.b*e*p.l*p.v - e*p.l*p.m^2 + 16*p.l^2*p.m*p.v + p.l^2*p.v)/(p.l^2*p.m*(16*p.m + 1)),
    -e*(16*e*p.l*p.m*p.x - e*p.l*p.m + e*p.l*p.x - e*p.m^2 + 16*p.l*p.m*p.v + p.l*p.v)/(p.l^2*(16*p.m + 1)),
    (-e^2*p.l*p.m^2 + 16*e^2*p.l*p.m*p.d*p.x + e^2*p.l*p.d*p.x - e^2*p.m^2*p.d + 16*e*p.l*p.m*p.d*p.v + e*p.l*p.d*p.v + 16*p.l^2*p.m + p.l^2)/(p.l^2*(16*p.m + 1))⟩
def y21 (e : ℝ) : Rate :=
  ⟨e*(4*p.a*e*p.x + 4*p.a*p.v + p.l)/(4*p.l),
    (p.b*e^2*p.x + p.b*e*p.v + p.l*p.v)/(p.l*p.m),
    -e*(e*p.x + p.v)/p.l,
    (e^2*p.d*p.x + e*p.d*p.v + p.l)/p.l⟩
def s21 (_p : Params) (_e : ℝ) : Rate :=
  ⟨1,
    1,
    1,
    1⟩

end
end HexMesh.Cone.Sweep.Params
