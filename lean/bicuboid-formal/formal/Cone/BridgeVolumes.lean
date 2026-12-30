import Cone.BridgeJoin
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

namespace Beam
variable (f : Beam)
def axes : Frame4 := ⟨f.X,f.W,f.S,f.T⟩
def aim (k : ℝ) := f.S + k • f.T
def step := -(f.X+f.W)
def point (k e : ℝ) := f.aim k + e • f.step
def det := vol f.X f.W f.S f.T

private def xR : Rate := ⟨1,0,0,0⟩
private lemma xL : f.axes.mix (xR) = f.X := by
  funext i
  simp [Frame4.mix,axes,xR]

private def wR : Rate := ⟨0,1,0,0⟩
private lemma wL : f.axes.mix (wR) = f.W := by
  funext i
  simp [Frame4.mix,axes,wR]

private def leftR : Rate := ⟨1,0,1,0⟩
private lemma leftL : f.axes.mix (leftR) = f.A := by
  funext i
  simp [Frame4.mix,axes,leftR,A]

private def rightR : Rate := ⟨0,1,1,0⟩
private lemma rightL : f.axes.mix (rightR) = f.D := by
  funext i
  simp [Frame4.mix,axes,rightR,D]

private def downR : Rate := ⟨1,0,0,1⟩
private lemma downL : f.axes.mix (downR) = f.I := by
  funext i
  simp [Frame4.mix,axes,downR,I]

private def backR (f : Beam) : Rate := ⟨0,f.g.m,0,1⟩
private lemma backL : f.axes.mix (backR f) = f.R := by
  funext i
  simp [Frame4.mix,axes,backR,R]

private def peakR (f : Beam) : Rate := ⟨f.g.p+f.g.q-1,0,f.g.p,f.g.q⟩
private lemma peakL : f.axes.mix (peakR f) = f.U := by
  funext i
  simp [Frame4.mix,axes,peakR,U,A,I]
  ring

private def lookR (k : ℝ) : Rate := ⟨0,0,1,k⟩
private lemma lookL (k : ℝ) : f.axes.mix (lookR k) = f.aim k := by
  funext i
  simp [Frame4.mix,axes,lookR,aim]

private def acrossR (k e : ℝ) : Rate := ⟨-e,-e,1,k⟩
private lemma acrossL (k e : ℝ) : f.axes.mix (acrossR k e) = f.point k e := by
  funext i
  simp [Frame4.mix,axes,acrossR,point,aim,step]
  ring

lemma crease_det :
    vol f.A f.D f.X f.U =
      -f.g.q*f.det := by
  have t := f.axes.coord_volume (leftR) (rightR) (xR) (peakR f)
  rw [leftL,rightL,xL,peakL] at t
  rw [t,show f.axes.det=f.det from rfl]
  norm_num [vol,four,asRow,det3,leftR,rightR,xR,peakR]


lemma west_det (k e : ℝ) :
    vol f.W f.D f.R (f.point k e) =
      e*f.det := by
  have t := f.axes.coord_volume (wR) (rightR) (backR f) (acrossR k e)
  rw [wL,rightL,backL,acrossL] at t
  rw [t,show f.axes.det=f.det from rfl]
  norm_num [vol,four,asRow,det3,wR,rightR,backR,acrossR]


lemma east_det (k e : ℝ) :
    vol f.I f.X f.U (f.point k e) =
      (-e*f.g.p)*f.det := by
  have t := f.axes.coord_volume (downR) (xR) (peakR f) (acrossR k e)
  rw [downL,xL,peakL,acrossL] at t
  rw [t,show f.axes.det=f.det from rfl]
  norm_num [vol,four,asRow,det3,downR,xR,peakR,acrossR]
  left
  ring

lemma upper_det (k : ℝ) :
    vol f.A f.U f.D (f.aim k) =
      (f.g.q+k*(f.g.q-1))*f.det := by
  have t := f.axes.coord_volume (leftR) (peakR f) (rightR) (lookR k)
  rw [leftL,peakL,rightL,lookL] at t
  rw [t,show f.axes.det=f.det from rfl]
  norm_num [vol,four,asRow,det3,leftR,peakR,rightR,lookR]
  left
  ring

lemma lower_det (k : ℝ) :
    vol f.I f.U f.R (f.aim k) =
      (-(f.g.m*(f.g.p+k*f.g.p-1)))*f.det := by
  have t := f.axes.coord_volume (downR) (peakR f) (backR f) (lookR k)
  rw [downL,peakL,backL,lookL] at t
  rw [t,show f.axes.det=f.det from rfl]
  norm_num [vol,four,asRow,det3,downR,peakR,backR,lookR]
  ring
end Beam

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.Beam.lower_det
