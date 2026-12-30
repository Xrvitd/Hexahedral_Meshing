import Cone.Bricks
import Cone.Core.Ports
import Cone.Wing.Ports
import Cone.Belt.Ports
import Cone.Core.Checked
import Cone.Wing.Checked
import Cone.Belt.Checked

namespace HexMesh.Cone
noncomputable section
open Pattern
set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

namespace Core
lemma inside : ∀ i : table.Id, ∀ c : Corner, Table.standard (table.v i c) := by decide +kernel
theorem fill (p : Axes) (u : Args) (hp : p.Solid) :
    Realizes 109 (fun e => p.turn * (p.coreCover u e - (p.front u).rim u e)) := by
  apply (Realizes.of_table valid (Table.safe_standard u valid inside hp) scanned).pointwise
  intro e
  rw [Axes.spin]
  congr 1
  simp only [core,Pattern.split,singleton,read_tri,read_disk,Pattern.mul,Pattern.add,
    k,m,z,Args.one_code,Args.factor_2,Args.factor_11,Args.factor_17,E,F,P0,Pattern.atA,
    Pattern.atB,Pattern.atC,Pattern.atD,Pattern.atO,Axes.apply_chart,Axes.pointA,Axes.pointB,
    Axes.pointC,Axes.pointD,Axes.pointO,Axes.coreCover,Axes.rim,Axes.frontC]
  simp only [Axes.front,Axes.pole]; ring
end Core

namespace Wing
lemma inside : ∀ i : table.Id, ∀ c : Corner, Table.standard (table.v i c) := by decide +kernel

lemma edge_size (p : Axes) (u : Args) (v : H) :
    (24:ℝ) • (u.depth • v) + ((p.d - p.offset u) + u.depth • p.total) =
      u.depth • ((24:ℝ) • v + (p.total + p.chi u)) := by
  unfold Axes.chi
  rw [smul_add,smul_add,smul_inv_smul₀ u.depth_pos.ne',smul_comm (24:ℝ) u.depth]
  abel

theorem fill (p : Axes) (u : Args) (hp : p.Solid) :
    Realizes 26 (fun e => p.turn * (p.rim u e - p.middle u e - p.chain u (p.chi u) e)) := by
  apply (Realizes.of_table valid (Table.safe_standard u valid inside hp) scanned).pointwise
  intro e
  rw [Axes.spin]
  congr 1
  let G := Axes.chart hp.nz
  have e0 : u.eval Pattern.dep = u.depth := by
    simp [Pattern.dep,y,n,j,t,Args.depth]
  have e1 : imageRow u G U = p.offset u := by
    simp [U,Pattern.add,Pattern.mul,n,j,y,t,Axes.offset,Args.foot,G,Axes.apply_chart]
  have e2 : imageRow u G T0 = p.total := by
    simp [T0,Pattern.add,Axes.total,G,Axes.apply_chart]
  have e3 : imageRow u G rootD = p.pivot u := by
    rw [rootD,Pattern.add,Pattern.mul,e0,e1,e2]; rfl
  have e4 : imageRow u G Pattern.L = (p.d-p.offset u) + u.depth • p.total := by
    rw [Pattern.L,Pattern.add,Pattern.diff,Pattern.mul,e0,e1,e2,Pattern.atD]
    simp [G,Axes.apply_chart]
  simp only [G] at e1 e2 e3 e4
  simp only [wing,Pattern.split,read_disk,read_strips,edge,mid,Pattern.add,Pattern.diff,
    Pattern.mul,e0,e2,e3,e4,Pattern.atA,Pattern.atB,Pattern.atC,Pattern.atD,Pattern.atO,
    Axes.apply_chart,Axes.pointA,Axes.pointB,Axes.pointC,Axes.pointD,Axes.pointO,Args.evalK,
    Axes.rim,Axes.middle,Axes.chain]
  norm_num only [Int.cast_ofNat]
  rw [edge_size,edge_size,edge_size,Test.strips_scale _ _ _ _ _ _ _ _ u.depth_pos]
  ring
end Wing

namespace Belt
lemma inside : ∀ i : table.Id, ∀ c : Corner, Table.banded (table.v i c) := by decide +kernel

theorem fill (p : Axes) (N : H) (u : Args)
    (nz : (Axes.mk p.a p.b (p.a+N) p.o).det ≠ 0)
    (ha : 0 < p.a 3) (hb : 0 < p.b 3) (ho : 0 < p.o 3)
    (hl : 0 < p.a 3+p.b 3+p.o 3+N 3) (hr : 0 < p.a 3+p.b 3+p.o 3-u.m.val*N 3) :
    Realizes 6 (fun e => (Axes.mk p.a p.b (p.a+N) p.o).turn *
      (p.chain u N e - p.chain u (-(u.m.val • N)) e)) := by
  apply (Realizes.of_table valid (Table.safe_band u valid inside nz ha hb ho hl hr) scanned).pointwise
  intro e
  rw [Axes.spin]
  congr 1
  simp only [belt,Pattern.split,read_strips,near,far,T0,Pattern.add,Pattern.diff,Pattern.mul,m,
    Args.one_code,Args.factor_11,Pattern.atA,Pattern.atB,Pattern.atO,Pattern.atD,
    Axes.apply_chart,Axes.pointA,Axes.pointB,Axes.pointD,Axes.pointO,
    Args.evalK,Axes.chain,Axes.total,sub_eq_add_neg]
  norm_num
end Belt
end
end HexMesh.Cone
