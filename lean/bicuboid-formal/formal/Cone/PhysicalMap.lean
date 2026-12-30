import Cone.ParamCube
import Cone.ScaledBound

/-! A conforming cell is parameterized exactly once by the reference
cube, by its trilinear interpolant, with a continuous inverse. -/
namespace HexMesh.Cone.Trilinear
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

open Set
variable {v : Corner → Space} {f : Walls}

def element (v : Corner → Space) : cube → body v :=
  fun p => ⟨point v p.val.1 p.val.2.1 p.val.2.2,pt_mem p.prop.1 p.prop.2.1 p.prop.2.2⟩

theorem bijective (h : Frame f v) : Function.Bijective (element v) := by
  constructor
  · rintro ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩⟩ ⟨⟨X,Y,Z⟩,⟨hX,hY,hZ⟩⟩ e
    have eq : point v x y z = point v X Y Z := congrArg Subtype.val e
    obtain ⟨a,b,c⟩ := univalent h hx hy hz hX hY hZ eq
    exact Subtype.ext (Prod.ext a (Prod.ext b c))
  rintro ⟨P,hP⟩
  obtain ⟨x,hx,y,hy,z,hz,e⟩ := onto h hP
  exact ⟨⟨(x,y,z),hx,hy,hz⟩,Subtype.ext e⟩

def HomeomorphicQ1 (v : Corner → Space) : Prop :=
  ∃ g : cube ≃ₜ body v, ∀ t : cube, g t = element v t

theorem physical (h : Frame f v) : HomeomorphicQ1 v := by
  haveI : CompactSpace cube := isCompact_iff_compactSpace.mp cube_compact
  let e := Equiv.ofBijective (element v) (bijective h)
  have hc : Continuous (e : cube → body v) :=
    ((continuous_point v).comp continuous_subtype_val).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2,fun _ => rfl⟩

end
end HexMesh.Cone.Trilinear

#print axioms HexMesh.Cone.Trilinear.physical
