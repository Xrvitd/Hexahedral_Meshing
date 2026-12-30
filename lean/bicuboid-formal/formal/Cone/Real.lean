import Cone.Orientation
import Solid
import Polytopes

namespace HexMesh.Cone
noncomputable section

namespace Args
variable (u : Args)
def point (p : R) : Space :=
  ![u.eval p.x / u.eval p.w, u.eval p.y / u.eval p.w, u.eval p.z / u.eval p.w]
def form (p : R) : Form := ⟨u.eval p.x,u.eval p.y,u.eval p.z,u.eval p.w⟩

lemma atPoint (p v : R) (hw : 0 < u.eval v.w) :
    val (u.form p) (u.point v) = u.eval (dot p v) / u.eval v.w := by
  simp [val, form, point, dot]
  have nz := hw.ne'
  field_simp
  ring
@[simp] lemma det_eval (a b c : R) :
    det3 (u.form a) (u.form b) (u.form c) = u.eval (minor a b c) := by
  simp [det3,form,minor]
@[simp] lemma eval_opp (p : R) : u.form (opposite p) = negRow (u.form p) := by
  simp [opposite,form,negRow]
end Args

lemma neg_neg (p : Form) : negRow (negRow p) = p := by simp [negRow]

namespace Table
variable (d : Table) (u : Args)
abbrev Id := Fin d.n
abbrev Rim := Fin d.b
def pt (a : ℕ) := u.point (d.pts a)
def ptsAt (i : d.Id) (c : Corner) := d.pt u ((d.box i).atCorner c)
def formAt (i : d.Id) : Walls := fun a b => u.form (d.oriented i (a,b))
def region (i : d.Id) := body (d.ptsAt u i)
def tile (i : d.Id) (s : Side) := part (d.ptsAt u i) (fun c => OnSide c s)

lemma inward_eq (i : d.Id) (s : Side) :
    inward (d.formAt u i) s = u.form (d.w i s) := by
  rcases s with ⟨a, _|_⟩ <;> simp [inward,formAt,oriented,neg_neg]

variable {d}
lemma supports (h : d.Valid) (i : d.Id) : Supports (d.formAt u i) (d.ptsAt u i) := by
    intro c s
    rw [inward_eq]
    change if OnSide c s then val _ (u.point (d.v i c)) = 0 else 0 < val _ (u.point (d.v i c))
    have hv := u.positive ((h.1 i).1 c).1
    rw [u.atPoint _ _ hv]
    have hc := ((h.1 i).1 c).2.2 s
    split at hc <;> rename_i e
    · rw [if_pos e, u.vanish hc, zero_div]
    · rw [if_neg e]
      exact div_pos (u.positive hc) hv

lemma oriented_sign (h : d.Valid) (i : d.Id) : ∀ c, 0 < jac (d.formAt u i) c := by
    intro c
    unfold jac formAt
    rw [Args.det_eval]
    apply u.sign
    · intro a
      rw [← Args.det_eval]
      exact (supports a h i).jac_ne c
    · rw [← Args.det_eval]
      have hz := ((h.1 i).1 c).2.1
      simp only [Args.form,Args.eval_unit,det3]
      simp only [integer,det3] at hz
      exact_mod_cast hz

lemma frame (h : d.Valid) (i : d.Id) : Frame (d.formAt u i) (d.ptsAt u i) :=
  ⟨⟨1,by simpa using oriented_sign u h i⟩, supports u h i⟩

lemma tile_eq (i : d.Id) (s : Side) : d.tile u i s = convexHull ℝ (d.pt u '' d.face i s) := by
  unfold tile part face
  rw [Set.image_image]
  rfl

lemma tile_in {i j : d.Id} {s t : Side} (h : d.faceIn i s j t) :
    d.tile u i s ⊆ d.tile u j t := by
  rw [tile_eq,tile_eq]
  apply convexHull_mono
  apply Set.image_mono
  rintro l ⟨c,hc,rfl⟩
  obtain ⟨a,ha,e⟩ := h c hc
  exact ⟨a,ha,e.symm⟩

def neighbor (i : d.Id) (s : Side) : Option (d.Id × Side) :=
  if hi : (d.p i s).other < d.n then some (⟨(d.p i s).other,hi⟩,(d.p i s).side) else none

lemma paired (h : d.Valid) {i j : d.Id} {s t : Side} (e : d.neighbor i s = some (j,t)) :
    i ≠ j ∧ d.neighbor j t = some (i,s) ∧ d.tile u i s = d.tile u j t ∧
    inward (d.formAt u j) t = negRow (inward (d.formAt u i) s) := by
  have h0 := (h.1 i).2 s
  unfold seam at h0
  unfold neighbor at e
  split at e
  case isFalse => contradiction
  case isTrue hi =>
    dsimp only at h0
    rw [if_pos hi] at h0
    simp only [Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    let j0 : d.Id := ⟨(d.p i s).other,hi⟩
    let t0 := (d.p i s).side
    obtain ⟨ne,back,port,number,rev,inc⟩ := h0
    have hj : (d.p j0 t0).other < d.n := by rw [show (d.p j0 t0).other = i.val from back]; exact i.isLt
    have h1 := (h.1 j0).2 t0
    unfold seam at h1
    dsimp only at h1
    rw [if_pos hj] at h1
    refine ⟨fun e => ne (congrArg Fin.val e),?_,Set.Subset.antisymm (tile_in u inc) ?_,?_⟩
    · unfold neighbor
      rw [dif_pos hj]
      exact congrArg some (Prod.ext (Fin.ext back) port)
    · have hj0 := h1.2.2.2.2.2
      rw [show (d.p j0 t0).other = i.val from back,show (d.p j0 t0).side = s from port] at hj0
      exact tile_in u hj0
    · rw [inward_eq,inward_eq]
      unfold w
      dsimp only
      rw [number,rev]
      cases (d.p i s).rev <;> simp [neg_neg]

end Table
end
end HexMesh.Cone
