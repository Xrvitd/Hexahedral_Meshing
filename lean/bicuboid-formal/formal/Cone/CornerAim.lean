import Cone.CornerLight
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


def CanAim (p : Positions) := Flat p 1 ∨ ¬Flat p 0

lemma aim (a : Vista p o Ω) (h : CanAim p) :
    ∃ x, Admissible p x ∧ outside p x = outside p o ∧ OpenRay p x := by
  by_cases v : Flat p 1
  · exact ⟨o,a.pic.good,rfl,flat_ray a v⟩
  let b := hom (p 10) + hom (p 2)
  let w := -hom (p 6)
  let X (t : ℝ) := b + t • w
  choose f k using a.pic.support
  have all : ∀ᶠ e in tiny, ∀ i, 0 < f i (X e) := by
    apply eventually_all.mpr
    intro i
    simp only [X,map_add,map_smul,smul_eq_mul]
    exact small_linear (sum_light a (h.resolve_left v) v i (k i)) _
  have ok : ∀ᶠ e in tiny, 0 < X e 3 :=
    small_linear (show 0 < b 3 from add_pos zero_lt_one zero_lt_one) (w 3)
  obtain ⟨t,pt,px,q⟩ := (small_pos.and (ok.and all)).exists
  have r : Rep (X t) (dropH (X t)) := ⟨px,rfl⟩
  obtain ⟨l,u⟩ := same_origin a.pic fun i => ⟨_,k i,r.from_pos (q i)⟩
  have g : Clear (hom (p 6)) (hom (p 5)) (hom (p 2)) (hom (p 10)) (X t) := by
    refine ⟨t,0,1,1,pt,le_rfl,zero_lt_one,zero_le_one,?_⟩
    simp only [X,b,w,zero_smul,neg_smul,one_smul,smul_neg]
    abel
  exact ⟨_,l,u,g.reframe (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _) r
    (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _)⟩

lemma swap_turn (p : Positions) (h : ¬ CanAim p) :
    CanAim (quarter (swapEnds p)) := by
  have s : Flat p 0 := by by_contra g;exact h (.inr g)
  exact .inl ((flat_swap p 0).mpr s)
end
end HexMesh.Cone.Collar.Window
