import Cone.Barrier
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell Shell.Adaptive
set_option maxHeartbeats 1950000
set_option maxRecDepth 3500
variable {p : Positions} {o : Space} {Ω : Set Space}

lemma Heading.spoke (d : Heading p o Ω) (z₀ : d.f.k = 0) : Realizes 518 (outside p o) := by
  have ad := d.frame.good
  have far : D (p 6) (p 5) (p 9) (p 10) := ad.1 5
  obtain ⟨α,β,γ,δ,ha,hb,_,_,eq⟩ := far
  obtain ⟨h,ok⟩ := d.setup (div_pos ha d.matchP.y'.1) (div_pos hb d.matchP.z'.1)
  obtain ⟨L,z⟩ := h.enough
  have top : Same (h.move L) 0 1 := topSame (h.tune z)
  have mid : Same (h.move L) 4 5 := by
    apply h.extra (γ:=γ) (δ:=δ) z (div_pos ha d.matchP.y'.1) ok
    have q {X : H} {x : Space} (p : Rep X x) (t : ℝ) :
        (t/X 3) • X = t • hom x := by
      calc
        _ = (t/X 3) • (X 3 • hom x) := congrArg (fun a => (t/X 3) • a) p.eq
        _ = _ := by rw [smul_smul,div_mul_cancel₀ _ p.1.ne']
    rw [q d.matchP.y',q d.matchP.z']
    exact eq
  have layer := h.layer z ad
  have axis := (long₁ _).mpr (h.longitudinal z z₀)
  exact layer.combine ad (project (layer.inside ad) ⟨true,true,true,false,false⟩
    ⟨fun _ => top,fun _ => axis,fun _ => mid,by simp,by simp⟩)

lemma Heading.oneAxis (d : Heading p o Ω) (bot : BottomOpen p o Ω)
    (z₀ : d.f.k = 0) :
    Realizes 419 (outside p o) := by
  have ad := d.frame.good
  obtain ⟨b⟩ := lowerPlan d.frame.lower bot ad d.frame.points
  obtain ⟨α,pa,a⟩ := b.matched.w'.compare d.matchP.y'
  obtain ⟨β,pb,c⟩ := b.matched.x'.compare d.matchP.z'
  have x : 0 < wtW b α := mul_pos (add_pos zero_lt_one (mul_pos b.f.ha b.s.hu)) pa
  have y : 0 < wtX b β := mul_pos (add_pos zero_lt_one (mul_pos b.f.hd b.s.hu)) pb
  obtain ⟨h,ok⟩ := d.setup x y
  obtain ⟨L,z⟩ := h.enough
  have layer := h.layer z ad
  have inn := layer.inside ad
  obtain ⟨u,eq,val⟩ := h.follow z b d.frame
  obtain ⟨K,r⟩ := u.enough
  have layer₂ := bottom_layer u r inn
  have top : Same (turnBottom u K) 0 1 := topSame (u.preserves r (h.tune z))
  have mid := h.sync z b u eq val r pa a c ok
  have lower : Same (turnBottom u K) 6 7 := bottomSame (u.tune r)
  have axis := h.longitudinal z z₀
  have sec := axis.map (push u.n K) (pushed r.orig.1 u.ny) (pushed r.orig.1 u.light.nj)
    (pushed r.orig.1 u.light.ni) (pushed r.orig.1 u.nx)
    (pushed r.orig.1 u.light.nk) (pushed r.orig.1 u.nz)
  have pair₁ : Same (turnBottom u K) 2 3 := by
    obtain ⟨w,s,t,i,j,q₁,q₂⟩ := sec
    exact ⟨w,⟨s,t,q₁⟩,⟨i,j,q₂⟩⟩
  exact layer.combine ad (layer₂.combine inn
    (project (layer₂.inside inn) ⟨true,true,true,true,false⟩
      ⟨fun _ => top,fun _ => pair₁,fun _ => mid,fun _ => lower,by simp⟩))

def UpAxis (p : Positions) := orient (p 3) (p 2) (p 0) (p 7) ≠ 0 ∧ Same p 2 3
def DownAxis (p : Positions) := orient (p 9) (p 8) (p 10) (p 5) ≠ 0 ∧ Same p 8 9

lemma Picture.axis (u : Picture p o Ω) (m : UpAxis p ∨ DownAxis p) :
    ∃ t, outside t o = outside p o ∧ ∃ d : Heading t o Ω,
      d.f.k = 0 ∧ (Both p → BottomOpen t o Ω) := by
  obtain ⟨l,s⟩ := u.upper.cap
  obtain ⟨n,v⟩ := u.lower.cap
  rcases m with top|bottom
  · have hx := open_of_volume (u.good.2.1 0) s (u.points 7) top.1
    obtain ⟨f,g,w⟩ := normalize u.upper.toDeck _ s hx (u.good.2.1 0)
    have z := top_zero g u.good top.2
    exact ⟨p,rfl,⟨u,f,z.le,l,w,s.pos,g⟩,z,fun h =>
      ⟨n,v,open_of_volume (u.good.2.1 6) v (u.points 5) h.2⟩⟩
  · have hx := open_of_volume (u.good.2.1 6) v (u.points 5) bottom.1
    obtain ⟨f,g,w⟩ := normalize u.lower.toDeck _ v hx (u.good.2.1 6)
    have z := bottom_zero g u.good bottom.2
    obtain ⟨u',eq⟩ := u.swapEnds_eq
    exact ⟨_,eq,⟨u',f,z.le,n,w,v.pos,g⟩,z,fun h =>
      ⟨l,s,open_of_volume (u.good.2.1 0) s (u.points 7) h.1⟩⟩

end
end HexMesh.Cone.Collar
namespace HexMesh.Cone.Shell.Original
open Set Collar Adaptive
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem spoke_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (a : UpAxis p ∨ DownAxis p) :
    ∃ t : Fin 518 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  have w := picture (embedded e) k c h (original (embedded e) (View.of_convex k c h) (regular r))
  obtain ⟨t,eq,d,z,bot⟩ := w.axis a
  apply finish e k c h r
  rw [←eq]
  exact d.spoke z

theorem one_axis_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (b : Both p) (u : Same p 2 3 ∨ Same p 8 9) :
    ∃ t : Fin 419 → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  have w := picture (embedded e) k c h (original (embedded e) (View.of_convex k c h) (regular r))
  obtain ⟨t,eq,d,z,bot⟩ := w.axis (u.imp (fun w => ⟨b.1,w⟩) (fun w => ⟨b.2,w⟩))
  apply finish e k c h r
  rw [←eq]
  exact d.oneAxis (bot b) z
end
end HexMesh.Cone.Shell.Original
