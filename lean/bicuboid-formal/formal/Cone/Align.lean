import Cone.Slopes
namespace HexMesh.Cone.Collar
open Set Shell Shell.Adaptive
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 3600
variable {p : Positions} {o : Space} {Ω : Set Space}

lemma Heading.finishSpoke (d : Heading p o Ω) (bot : BottomOpen p o Ω)
    (same : Same p 8 9) :
    ∃ n ≤ 411, Realizes n (outside p o) := by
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

  have fz : u.f.k = 0 := by rw [eq];change b.f.k = 0;exact bottom_zero b.matched ad same
  have last := lower_axis u r fz
  have inner := layer₂.inside inn
  rcases d.sign.lt_or_eq with lt|eq
  case inr =>
    have axis := h.longitudinal z eq
    have sec := axis.map (push u.n K) (pushed r.orig.1 u.ny) (pushed r.orig.1 u.light.nj)
      (pushed r.orig.1 u.light.ni) (pushed r.orig.1 u.nx)
      (pushed r.orig.1 u.light.nk) (pushed r.orig.1 u.nz)
    exact ⟨310,by decide,layer.combine ad (layer₂.combine inn
      (project inner ⟨true,true,true,true,true⟩
        ⟨fun _ => top,fun _ => (long₁ _).mpr sec,fun _ => mid,fun _ => lower,fun _ => last⟩))⟩
  have axis := h.ahead z lt
  have sec := axis.map (push u.n K) (pushed r.orig.1 u.ny) (pushed r.orig.1 u.light.nj)
    (pushed r.orig.1 u.light.ni) (pushed r.orig.1 u.nx)
    (pushed r.orig.1 u.light.nk) (pushed r.orig.1 u.nz)

  obtain ⟨q,m⟩ := inner.order
  exact ⟨411,le_rfl,layer.combine ad (layer₂.combine inn
    (dispatch inner m ⟨true,false,true,true,true⟩
      ⟨fun _ => top,by simp,fun _ => mid,fun _ => lower,fun _ => last⟩
      ⟨false,true,false,false,false⟩
      ⟨(by intro u; cases u),fun _ => advance_lt (p:=turnBottom u K) sec m,(by intro u; cases u),
       (by intro u; cases u),(by intro u; cases u)⟩))⟩

lemma Heading.finishFirst (d : Heading p o Ω) (hz : d.f.k = 0) (bot : BottomOpen p o Ω) :
    ∃ n ≤ 411, Realizes n (outside p o) := by
  have q := d.matchP
  have pq : d.f.Q = d.f.P := by rw [d.f.between,hz,zero_smul,add_zero]
  have str {X Y : H} {x y : Space} {v : ℝ} (a : Rep X x) (b : Rep Y y)
      (h : 0 < v) (e : v • X - Y = d.f.P) : Strut x y d.f.P := by
    refine ⟨v*X 3,Y 3,mul_pos h a.1,b.1,?_⟩
    rw [← smul_smul,←a.eq,←b.eq,e]
  have a := str q.a' q.x' d.f.ha rfl
  have b := str q.b' q.y' d.f.hb d.f.xy.symm
  have c := str q.c' q.z' d.f.hc pq
  have k := str q.d' q.w' d.f.hd (d.f.zw.symm.trans pq)
  obtain ⟨f,re⟩ := d.frame.swapEnds_eq
  have top : TopOpen (swapEnds p) o Ω := bot
  obtain ⟨l,s⟩ := d.frame.upper.cap
  have z0 : orient (p 3) (p 2) (p 0) (p 7) ≠ 0 := by
    intro z
    apply d.f.nz
    rw [q.a'.eq,q.b'.eq,q.d'.eq,q.x'.eq,vol_scale]
    unfold orient at z
    rw [z,mul_zero]
  have x := open_of_volume (d.frame.good.2.1 0) s (d.frame.points 7) z0
  have op : BottomOpen (swapEnds p) o Ω := ⟨l,s,x⟩
  rw [←re]
  rcases orient_top f top with ⟨⟨t⟩⟩|⟨⟨t⟩⟩
  · obtain ⟨r,v,w,i,j,e,g⟩ := c.alike k b
    exact t.finishSpoke op ⟨r,⟨v,w,e⟩,⟨i,j,g⟩⟩
  · obtain ⟨r,v,w,i,j,e,g⟩ := k.alike a c
    have y := Diag.pos d.frame.upper.xy l s.a0 s.b0 x
    rw [←f.quarter_eq.2]
    exact t.finishSpoke ⟨l,⟨s.pos,s.b0,s.c0,s.d0,s.a0,s.nonneg⟩,y⟩
      ⟨r,⟨v,w,e⟩,⟨i,j,g⟩⟩

end
end HexMesh.Cone.Collar

namespace HexMesh.Cone.Shell.Original
open Set Collar Adaptive
noncomputable section
variable {p : Positions} {o : Space} {Ω : Set Space}

theorem align_intact (e : Embedded p Ω) (k : IsCompact Ω) (c : Convex ℝ Ω)
    (h : o ∈ interior Ω) (r : ∀ i, Regular p o i) (b : Both p) (u : Same p 2 3 ∨ Same p 8 9) :
    ∃ n ≤ 411, ∃ t : Fin n → Corner → Space, Mesh t Ω ∧
      (∀ i, ∃ j s, wallQuad (t j) s = surface p i) ∧
      (∀ i z, t i z ∈ frontier Ω → t i z ∈ range p) := by
  have w := picture (embedded e) k c h (original (embedded e) (View.of_convex k c h) (regular r))
  obtain ⟨t,eq,d,z,bot⟩ := w.axis (u.imp (fun w => ⟨b.1,w⟩) (fun w => ⟨b.2,w⟩))
  obtain ⟨n,hn,y⟩ := d.finishFirst z (bot b)
  rw [eq] at y
  exact ⟨n,hn,finish e k c h r y⟩
end
end HexMesh.Cone.Shell.Original
#print axioms HexMesh.Cone.Shell.Original.align_intact
