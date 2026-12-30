import Cone.AllJoin
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


def Bars (p : Positions) : Prop := ∃ V, ∀ i, Strut (p (ai i)) (p (wi i)) V
def LowBars (p : Positions) : Prop := ∃ V, ∀ i, Strut (p (ui i)) (p (wi i)) V

lemma bars_iff (p : Positions) : Bars (swapEnds p) ↔ LowBars p := by
  constructor
  · rintro ⟨V,k⟩
    refine ⟨V,fun i => ?_⟩
    fin_cases i
    · exact k 2
    · exact k 3
    · exact k 0
    · exact k 1
  · rintro ⟨V,k⟩
    refine ⟨V,fun i => ?_⟩
    fin_cases i
    · exact k 2
    · exact k 3
    · exact k 0
    · exact k 1

lemma Bars.turn (b : Bars p) : Bars (quarter p) := by
  obtain ⟨V,s⟩ := b
  refine ⟨V,fun i => ?_⟩
  fin_cases i
  · exact s 1
  · exact s 2
  · exact s 3
  · exact s 0

lemma LowBars.turn (b : LowBars p) : LowBars (quarter p) := by
  obtain ⟨V,s⟩ := b
  refine ⟨V,fun i => ?_⟩
  fin_cases i
  · exact s 1
  · exact s 2
  · exact s 3
  · exact s 0

lemma Bars.agree (b : Bars p) : Same p 2 3 := by
  obtain ⟨V,s⟩ := b
  obtain ⟨r,c,d,y,z,h,g⟩ := (s 3).rev.alike (s 2).rev (s 0).rev
  exact ⟨r,⟨c,d,h⟩,⟨y,z,g⟩⟩

lemma LowBars.agree (b : LowBars p) : Same p 8 9 := by
  obtain ⟨V,s⟩ := b
  obtain ⟨r,c,d,y,z,h,g⟩ := (s 0).alike (s 1) (s 3)
  exact ⟨r,⟨c,d,h⟩,⟨y,z,g⟩⟩

lemma bars_of {f : Roof} (q : Matches f (p 3) (p 2) (p 1) (p 0) (p 7) (p 6) (p 5) (p 4))
    (hz : f.k = 0) : Bars p := by
  have pq : f.Q = f.P := by rw [f.between,hz,zero_smul,add_zero]
  have str {X Y : H} {x y : Space} {v : ℝ} (a : Rep X x) (b : Rep Y y)
      (h : 0 < v) (e : v • X - Y = f.P) : Strut x y f.P := by
    refine ⟨v*X 3,Y 3,mul_pos h a.1,b.1,?_⟩
    rw [←smul_smul,←a.eq,←b.eq,e]
  refine ⟨f.P,fun i => ?_⟩
  fin_cases i
  · exact str q.a' q.x' f.ha rfl
  · exact str q.b' q.y' f.hb f.xy.symm
  · exact str q.c' q.z' f.hc pq
  · exact str q.d' q.w' f.hd (f.zw.symm.trans pq)

lemma bars (v : Vista p o Ω) (s : Same p 2 3) : Bars p := by
  obtain ⟨l,b,r⟩ := v.up
  obtain ⟨_,z,_⟩ := normalize v.pic.upper.toDeck _ b r (v.pic.good.2.1 0)
  exact bars_of z (top_zero z v.pic.good s)

lemma low_bars (v : Vista p o Ω) (s : Same p 8 9) : LowBars p := by
  obtain ⟨b⟩ := lowerPlan v.pic.lower v.down v.pic.good v.pic.points
  exact (bars_iff p).mp (bars_of b.matched (bottom_zero b.matched v.pic.good s))
end
end HexMesh.Cone.Collar.Window
