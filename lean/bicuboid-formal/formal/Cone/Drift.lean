import Cone.Sight
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800
variable {p : Positions} {o : Space} {Ω : Set Space}
namespace Chart
variable (f : Chart p o)

lemma speeds : ∃ t : Index → ℝ, (∀ i, 0 < t i) ∧ Coherent f.w f.a t := by
  choose t pt h using fun i => scale_pos (f.top i).flip.rot (f.lw i) (f.lw (i+1))
    (f.la i) (f.la _) (f.mw _) (f.mw _) (f.ma _) (f.ma _)
  exact ⟨t,pt,h⟩

def Works : Prop := ∃ r t, Coeff f.w f.u r ∧ (∀ i, 0 < t i) ∧ Coherent f.w f.a t ∧ Solvable r t
structure Motion where
  t : Index → ℝ
  z : Index → ℝ
  y : Index → ℝ
  pos : ∀ i, 0 < t i
  speed : Coherent f.w f.a t
  echo : Coherent f.u (adjusted f.a f.w f.u z) y

lemma Works.motion (h : f.Works) : Nonempty f.Motion := by
  obtain ⟨r,t,q,s,c,d⟩ := h
  obtain ⟨z,y,v⟩ := corrected f.lw f.lu q c d
  exact ⟨⟨t,z,y,s,c,v⟩⟩

lemma not_working (h : ¬f.Works) :
    ∃ r t, Coeff f.w f.u r ∧ Coherent f.w f.a t ∧ factor r = 1 ∧ circuit r t 0 ≠ 0 := by
  obtain ⟨r,_,q⟩ := coeffs f.base
  obtain ⟨t,s,c⟩ := f.speeds
  refine ⟨r,t,q,c,?_,?_⟩
  · by_contra n
    exact h ⟨r,t,q,s,c,.inl n⟩
  · exact fun v => h ⟨r,t,q,s,c,.inr v⟩

def cap (e : ℝ) := draft f.w f.a ((2:ℝ) • hom o) e
def rim (e : ℝ) := draft f.w f.a (hom o) e
def panel (z : Index → ℝ) (e : ℝ) := draft f.u (adjusted f.a f.w f.u z) (hom o) e
def apex (e : ℝ) := f.rim e 0 + f.rim e 2 + hom o

def high (e : ℝ) : FormH := (2*f.m (hom o)-e) • f.l - (1+2*f.l (hom o)) • f.m
def low (e : ℝ) : FormH := (1+f.l (hom o)) • f.m - (f.m (hom o)-e) • f.l
def edge (e : ℝ) (i : Index) : FormH :=
  (f.m (hom o)+e*f.l (hom o)) • f.n i - (f.n i (hom o)) • (f.m + e • f.l)

def represent (z : Index → ℝ) (e : ℝ) : Positions :=
  ![dropH (f.cap e 3), dropH (f.cap e 2), dropH (f.cap e 1), dropH (f.cap e 0),
    dropH (f.rim e 3), dropH (f.rim e 2), dropH (f.rim e 1), dropH (f.rim e 0),
    dropH (f.panel z e 3), dropH (f.panel z e 2), dropH (f.panel z e 1), dropH (f.panel z e 0)]

lemma cap_eq (e : ℝ) (i : Index) : f.cap e i = f.rim e i + hom o := by
  simp only [cap,rim,draft,two_smul,add_assoc]

lemma lcap (e : ℝ) (i : Index) : f.l (f.cap e i) = 1+2*f.l (hom o) := by
  simp [cap,draft,f.lw,f.la]
lemma mcap (e : ℝ) (i : Index) : f.m (f.cap e i) = 2*f.m (hom o)-e := by
  simp [cap,draft,f.mw,f.ma];ring
lemma lrim (e : ℝ) (i : Index) : f.l (f.rim e i) = 1+f.l (hom o) := by
  simp [rim,draft,f.lw,f.la]
lemma mrim (e : ℝ) (i : Index) : f.m (f.rim e i) = f.m (hom o)-e := by
  simp [rim,draft,f.mw,f.ma];ring
lemma lpan (z : Index → ℝ) (e : ℝ) (i : Index) : f.l (f.panel z e i) = 1+f.l (hom o) := by
  simp [panel,draft,adjusted,f.lu,f.lw,f.la]
lemma mpan (z : Index → ℝ) (e : ℝ) (i : Index) : f.m (f.panel z e i) = f.m (hom o)-e := by
  simp [panel,draft,adjusted,f.mu,f.mw,f.ma];ring

lemma center_pos {e : ℝ} (x : 0 < e) (v : e < f.m (hom o)) :
    0 < f.l (f.apex e) ∧ 0 < f.m (f.apex e) := by
  simp only [apex,map_add,f.lrim,f.mrim]
  constructor <;> linarith [f.pl,f.pm]

lemma apices (fr : Picture p o Ω) :
    ∀ᶠ e in tiny, Admissible p (dropH (f.apex e)) ∧ outside p (dropH (f.apex e)) = outside p o := by
  have v (n : FormH) (t : 0 < n (hom o)) (h : ∀ j, 0 ≤ n (hom (p j))) :
      ∀ᶠ e in tiny, 0 < n (f.apex e) := by
    simp only [apex,rim,draft,map_add,map_sub,map_smul,smul_eq_mul]
    apply near
    · fun_prop
    · simp only [zero_mul,sub_zero]
      linarith [(f.rw' 0).nn (h _),(f.rw' 2).nn (h _)]
  have q : ∀ᶠ e in tiny, ∀ i : Face, ∃ n, Support Ω o (p (face i).a) (p (face i).b)
      (p (face i).c) (p (face i).d) n ∧ 0 < n (hom (dropH (f.apex e))) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨n,s⟩ := fr.support i
    filter_upwards [v n s.pos (fun j => s.nonneg _ (fr.points j)),
      near_hom f.a (hom o) (fun i => (f.rw' i).1) zero_lt_one] with e he k
    have r : Rep (f.apex e) (dropH (f.apex e)) :=
      ⟨add_pos (add_pos (k 0) (k 2)) zero_lt_one,rfl⟩
    exact ⟨n,s,r.from_pos he⟩
  exact q.mono fun _ h => same_origin fr h
end Chart
end
end HexMesh.Cone.Collar.Redraw
