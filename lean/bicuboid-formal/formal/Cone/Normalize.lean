import Cone.TwoEnds

/-! A common height-one lift of the four waist vertices. -/
namespace HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 1600000
open Shell Set
variable {A B C D' X Y Z W O : H}

lemma expand4 (nz : vol A B D' X ≠ 0) (y : H) :
    ∃ i j h k : ℝ, y = i • A + j • B + h • D' + k • X :=
  Axes.expand (p:=⟨A,B,D',X⟩) nz y

lemma independent4 (nz : vol A B D' X ≠ 0) (r s t w : ℝ)
    (eq : r • A + s • B + t • D' + w • X = 0) :
    r=0 ∧ s=0 ∧ t=0 ∧ w=0 := by
  let f : Axes := ⟨A,B,D',X⟩
  let T := Axes.chart (p:=f) nz
  let z : H := ![s,t,w,r+s+t+w]
  have h : T z = T 0 := by
    rw [map_zero]
    change (r+s+t+w-s-t-w) • A+s • B+t • D'+w • X = 0
    rwa [show r+s+t+w-s-t-w=r by ring]
  have e := T.injective h
  have a : s = 0 := congrFun e 0
  have b : t = 0 := congrFun e 1
  have c : w = 0 := congrFun e 2
  have d : r+s+t+w=0 := congrFun e 3
  exact ⟨by linarith,a,b,c⟩

lemma height (nz : vol A B D' O ≠ 0) (l : FormH)
    (ha : l A = 0) (hb : l B = 0) (hd : l D' = 0) (_ho : l O ≠ 0) (x : H) :
    l O * vol A B D' x = l x * vol A B D' O := by
  obtain ⟨i,j,h,k,e⟩ := expand4 nz x
  rw [e,vadd,vadd,vadd,vmul,vmul,vmul,vmul,on₁,on₂,on₃]
  simp only [map_add,map_smul,smul_eq_mul,ha,hb,hd]
  ring

lemma side_ratios (q : Diag A B Y X) (l : FormH)
    (ha : l A = 0) (hb : l B = 0) (hx : l X = 1) (hy : l Y = 1) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r • A - X = s • B - Y := by
  obtain ⟨a,b,c,d,pa,pb,pc,pd,eq⟩ := q
  have t := congrArg l eq
  simp only [map_add,map_smul,smul_eq_mul,ha,hb,hx,hy,mul_zero,mul_one,zero_add] at t
  subst d
  refine ⟨c⁻¹*a,c⁻¹*b,mul_pos (inv_pos.mpr pc) pa,mul_pos (inv_pos.mpr pc) pb,?_⟩
  apply sub_eq_sub_iff_add_eq_add.mpr
  have v := congrArg (fun w : H => c⁻¹ • w) eq
  simpa only [smul_add,smul_smul,inv_mul_cancel₀ pc.ne',one_smul] using v

lemma coefficients {a b c d r s t u : ℝ} (nz : vol A B D' X ≠ 0)
    (top : A+C=B+D') (xy : a • A-X=b • B-Y) (yz : r • B-Y=s • C-Z)
    (zw : c • C-Z=d • D'-W) (wx : t • D'-W=u • A-X) :
    ∃ k : ℝ, a-k=u ∧ b-k=r ∧ c-k=s ∧ d-k=t := by
  have eq : ((a-u)-(c-s)) • A + ((r-b)+(c-s)) • B + ((t-d)+(c-s)) • D' +
      (0:ℝ) • X = 0 := by
    funext i
    have z1 := congrFun xy i; have z2 := congrFun yz i; have z3 := congrFun zw i
    have z4 := congrFun wx i; have z5 := congrFun top i
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.zero_apply,smul_eq_mul] at *
    linear_combination z1 + z2 + z3 + z4 - (c-s)*z5
  obtain ⟨h1,h2,h3,_⟩ := independent4 nz _ _ _ _ eq
  exact ⟨c-s,by linarith,by linarith,by linarith,by linarith⟩

structure Matches (f : Roof) (a b c d x y z w : Space) : Prop where
  a' : Rep f.A a
  b' : Rep f.B b
  c' : Rep f.C c
  d' : Rep f.D d
  x' : Rep f.X x
  y' : Rep f.Y y
  z' : Rep f.Z z
  w' : Rep f.W w

variable {a b c d x y z w o : Space} {Ω : Set Space}
lemma Rep.zero (p : Rep A a) {l : FormH} (h : l (hom a) = 0) : l A = 0 := by
  rw [p.eq,map_smul,h,smul_zero]
lemma Rep.pos (p : Rep A a) {l : FormH} (h : 0 < l (hom a)) : 0 < l A := by
  rw [p.eq,map_smul]; exact mul_pos p.1 h
lemma Rep.nn (p : Rep A a) {l : FormH} (h : 0 ≤ l (hom a)) : 0 ≤ l A := by
  rw [p.eq,map_smul]; exact mul_nonneg p.1.le h

structure Level (f : Roof) (l : FormH) : Prop where
  a0 : l f.A = 0
  b0 : l f.B = 0
  d0 : l f.D = 0
  x1 : l f.X = 1

lemma normalize (stage : Deck a b c d x y z w) (l : FormH)
    (support : Support Ω o a b c d l) (hx : 0 < l (hom x))
    (ne : J a b d o ≠ 0) :
    ∃ f : Roof, Matches f a b c d x y z w ∧ Level f l := by
  obtain ⟨α,β,γ,δ,ha,hb,hc,hd,top⟩ := stage.roof
  let A := α • hom a
  let B := β • hom b
  let C := γ • hom c
  let D' := δ • hom d
  let X := (l (hom x))⁻¹ • hom x
  let Y := (l (hom y))⁻¹ • hom y
  let Z := (l (hom z))⁻¹ • hom z
  let W := (l (hom w))⁻¹ • hom w
  have hy := Diag.pos stage.xy l support.a0 support.b0 hx
  have hz := Diag.pos stage.yz l support.b0 support.c0 hy
  have hw := Diag.pos stage.zw l support.c0 support.d0 hz
  have hA : Rep A a := (Rep.unit _).copy ha
  have hB : Rep B b := (Rep.unit _).copy hb
  have hC : Rep C c := (Rep.unit _).copy hc
  have hD : Rep D' d := (Rep.unit _).copy hd
  have ea := hA.zero support.a0
  have eb := hB.zero support.b0
  have ec := hC.zero support.c0
  have ed := hD.zero support.d0
  have ex : l X = 1 := by rw [show X = _ from rfl]; simp [X,hx.ne']
  have ey : l Y = 1 := by simp [Y,hy.ne']
  have ez : l Z = 1 := by simp [Z,hz.ne']
  have ew : l W = 1 := by simp [W,hw.ne']
  have t : vol A B D' (hom o) ≠ 0 := by
    have v := vol_scale (hom a) (hom b) (hom d) (hom o) α β δ 1
    rw [one_smul,mul_one] at v
    exact v.symm ▸ mul_ne_zero (by positivity : α*β*δ ≠ 0) (nzJ ne)
  have nz : vol A B D' X ≠ 0 := by
    have h := height t l ea eb ed support.pos.ne' X
    rw [ex,one_mul] at h
    exact right_ne_zero_of_mul (h.symm ▸ t)
  obtain ⟨i,j,pi,pj,t1⟩ := side_ratios (Diag.rescale stage.xy ha hb
    (inv_pos.mpr hy) (inv_pos.mpr hx)) l ea eb ex ey
  obtain ⟨r,s,pr,ps,t2⟩ := side_ratios (Diag.rescale stage.yz hb hc
    (inv_pos.mpr hz) (inv_pos.mpr hy)) l eb ec ey ez
  obtain ⟨g,h,pg,ph,t3⟩ := side_ratios (Diag.rescale stage.zw hc hd
    (inv_pos.mpr hw) (inv_pos.mpr hz)) l ec ed ez ew
  obtain ⟨t,u,pt,pu,t4⟩ := side_ratios (Diag.rescale stage.wx hd ha
    (inv_pos.mpr hx) (inv_pos.mpr hw)) l ed ea ew ex
  obtain ⟨k,rfl,rfl,rfl,rfl⟩ := coefficients nz top t1 t2 t3 t4
  exact ⟨⟨A,B,C,D',X,Y,Z,W,i,j,g,h,k,pi,pj,pg,ph,pu,pr,ps,pt,top,t1,t2,t3,t4,nz⟩,
    ⟨hA,hB,hC,hD,(Rep.unit _).copy (inv_pos.mpr hx),(Rep.unit _).copy (inv_pos.mpr hy),
     (Rep.unit _).copy (inv_pos.mpr hz),(Rep.unit _).copy (inv_pos.mpr hw)⟩,⟨ea,eb,ed,ex⟩⟩

end
end HexMesh.Cone.Collar
