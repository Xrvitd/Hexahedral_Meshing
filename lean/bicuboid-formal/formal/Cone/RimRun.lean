import Cone.Loop

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


namespace Loop

abbrev Line := Loop →ₗ[ℝ] Rail

def east (L : H) : Line where
  toFun x := (x.1,left x L)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · change (x.1+y.1)+(x.2.1+y.2.1) • L = (x.1+x.2.1 • L) + (y.1+y.2.1 • L)
      rw [add_smul];abel
  map_smul' s x := by
    apply Prod.ext
    · rfl
    · change s • x.1+(s*x.2.1) • L = s • (x.1+x.2.1 • L)
      rw [smul_add,smul_smul]

def west (R : H) : Line where
  toFun x := (x.1,right x R)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · change (x.1+y.1)+(x.2.2+y.2.2) • R = (x.1+x.2.2 • R) + (y.1+y.2.2 • R)
      rw [add_smul];abel
  map_smul' s x := by
    apply Prod.ext
    · rfl
    · change s • x.1+(s*x.2.2) • R = s • (x.1+x.2.2 • R)
      rw [smul_add,smul_smul]

def north (L R : H) : Line where
  toFun x := (left x L,apex x L R)
  map_add' x y := by
    have he : left (x+y) L = left x L + left y L := congrArg Prod.snd ((east L).map_add x y)
    apply Prod.ext he
    change left (x+y) L+(x.2.2+y.2.2) • R = apex x L R+apex y L R
    rw [he,add_smul];unfold apex;abel
  map_smul' s x := by
    have he : left (s • x) L = s • left x L := congrArg Prod.snd ((east L).map_smul s x)
    apply Prod.ext he
    change left (s • x) L+(s*x.2.2) • R = s • apex x L R
    rw [he,apex,smul_add,smul_smul]

def south (L R : H) : Line where
  toFun x := (right x R,apex x L R)
  map_add' x y := Prod.ext (congrArg Prod.snd ((west R).map_add x y))
    (by have eq := congrArg Prod.snd ((north L R).map_add x y); exact eq)
  map_smul' s x := Prod.ext (congrArg Prod.snd ((west R).map_smul s x))
    (by have eq := congrArg Prod.snd ((north L R).map_smul s x); exact eq)

def roundTrip (u : Line) (x y z : Loop) (e : Test) := rim e (u x) (u y) (u z)
def bill (L R : H) (x y z : Loop) (e : Test) :=
  roundTrip (east L) x y z e + roundTrip (north L R) x y z e -
  roundTrip (west R) x y z e - roundTrip (south L R) x y z e

lemma read (x y : Loop) (L R : H) (e : Test) :
    leg L R e x y = side e (east L x) (east L y) + side e (north L R x) (north L R y) -
      side e (west R x) (west R y) - side e (south L R x) (south L R y) := rfl

lemma subdivide (x y l r : H) {σ : ℤ} (s : sgn (vol x y l r) = σ)
    (a b c d : ℝ) (h : 0 < a*d-b*c) :
    sgn (vol (a • x+b • y) (c • x+d • y) l r) = σ := by
  have k : vol (a • x+b • y) (c • x+d • y) l r = (a*d-b*c)*vol x y l r := by
    simp only [vol,four,asRow,det3,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  rw [k,sgn_mul,sgn_pos h,one_mul,s]

lemma all_six {x y z : Loop} {L R : H} {σ : ℤ} (nz : σ ≠ 0)
    (gx : good x) (gy : good y) (gz : good z) (l : 0 < L 3) (r : 0 < R 3)
    (s₁ : sgn (vol x.1 y.1 L R) = σ) (s₂ : sgn (vol y.1 z.1 L R) = σ)
    (s₃ : sgn (vol z.1 x.1 L R) = σ) :
    Realizes 6 (fun e => σ * bill L R x y z e) := by
  have b := (gy.scale (by norm_num : (0:ℝ)<2)).add gz
  have c := gy.add (gz.scale (by norm_num : (0:ℝ)<2))
  have d := gx.add gz
  have e₁ := belt_one gx gy l r nz s₁
  have e₂ := belt_one gy b l r nz (by
    simpa only [one_smul,zero_smul,add_zero] using subdivide _ _ _ _ s₂ 1 0 2 1 (by norm_num))
  have e₃ := belt_one b c l r nz (by
    simpa only [one_smul] using subdivide _ _ _ _ s₂ 2 1 1 2 (by norm_num))
  have e₄ := belt_one c gz l r nz (by
    simpa only [one_smul,zero_smul,zero_add] using subdivide _ _ _ _ s₂ 1 2 0 1 (by norm_num))
  have e₅ := belt_one gz d l r nz (by
    simpa only [one_smul,zero_smul,add_zero,add_comm z.1 x.1] using
      subdivide _ _ _ _ s₃ 1 0 1 1 (by norm_num))
  have e₆ := belt_one d gx l r nz (by
    simpa only [one_smul,zero_smul,zero_add,add_comm z.1 x.1] using
      subdivide _ _ _ _ s₃ 1 1 0 1 (by norm_num))
  apply (((e₁.add e₂).add (e₃.add e₄)).add (e₅.add e₆)).pointwise
  intro e
  simp only [bill,roundTrip,rim,read,map_add,map_smul]
  ring

end Loop

end
end HexMesh.Cone.Sweep

