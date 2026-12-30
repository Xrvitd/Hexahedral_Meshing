import Cone.BridgeFrame
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

namespace Fold

variable {x : ℕ → Space} {o : Space} {σ τ : ℤ} {a b c d y z : ℕ}

theorem chart_of (p : D (x a) (x b) (x c) (x d)) (u : σ ≠ 0)
    (h : J (x a) (x b) (x d) o = σ) : Nonempty (Chart x o σ a b c d) := by
  obtain ⟨α,β,γ,δ,A,B,C,D',eq⟩ := p
  have e := congrArg (fun z : H => α⁻¹ • z) eq
  dsimp only at e
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,inv_mul_cancel₀ A.ne',one_smul] at e
  exact ⟨⟨⟨⟨_,_,_,_,Collar.independent _ _ _ _ (h ▸ u : J (x a) (x b) (x d) o ≠ 0)⟩,
    _,_,_,_,mul_pos (inv_pos.mpr A) B,mul_pos (inv_pos.mpr A) C,
    mul_pos (inv_pos.mpr A) D',e⟩,rfl,rfl,rfl,rfl,rfl,h⟩⟩

namespace Chart
theorem read (p : Chart x o σ a b c d) {i j k : ℝ}
    (eq : hom (x a) + j • hom (x c) = i • hom (x b) + k • hom (x d)) : p.b = i := by
  rw [←p.xa,←p.xb,←p.xc,←p.xd] at eq
  exact (Shell.Adaptive.unique p.toShape eq).symm

theorem compare (p : Chart x o σ a b c d) (q : Chart x o τ a b y z)
    (e : Alike (x a) (x b) (x c) (x d) (x y) (x z)) : p.b = q.b := by
  obtain ⟨_,_,_,_,_,h,k⟩ := e
  exact (p.read h).trans (q.read k).symm

theorem measure (p : Chart x o σ a b c d)
    {A B C D : H} (ha : Rep A (x a)) (hb : Rep B (x b))
    (hc : Rep C (x c)) (hd : Rep D (x d))
    {w i j k : ℝ} (hw : 0 < w)
    (e : w • A + j • C = i • B + k • D) : p.b = (w*A 3)⁻¹*(i*B 3) := by
  rw [ha.eq,hb.eq,hc.eq,hd.eq,smul_smul,smul_smul,smul_smul,smul_smul] at e
  have t:=congrArg (fun z : H => (w*A 3)⁻¹ • z) e
  dsimp only at t
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    inv_mul_cancel₀ (mul_pos hw ha.1).ne',one_smul] at t
  exact p.read t

theorem via_plane (p : Chart x o σ a b c d) (F : FormH)
    (hc : F (hom (x c))=0) (hd : F (hom (x d))=0) (hb : 0 < F (hom (x b))) :
    p.b = F (hom (x a)) / F (hom (x b)) := by
  have e := congrArg F p.diagonal
  simp only [p.xa,p.xb,p.xc,p.xd,map_add,map_smul,smul_eq_mul,hc,hd,mul_zero,add_zero] at e
  exact (eq_div_iff hb.ne').mpr e.symm
end Chart

lemma descend {A B C D' : H}
    (ha : Rep A (x a)) (hb : Rep B (x b)) (hc : Rep C (x c)) (hd : Rep D' (x d))
    (e : Diag A B C D') : D (x a) (x b) (x c) (x d) := by
  simpa only [ha.2,hb.2,hc.2,hd.2] using e.dropped ha.1 hb.1 hc.1 hd.1

end Fold

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Fold.Chart.measure
