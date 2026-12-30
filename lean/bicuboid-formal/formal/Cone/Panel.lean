import Cone.Outer

namespace HexMesh.Cone
noncomputable section
open Set Filter Topology
open scoped Classical

namespace Table
variable (d : Table) (u : Args) (g : Guide)
def planeFace (k : ℕ) : Set Space :=
  {x ∈ d.domain u g | val (u.form (d.plane k)) x = 0}

def tags (k : ℕ) : Set (d.Id × Side) :=
  {q | ∃ j : Fin d.b, d.skin j.val = (q.1.val,q.2,k)}

def panels (k : ℕ) : Set (Set Space) :=
  (fun q : d.Id × Side => d.tile u q.1 q.2) '' d.tags k

lemma panel_closed (k : ℕ) : IsClosed (⋃₀ d.panels u k) := by
  unfold panels
  rw [sUnion_image]
  exact (d.tags k).toFinite.isClosed_biUnion fun _ _ => sector_closed _ _

variable {d g}
lemma rim_tag (p : d.Placed g) (h : d.Valid) (i : d.Id) (s : Side)
    (hn : d.neighbor i s = none) :
    ∃ k : Fin g.m, (i,s) ∈ d.tags k.val ∧ inward (d.formAt u i) s = u.form (d.plane k.val) := by
  have e := (h.1 i).2 s
  unfold seam at e
  dsimp only at e
  unfold neighbor at hn
  split at hn
  case isTrue => contradiction
  case isFalse h0 =>
    rw [if_neg h0] at e
    let j : Fin d.b := ⟨(d.p i s).other-d.n,by have hl := e.1; omega⟩
    have b := p.1.2.2.2.2 j
    have hh : d.skin j.val = _ := e.2.2
    rw [hh] at b
    exact ⟨⟨(d.p i s).id,b⟩,⟨j,hh⟩,by rw [inward_eq];simp [w,e.2.1]⟩

lemma panel_interior (p : d.Placed g) (h : d.Valid) (k : Fin g.m)
    {x : Space} (hx : x ∈ d.planeFace u g k.val)
    (hi : ∀ l : Fin g.m, l ≠ k → 0 < val (u.form (d.plane l.val)) x) :
    x ∈ ⋃₀ d.panels u k.val := by
  have hx0 : x ∉ interior (d.domain u g) := by
    intro h0
    have hp : 0 < val (u.form (d.plane k.val)) (u.point g.sample) := by
      rw [u.atPoint _ _ (u.positive p.1.2.2.1)]
      exact div_pos (u.positive (p.1.2.2.2.1 k)) (u.positive p.1.2.2.1)
    exact (positive_inside _ h0 (fun _ h => h k) hp).ne' hx.2
  obtain ⟨i,s,hn,he⟩ := (covers u h p).outer hx.1 hx0
  obtain ⟨l,hq,eq⟩ := rim_tag u p h i s hn
  change x ∈ d.tile u i s at he
  have e : val (u.form (d.plane l.val)) x = 0 := by
    rw [←eq]
    unfold tile at he
    rw [←(frame u h i).side_eq s] at he
    exact he.2
  have h0 : l = k := by_contra fun en => (hi l en).ne' e
  subst l
  exact mem_sUnion.mpr ⟨_,⟨(i,s),hq,rfl⟩,he⟩

/-- Use one point of the relative interior to include smaller boundary strata. -/
lemma panel_cover (p : d.Placed g) (h : d.Valid) (k : Fin g.m)
    {z : Space} (hz : z ∈ d.planeFace u g k.val)
    (hi : ∀ l : Fin g.m, l ≠ k → 0 < val (u.form (d.plane l.val)) z) :
    d.planeFace u g k.val ⊆ ⋃₀ d.panels u k.val := by
  intro x hx
  by_contra hn
  have op := (d.panel_closed u k.val).isOpen_compl
  have ct : Continuous (mix x z) :=
    (continuous_const.sub continuous_id').smul continuous_const |>.add
      (continuous_id'.smul continuous_const)
  have he := ct.tendsto 0
  rw [show mix x z 0 = x by simp [mix]] at he
  have ht : Tendsto (mix x z) (𝓝[>] (0:ℝ)) (𝓝 x) := tendsto_nhdsWithin_of_tendsto_nhds he
  have le : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,t0,t1,e⟩ := (eventually_mem_nhdsWithin.and (le.and (ht.eventually (op.mem_nhds hn)))).exists
  apply e
  apply panel_interior u p h k
  · refine ⟨d.domain_convex u g hx.1 hz.1 (sub_nonneg.mpr t1.le)
        (le_of_lt t0) (by ring),?_⟩
    rw [val_mix_pt,hx.2,hz.2,mul_zero,mul_zero,zero_add]
  · intro l hl
    rw [val_mix_pt]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t1.le) (hx.1 l))
      (mul_pos t0 (hi l hl))
end Table
end
end HexMesh.Cone
