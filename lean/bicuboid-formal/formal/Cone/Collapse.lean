import Cone.Cotransfer
namespace HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 1800000

variable {a b c d x y z w e f g h i j k l o : Space} {m : FormH}

/-- If the old waist is warped, every linear form vanishing on the new
waist also vanishes on the entire cap. -/
lemma cap_collapse (warp : orient x y z w ≠ 0)
    (roof : SpanStep a b c d e f g h o) (r : J a b d o ≠ 0)
    (ab : SpanStep a b y x e f j i o) (rab : J a b x o ≠ 0)
    (bc : SpanStep b c z y f g k j o) (rbc : J b c y o ≠ 0)
    (cd : SpanStep c d w z g h l k o) (rcd : J c d z o ≠ 0)
    (da : SpanStep d a x w h e i l o) (rda : J d a w o ≠ 0)
    (mi : m (hom i) = 0) (mj : m (hom j) = 0) (mk : m (hom k) = 0)
    (ml : m (hom l) = 0) : m (hom e) = 0 ∧ m (hom f) = 0 ∧
      m (hom g) = 0 ∧ m (hom h) = 0 := by
  obtain ⟨α,pa⟩ := transport_height ab.da.rot.flip mi
  obtain ⟨β,pb⟩ := transport_height bc.da.rot.flip mj
  obtain ⟨γ,pc⟩ := transport_height cd.da.rot.flip mk
  obtain ⟨δ,pd⟩ := transport_height da.da.rot.flip ml
  obtain ⟨p,q⟩ := ab.echo_side rab mi mj pa pb
  obtain ⟨s,t⟩ := bc.echo_side rbc mj mk pb pc
  obtain ⟨u,v⟩ := cd.echo_side rcd mk ml pc pd
  obtain ⟨w₀,_⟩ := da.echo_side rda ml mi pd pa
  let Q := plane (hom e) (hom f) (hom h)
  have ne : Q (hom a) ≠ 0 := roof.above r
  let K := ((m (hom a)-α)/Q (hom a)) • Q
  have ka : K (hom a) = m (hom a)-α := div_mul_cancel₀ _ ne
  have ke : K (hom e) = 0 := by simp [K,Q]
  have kf : K (hom f) = 0 := by simp [K,Q]
  have kh : K (hom h) = 0 := by simp [K,Q]
  have kg : K (hom g) = 0 := by
    have zg : Q (hom g) = 0 := roof.high.flat
    simp [K,zg]
  have kb := q.pass ke kf ka
  have kc := t.pass kf kg kb
  have kd := v.pass kg kh kc
  have d₀ := roof.low.echo (m-K)
  simp only [LinearMap.sub_apply,ka,kb,kc,kd,sub_sub_cancel] at d₀
  rw [←pa.1,←pb.1,←pc.1,←pd.1]
  exact zero_ring warp d₀ p s u w₀
end
end HexMesh.Cone.Collar
