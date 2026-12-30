import Cone.Envelope
import Cone.Barycentric

/-! Only exposed walls contribute to the current of an open fragment. -/
namespace HexMesh.Cone
noncomputable section
open Set Proj
open scoped Classical

namespace Table
variable (d : Table) (u : Args) (L : Chart)

def mapV (i : d.Id) := act L ∘ d.ptsAt u i
def mapF (i : d.Id) := shift L (d.formAt u i)
def Safe := ∀ i : d.Id, ∀ c, d.ptsAt u i c ∈ good L
def flow (e : Test) (p : d.Id × Side) :=
  e.wall (d.mapV u L p.1) (d.mapF u L p.1) p.2

variable {d u L}
lemma physical (h : d.Valid) (p : d.Safe u L) (i : d.Id) :
    Frame (d.mapF u L i) (d.mapV u L i) :=
  moved_frame L (p i) (d.supports u h i) (d.oriented_sign u h i)

lemma sign (h : d.Valid) (p : d.Safe u L) (i : d.Id) (c : Corner) :
    sgn (jac (d.mapF u L i) c) = chirality L := by
  rw [mapF,shift_sign L (p i) (d.supports u h i),sgn_pos (d.oriented_sign u h i c),mul_one]

lemma cancellation (h : d.Valid) (p : d.Safe u L) (e : Test)
    {i j : d.Id} {s t : Side} (eq : d.neighbor i s = some (j,t)) :
    d.flow u L e (j,t) = -d.flow u L e (i,s) := by
  obtain ⟨_,_,tiles,op⟩ := d.paired u h eq
  have sideEq : sector (d.mapV u L j) t = sector (d.mapV u L i) s := by
    have good' (k : d.Id) : body (d.ptsAt u k) ⊆ good L :=
      convexHull_min (range_subset_iff.mpr (p k)) (Proj.region L)
    unfold sector mapV
    simp only [Function.comp_def,part_eq L (good' j),part_eq L (good' i)]
    exact congrArg (fun T => act L '' T) tiles.symm
  have opp : ∀ x, val (inward (d.mapF u L j) t) x = -val (inward (d.mapF u L i) s) x := by
    have w : ∀ x ∈ good L, val (inward (d.mapF u L j) t) (act L x) =
        -val (inward (d.mapF u L i) s) (act L x) := by
      intro x hx
      rw [mapF,mapF,shift_eval L _ _ hx,shift_eval L _ _ hx,op,eval_neg,mul_neg]
    let g := linearMix 1 1 (inward (d.mapF u L j) t) (inward (d.mapF u L i) s)
    have zeroes (y) (hy : y ∈ body (d.mapV u L i)) : val g y = 0 := by
      have sub : body (d.mapV u L i) ⊆ good L.symm := convexHull_min
        (range_subset_iff.mpr fun c => good_back L _ (p i c)) (Proj.region _)
      have he := w _ (good_back L.symm _ (sub hy))
      rw [show act L (act L.symm y) = y from inverse L.symm y (sub hy)] at he
      simp [g,val_mix,he]
    obtain ⟨y,hy⟩ := (d.physical h p i).full
    intro x
    have mn : ∀ᶠ r in nhds (0:ℝ), mix y x r ∈ interior (body (d.mapV u L i)) :=
      (mix_cont y x).continuousAt (isOpen_interior.mem_nhds (by simpa [mix] using hy))
    have n : ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), mix y x r ∈ interior (body (d.mapV u L i)) :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds mn
    obtain ⟨r,hr,he⟩ := (eventually_mem_nhdsWithin.and n).exists
    have z := zeroes _ (interior_subset he)
    rw [val_mix_pt,zeroes y (interior_subset hy),mul_zero,zero_add] at z
    have q := (mul_eq_zero.mp z).resolve_left (ne_of_gt (show 0 < r from hr))
    simp only [g,val_mix,one_mul] at q
    exact eq_neg_of_add_eq_zero_left q
  simp [flow,Test.wall,sideEq,opp]

def entry (h : d.Valid) (r : d.Rim) : d.Id × Side :=
  (⟨(d.skin r).1,(h.2 r).1⟩,(d.skin r).2.1)

lemma unpaired_eq (h : d.Valid) (r : d.Rim) :
    d.neighbor (entry h r).1 (entry h r).2 = none := by
  have hn := (h.2 r).2
  change (d.p (entry h r).1 (entry h r).2).other = d.n + r.val at hn
  unfold neighbor
  rw [dif_neg (show ¬(d.p (entry h r).1 (entry h r).2).other < d.n by omega)]

lemma entry_inj (h : d.Valid) : Function.Injective (entry h) := by
  intro i j e
  have hi : (d.p (entry h i).1 (entry h i).2).other = d.n+i.val := (h.2 i).2
  have hj : (d.p (entry h j).1 (entry h j).2).other = d.n+j.val := (h.2 j).2
  rw [e,hj] at hi
  exact Fin.ext (Nat.add_left_cancel hi.symm)

lemma find_entry (h : d.Valid) (i : d.Id) (s : Side) (ne : d.neighbor i s = none) :
    ∃ r, entry h r = (i,s) := by
  have e := (h.1 i).2 s
  unfold seam at e
  dsimp only at e
  unfold neighbor at ne
  split at ne
  case isTrue => contradiction
  case isFalse hn =>
    rw [if_neg hn] at e
    let r : d.Rim := ⟨(d.p i s).other-d.n,by have := e.1; omega⟩
    have eq : d.skin r = (i.val,s,(d.p i s).id) := e.2.2
    exact ⟨r,Prod.ext (Fin.ext (congrArg Prod.fst eq)) (congrArg (fun z => z.2.1) eq)⟩

theorem rim_current (h : d.Valid) (p : d.Safe u L) (e : Test) :
    current (d.mapV u L) (d.mapF u L) e = ∑ r : d.Rim, d.flow u L e (entry h r) := by
  let f := d.flow u L e
  let b := d.atlas u h
  let g := fun a : d.Id × Side => if d.neighbor a.1 a.2 = none then f a else 0
  have add (q : d.Id × Side) : f q + f (b.swap q) = g q + g q := by
    rcases q with ⟨i,s⟩
    change f (i,s) + f ((d.neighbor i s).getD (i,s)) = _
    cases hn : d.neighbor i s with
    | none => simp [g,hn]
    | some q =>
      rcases q with ⟨j,t⟩
      simp [g,hn,f,cancellation h p e hn]
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun q _ => add q)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp b.swap f] at hh
  have he : ∑ q, f q = ∑ q, g q := by omega
  have et : current (d.mapV u L) (d.mapF u L) e = ∑ q, f q := by rw [Fintype.sum_prod_type]; rfl
  rw [et]
  refine he.trans ?_
  symm
  refine Fintype.sum_of_injective (entry h) (entry_inj h) _ _ ?_ ?_
  · rintro ⟨i,s⟩ no
    have n : d.neighbor i s ≠ none := fun e => no (find_entry h i s e)
    simp [g,n]
  · intro r
    simp [g,unpaired_eq h,f]
end Table
end
end HexMesh.Cone
