import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M27
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M28
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M43
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M44

noncomputable section

-- === StanleyM3.Three.QuadraticRoom ===
section
/-! The shifted placements require a genuinely varying quadratic.
If the quadratic were common, its third mixed moment would vanish. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
namespace Frame
variable (H : Frame P e r z)
include H

theorem common_double (C : Change P e σ) (ha : a < 2*r+σ) :
    Common (l+h) (Disjoint.mix r r) := by
  intro x hx y hy
  have := C.high
  have := C.pos
  exact H.mixed_equal hy hx H.band.mem H.band.mem (by omega : σ ≤ e) (C.before _ hy _ hx)
    (by omega)

theorem common_moment (V : Stripped q r z (Icc r a) x w t G N)
    (C : Change P e σ) (ha : a < 2*r+σ) (hi : i ∈ Icc r a) :
    X^(w+1) ∣ bracket l h (fun x => Disjoint.mix r r x * deriv i x) := by
  have hx : x ∈ l+h := by simp [V.left]
  rw [bracket_eq (g := fun y => Disjoint.mix r r x * deriv i y)
    (fun y hy => by rw [H.common_double C ha y hy x hx]),bracket_mul]
  exact dvd_mul_of_dvd_right (V.force_slope hi) _

theorem off_room (V : OffCase q r z (Icc r a) x w G N δ) (C : Change P e σ)
    (hz : clearMarks (N 0) = 0) : 2*r+σ ≤ a := by
  by_contra! ha
  have hm := H.common_moment V.toStripped C ha V.mem
  have he := full_extraction (fun _ => V.above) V.mem V.second_row.coeff
  change (geom (pd r 3 (sqSum l h))).coeff w =
    ((3 : ℕ).factorial : ℚ[X])*clearMarks (secondHead a l h (Icc r a) N) at he
  have hv : clearMarks (N 2) = 0 := by rw [V.weight (by decide : 2*(3-2)<3),map_zero]
  rw [triple_single q V.triple (by have := V.big;omega),← map_ofNat Polynomial.C 6,
    coeff_C_mul,X_pow_dvd_iff.mp hm w (by omega),mul_zero,clear_second hv,(V.second hz).1] at he
  exact V.ne (by norm_num [Nat.factorial] at he;simpa using he)

theorem on_room (V : OnCase q r z (Icc r a) x w G N δ) (C : Change P e σ)
    (hz : read z (N 0) = 0) : 2*r+σ ≤ a := by
  by_contra! ha
  have hm := H.common_moment V.toStripped C ha V.prev
  have he := (V.force_three V.mem V.mem).2
  rw [X_pow_dvd_iff.mp hm w (by omega),ite_eq_left ⟨rfl,rfl⟩,(V.shifted hz).1,
    mul_neg,neg_neg] at he
  exact V.ne ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))

end Frame

end StanleyM3.Three
end

-- === StanleyM3.Three.LastCompletion ===
section
/-! Completing by an absent earlier mark. The remaining coefficient
counts the minimal contacts, less at most one from the root itself. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
namespace Frame
variable (H : Frame P e r z)
include H

omit H in
theorem off_lower (V : OffCase q r z (Icc r a) x w G N δ)
    (hz : clearMarks (N 0) = 0) : 2*a+s < 3*r+z+w := by
  have hh := (q.original (V.hit V.prev V.ordered.ne' hz
    ((V.second hz).2.trans_ne (neg_ne_zero.mpr V.ne)))).1
  omega

theorem off_bound (V : OffCase q r z (Icc r a) x w G N δ) (L : OffProduct a r z σ G)
    (hz : clearMarks (N 0) = 0) : 3*a+s+1 < 3*r+2*z+w := by
  by_contra! he
  have := off_lower V hz
  let i := 3*a+s+1-(3*r+z+w)
  have hi : z ≤ i := by unfold i;omega
  have hi' : i ≤ a := by unfold i;omega
  have hr := V.ordered.le.trans hi
  exact V.complement hz hi (mem_Icc.mpr ⟨hr,hi'⟩) (L.old _ hi hi')
    (H.root_choices (x := x) (by simp [V.left]) hr) (by unfold i;omega)

theorem extra_nonzero (V : OffCase q r z (Icc r a) x w G N δ) (L : OffProduct a r z σ G)
    (hz : clearMarks (N 0) = 0) (hi : r ≤ i) (hi' : i < a) (ha : a = r+i+σ)
    (hv : 2*a < 3*r+i+w) : read i (restored a (Icc r a) u N) ≠ 0 := by
  have hh : read i (N 1) = 0 := by
    by_contra he
    rcases hi.eq_or_lt with h|h
    · subst i;have := V.upper_next he;omega
    have := V.upper (mem_Icc.mpr ⟨hi,hi'.le⟩) h.ne' he
    omega
  rw [V.full_first hz,ite_eq_right hi'.ne,mul_zero,add_zero]
  intro he
  have ht := V.cubic_next rfl i
  rw [he,hh,sub_zero,zero_add,(V.second hz).1] at ht
  have hu := L.edge i hi hi'.le ha
  rw [V.base] at hu
  rcases hu with hu|hu <;>
    rcases H.root_choices (x := x) (by simp [V.left]) hi hi' with hr|hr <;> rw [hr,hu] at ht
  · exact mul_ne_zero (by norm_num : (2:ℚ[X]) ≠ 0) V.ne (by linear_combination -ht)
  · exact V.ne (by linear_combination -ht)
  · exact mul_ne_zero (by norm_num : (3:ℚ[X]) ≠ 0) V.ne (by linear_combination -ht)
  exact mul_ne_zero (by norm_num : (2:ℚ[X]) ≠ 0) V.ne (by linear_combination -ht)

theorem extra_forbidden (V : OffCase q r z (Icc r a) x w G N δ) (L : OffProduct a r z σ G)
    (hz : clearMarks (N 0) = 0) (hi : r ≤ i) (hi' : i < a) (ha : a = r+i+σ)
    (hj : z < j) (hj' : j < z+P.d) (he : 3*a+s+1=3*r+j+i+w) : False := by
  have := P.size
  have := H.oldSize
  have := P.half
  have ha' : j < a := by omega
  have hv := H.extra_nonzero V L hz hi hi' ha (by omega)
  have hh := (V.packet H.top).two
    (mem_Icc.mpr ⟨V.ordered.le.trans hj.le,ha'.le⟩) (V.ordered.trans hj).ne'
    (mem_Icc.mpr ⟨hi,hi'.le⟩) he
  rw [V.old_vanish hz hj.le ha' (L.old _ hj.le ha'.le)
    (H.gap_zero (by simp [V.left]) hj hj'),zero_add] at hh
  exact hv hh

end Frame

end StanleyM3.Three
end

-- === StanleyM3.Three.Boundary ===
section
/-! Both half-order boundary tests for three branches. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
namespace Frame
variable (H : Frame P e r z)
include H

theorem cross_one_side (C : Change P e σ)
    (hd : ∀ x ∈ l, ∀ y ∈ h, P.new e x ≠ P.new e y)
    (ho : TwoOther l h (newHead P e σ)) : 2*(P.b+e) < a := by
  by_contra! ha
  obtain ⟨x,w,G,N,V,L,hw⟩ := H.off_row C hd ho
  have := H.oldSize
  have := H.newSize
  have := H.room.outer
  have := P.size
  have := H.next.bounded
  have := P.geo_lt
  have := C.high
  have := C.pos
  have hz := V.no_base (fun i hi hi' _ => mem_Icc.mpr ⟨V.ordered.le.trans hi.le,hi'⟩)
    (by omega)
  have hv := H.off_room V C hz
  have ht := H.off_bound V L hz
  let i := a-(r+σ)
  have hi : r ≤ i := by unfold i;omega
  have hi' : i < a := by unfold i;omega
  have he : a = r+i+σ := by unfold i;omega
  let j := 3*a+s+1-(3*r+i+w)
  exact H.extra_forbidden V L hz hi hi' he (j := j) (by unfold j;omega)
    (by unfold j;omega) (by unfold j;omega)

theorem threecross (hd : ∀ x ∈ l, ∀ y ∈ h, P.new e x ≠ P.new e y) :
    2*(P.b+e) < a := by
  obtain ⟨σ,C⟩ := H.change
  rcases two_other q.lenL q.lenR C.varies with ho|ho
  · exact H.cross_one_side C hd ho
  exact H.opposite.cross_one_side C.opposite (fun _ hy _ hx => (hd _ hx _ hy).symm) ho

omit H in
theorem on_lone (V : OnCase q r z (Icc r a) x w G N δ) (L : OnProduct a r z σ G)
    (hh : read z (N 0) ≠ 0) : 3*a+s+1 ≤ 2*r+2*z+w := by
  by_contra! ht
  have := V.lone_limit hh
  let i := 3*a+s+1-(2*r+z+w)
  have hi : z < i := by unfold i;omega
  have hi' : i ≤ a := by unfold i;omega
  exact hh (V.lone_forbidden (mem_Icc.mpr ⟨(V.ordered.trans hi).le,hi'⟩)
    (V.ordered.trans hi).ne' (L.old _ hi hi') (by unfold i;omega))

theorem threecrossmatch (hb : k < P.b) (he : l.map (P.new e) = h.map (P.new e)) :
    2*(P.b+e) < a := by
  by_contra! ha
  obtain ⟨σ,C⟩ := H.change
  obtain ⟨x,y,n,G,N,_,_,_,J,V,L,_⟩ := H.matched_row C he
  have := H.trail.segment
  have := C.high
  have := C.pos
  have := J.high
  have := H.trail.geo_lt
  have := H.next.bounded
  have := H.room.outer
  have := H.newSize
  have := H.oldSize
  have hs := H.late hb
  have hz : read z (N 0) = 0 := by
    by_contra hh
    have := on_lone V L hh
    omega
  have := H.on_room V C hz
  have := V.shifted_limit hz
  let i := 3*a+s+1-(2*r+2*z+(n+2*σ))
  have hi : r < i := by unfold i;omega
  have hi' : i ≤ a := by unfold i;omega
  have he' : 3*a+s+1=2*r+2*z+i+(n+2*σ) := by unfold i;omega
  exact V.forbidden (hs.trans V.ordered) hz (mem_Icc.mpr ⟨hi.le,hi'⟩) hi.ne' (hs.trans hi)
    (L.choices _ hi hi') (L.pair _ hi hi' (by omega))
    (H.root_choices (by simp [V.left]) hi.le) he'

end Frame

end StanleyM3.Three
end

-- === StanleyM3.Three.Centered ===
section
/-! Align the three occurrences, placing a singleton residue first.
No half-order inequality is used for the new mark. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}

open Finset

theorem list_three (x y z : RTree) :
    univ.val.map ![x,y,z] = x ::ₘ y ::ₘ z ::ₘ 0 := by
  rw [Fin.univ_val_map];rfl

theorem centered {f : RTree → RTree} {b d : RTree}
    (he : l.map f = h.map f) (hn : (l.map f).Nodup)
    (hx : x ∈ l) (hy : h = b ::ₘ d ::ₘ y ::ₘ 0) (hp : f y = f x) :
    ∃ D : Deck 3 l h, Index f l h D.left D.right ∧
      D.left 0 = x ∧ D.right 0 = y ∧ D.right 1 = b ∧ D.right 2 = d := by
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hx
  have hh : h = y ::ₘ b ::ₘ d ::ₘ 0 := by
    rw [hy,Multiset.cons_swap d y,Multiset.cons_swap b y]
  rw [ht,hh,Multiset.map_cons,Multiset.map_cons,hp,Multiset.cons_inj_right,
    Multiset.map_cons,Multiset.map_cons,Multiset.map_zero] at he
  obtain ⟨v,hv,hb⟩ := Multiset.mem_map.mp (show f b ∈ t.map f by simp [he])
  obtain ⟨t',ht'⟩ := Multiset.exists_cons_of_mem hv
  rw [ht',Multiset.map_cons,hb,Multiset.cons_inj_right] at he
  obtain ⟨w,hw,hd⟩ := Multiset.mem_map.mp (show f d ∈ t'.map f by simp [he])
  obtain ⟨t'',ht''⟩ := Multiset.exists_cons_of_mem hw
  rw [ht'',Multiset.map_cons,hd,Multiset.cons_inj_right,Multiset.map_eq_zero] at he
  have hl : univ.val.map ![x,v,w] = l := by rw [list_three,ht,ht',ht'',he]
  let D : Deck 3 l h := ⟨![x,v,w],![y,b,d],hl,by rw [list_three,hh]⟩
  refine ⟨D,⟨D.listL,D.listR,?_,aligned_unique D hn⟩,rfl,rfl,rfl,rfl⟩
  intro i
  fin_cases i
  · exact hp
  · exact hb.symm
  exact hd.symm

structure TripleFrame (P : Record q) (e r z σ w : ℕ) (D : Deck 3 l h)
    (b₀ : Fin 3 → ℕ) (G : R) (N : ℕ → R) : Prop extends Frame P e r z where
  initial : P.b = k
  first : Change P e σ
  index : Index (P.new e) l h D.left D.right
  old : ∀ i, Touch P (D.left i) (D.right i) (b₀ i)
  lower : NewJump P e (D.left 0) (D.right 1) σ
  upper : NewJump P e (D.left 0) (D.right 2) σ
  order : ∀ i, w = b₀ i + sumDepth (P.label e) h (D.left i)
  choice : (e=P.geo ∧ ∀ i, b₀ i=P.geo) ∨
    (e=P.geo → ∀ i, P.γ (D.right i) = P.γ (D.left i))
  row : OnCase q r z (Icc r a) (D.left 0) w G N (read z G)
  coeffs : OnProduct a r z σ G

theorem NewJump.depth (J : NewJump P e x y n) :
    Disjoint.depth (P.label e x) (P.label e y) = n := by
  rw [Disjoint.depth,Record.label,Record.label,← curve_sub,curve_order]
  exact order_at J.close J.hit

theorem Frame.triple_frame (H : Frame P e r z) (hb : P.b = k)
    (he : l.map (P.new e) = h.map (P.new e)) (hn : (l.map (P.new e)).Nodup) :
    ∃ σ w D b₀ G N, TripleFrame P e r z σ w D b₀ G N := by
  obtain ⟨σ,C⟩ := H.change
  obtain ⟨x,y,n,G,N,hx,_,hs,J,V,L,b,d,ht,hb',hd'⟩ := H.matched_row C he
  obtain ⟨D,hD,hx',hy',h₁,h₂⟩ := centered he hn hx ht hs
  choose p₀ hp using fun i => cross_contact H.trail H.disjoint (hD.mem_left i) (hD.mem_right i)
  obtain ⟨w,hw,hc⟩ := H.next.alphaorder H.trail H.disjoint (he ▸ hn)
  have hw' := hw _ hx _ (by simp [ht] : y ∈ h) hs _ J
  have hv : P.label e y = P.label e x :=
    (H.next.label_iff H.trail H.room.outer J.left J.right).mpr hs
  rw [sumDepth,listed_sum hD.right,Fin.sum_univ_three,hy',h₁,h₂,hb'.depth,hd'.depth,hv,same_depth] at hw'
  have hw'' : w = n+2*σ := by omega
  refine ⟨σ,w,D,p₀,G,N,H,hb,C,hD,hp,by rwa [hx',h₁],by rwa [hx',h₂],
    fun i => hw _ (hD.mem_left i) _ (hD.mem_right i) (hD.paired i) _ (hp i),?_,
    by rwa [hx',hw''],L⟩
  rcases hc with ⟨he,hc⟩|hc
  · exact .inl ⟨he,fun i => hc _ (hD.mem_left i) _ (hD.mem_right i) (hD.paired i) _ (hp i)⟩
  exact .inr fun h₀ i => hc h₀ _ (hD.mem_left i) _ (hD.mem_right i) (hD.paired i)

end StanleyM3.Three
end

-- === StanleyM3.Three.ThreeContacts ===
section
/-! The selected row has two minimal contacts. The remaining two
rows have one minimal contact and one common contact. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}

open Finset

abbrev curves (P : Record q) (e : ℕ) (D : Deck 3 l h) := names P e D.left
abbrev distance (P : Record q) (e : ℕ) (D : Deck 3 l h) := Disjoint.reach (curves P e D)

theorem distance_self (P : Record q) (e : ℕ) (D : Deck 3 l h) (ι : Fin 3) :
    distance P e D ι ι = 0 := by simp [distance,Disjoint.reach]

theorem distance_symm (P : Record q) (e : ℕ) (D : Deck 3 l h) (ι κ : Fin 3) :
    distance P e D ι κ = distance P e D κ ι := by
  rw [distance,Disjoint.reach,Disjoint.reach,← neg_sub,natTrailingDegree_neg]

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem same_name (ι : Fin 3) : P.corrected e (D.right ι) = curves P e D ι :=
  T.same_type (T.index.left_all ι) (T.index.right_all ι) (T.index.paired ι)

theorem injective : Function.Injective (curves P e D) := by
  intro i j he
  exact T.index.unique ((T.next.label_iff T.trail T.room.outer (T.index.left_all j)
    (T.index.left_all i)).mp (congrArg curve he))

theorem distance_jump (hne : ι ≠ κ) :
    NewJump P e (D.left ι) (D.left κ) (distance P e D ι κ) := by
  obtain ⟨t,J⟩ := T.jump (T.index.left_all ι) (T.index.left_all κ) (T.index.unique.ne hne)
  rw [distance_symm,distance,Disjoint.reach,curves,names,names,order_at J.close J.hit]
  exact J

theorem short (ι κ : Fin 3) : distance P e D ι κ < e := by
  by_cases he : ι = κ
  · rw [he,distance_self];exact T.next.pos
  have := (T.distance_jump he).high
  omega

theorem distance_first (hne : ι ≠ 0) : distance P e D 0 ι = σ := by
  have J : NewJump P e (D.left 0) (D.right ι) σ := by
    fin_cases ι
    · exact (hne rfl).elim
    · exact T.lower
    exact T.upper
  rw [distance_symm,distance,Disjoint.reach,← T.same_name,curves,names,order_at J.close J.hit]

theorem total (ι : Fin 3) : w = b₀ ι + ∑ κ, distance P e D ι κ := by
  rw [T.order ι,sumDepth,listed_sum T.index.right]
  congr 1
  refine sum_congr rfl fun κ _ => ?_
  rw [depth_comm,Disjoint.depth,Record.label,Record.label,T.same_name,← curve_sub,curve_order]
  rfl

theorem center : w = b₀ 0 + 2*σ := by
  have hv := T.total 0
  rw [Fin.sum_univ_three,distance_self,T.distance_first (by decide : (1:Fin 3) ≠ 0),
    T.distance_first (by decide : (2:Fin 3) ≠ 0)] at hv
  omega

theorem side : w = b₀ 1 + σ + distance P e D 1 2 ∧ w = b₀ 2 + σ + distance P e D 1 2 := by
  have hv := T.total 1
  have hu := T.total 2
  rw [Fin.sum_univ_three,distance_self,distance_symm _ _ _ 1 0,
    T.distance_first (by decide : (1:Fin 3) ≠ 0)] at hv
  rw [Fin.sum_univ_three,distance_self,distance_symm _ _ _ 2 0,distance_symm _ _ _ 2 1,
    T.distance_first (by decide : (2:Fin 3) ≠ 0)] at hu
  omega

theorem error_bound (ι : Fin 3) : w < P.geo + (b₀ ι + σ) := by
  have := T.short 1 2
  have := T.next.bounded
  have := T.first.high
  have := T.center
  have := T.side
  fin_cases ι <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> omega

end TripleFrame

end StanleyM3.Three
end

-- === StanleyM3.Three.RemoveQuadratic ===
section
/-! Elimination of a paired quadratic from the second moments.
The determinant argument uses only multiplication and cancellation. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}


open Finset
variable {w : ℕ} {K : Type} [CommRing K] [IsDomain K] {U V W : K[X]}
variable {f g y d' : Trio K[X]}

theorem peel_factor (h₀ : X^j ∣ U) (hn : U.coeff j ≠ 0) (he : X^(j+n) ∣ U*V) :
    X^n ∣ V := by
  obtain ⟨T,rfl⟩ := h₀
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hn
  rw [pow_add,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at he
  have hc : Close n (T*V) (T*0) := by rw [Close,mul_zero,sub_zero];exact he
  simpa only [Close,sub_zero] using hc.cancel hn

theorem change_factor (h₀ : X^j ∣ U) (hn : U.coeff j ≠ 0) (he : X^n ∣ U*V)
    (hv : X^j ∣ W) : X^n ∣ W*V := by
  rcases le_or_gt n j with h|h
  · exact dvd_mul_of_dvd_left (mono_dvd hv h) _
  have hf := peel_factor (n := n-j) h₀ hn (by rwa [Nat.add_sub_of_le h.le])
  convert mul_dvd_mul hv hf using 1
  rw [← pow_add,Nat.add_sub_of_le h.le]

omit [IsDomain K] in
theorem Against.alternate (hf : Against (w+1) f y) (hg : Against (w+1) g y)
    (hF : X^n ∣ f 0) (hG : X^n ∣ g 0) :
    Against (n+(w+1)) (fun i => f 0*g i-g 0*f i) y := by
  simp only [Against,mul_sub,mul_left_comm _ (f 0),mul_left_comm _ (g 0),
    sum_sub_distrib,← mul_sum]
  rw [pow_add]
  exact dvd_sub (mul_dvd_mul hF hg) (mul_dvd_mul hG hf)

theorem eliminate_paired (hF : X^n ∣ f 0) (hF' : (f 0).coeff n ≠ 0)
    (hG : X^(n+1) ∣ g 0) (hf : Against (w+1) f (fun _ => 1))
    (hg : Against (w+1) g (fun _ => 1)) (hf' : Against (w+1) f y) (hg' : Against (w+1) g y)
    (hd : Against w f d') (hL : X^j ∣ y 1-y 2) (hL' : (y 1-y 2).coeff j ≠ 0)
    (hu : X^j ∣ d' 1-d' 2) : Against (w+1) g d' := by
  have hh := (hf.alternate hg hF (mono_dvd hG (by omega))).first
  have hh' := (hf'.alternate hg' hF (mono_dvd hG (by omega))).three
  have he : X^(n+(w+1)) ∣ (y 1-y 2)*(f 0*g 1-g 0*f 1) := by
    convert dvd_sub hh' (dvd_mul_of_dvd_right hh (y 2)) using 1
    ring
  have hv := change_factor hL hL' he hu
  have hw : X^(n+(w+1)) ∣ g 0 * (d' 0*f 0+d' 1*f 1+d' 2*f 2) := by
    rw [show n+(w+1) = n+1+w by omega,pow_add]
    exact mul_dvd_mul hG hd.three
  rw [Against,Fin.sum_univ_three]
  apply peel_factor hF hF'
  convert dvd_add (dvd_add hv (dvd_mul_of_dvd_right hh (d' 2))) hw using 1
  ring

end StanleyM3.Three
end

-- === StanleyM3.Three.PairedEquations ===
section
/-! Convert signed moment equations to three equations on the
aligned differences. The second factor is used at its left value. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {D : Deck 3 l h} {K : Type} [CommRing K] {f g : RTree → K[X]}

def pairedDiff (D : Deck 3 l h) (f : RTree → K[X]) (ι : Fin 3) :=
  f (D.left ι)-f (D.right ι)

def leftVals (D : Deck 3 l h) (f : RTree → K[X]) (ι : Fin 3) := f (D.left ι)

theorem paired_sum (D : Deck 3 l h) (f : RTree → K[X]) :
    ∑ i, pairedDiff D f i = bracket l h f := by
  rw [bracket,list_sum D.listL,list_sum D.listR,← sum_sub_distrib]
  rfl

theorem paired_unit (D : Deck 3 l h) (hf : X^n ∣ bracket l h f) :
    Against n (pairedDiff D f) (fun _ => 1) := by
  simpa only [Against,one_mul,paired_sum] using hf

theorem paired_equal (hg : ∀ i, g (D.left i) = g (D.right i)) :
    bracket l h (fun x => g x*f x) = ∑ i, leftVals D g i * pairedDiff D f i := by
  rw [← paired_sum D]
  apply sum_congr rfl
  intro i _
  rw [pairedDiff,pairedDiff,leftVals,hg,mul_sub]

theorem paired_moment {U : K[X]} (h₀ : X^n ∣ bracket l h g)
    (hf : ∀ i, X^d ∣ f (D.right i)-U)
    (hg : ∀ i, X^n ∣ X^d * pairedDiff D g i)
    (hh : X^n ∣ bracket l h (fun x => f x*g x)) :
    Against n (pairedDiff D f) (leftVals D g) := by
  have hu : X^n ∣ ∑ i, (f (D.right i)-U)*pairedDiff D g i := by
    apply dvd_sum
    intro i _
    obtain ⟨c,hc⟩ := hf i
    rw [hc,mul_right_comm]
    exact dvd_mul_of_dvd_left (hg i) _
  rw [← paired_sum D] at hh h₀
  have ht := dvd_sub (dvd_sub hh (dvd_mul_of_dvd_right h₀ U)) hu
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib] at ht
  unfold Against
  apply dvd_trans ht
  exact dvd_of_eq (sum_congr rfl fun i _ => by unfold leftVals pairedDiff;ring)

theorem paired_short {U : K[X]} (h₀ : X^n ∣ bracket l h g)
    (hf : ∀ i, X^d ∣ f (D.right i)-U)
    (hg : ∀ i, X^(n-d) ∣ pairedDiff D g i)
    (hh : X^n ∣ bracket l h (fun x => f x*g x)) :
    Against n (pairedDiff D f) (leftVals D g) := by
  refine paired_moment h₀ hf ?_ hh
  intro i
  exact dvd_trans (pow_dvd_pow _ (show n ≤ d+(n-d) by omega))
    (by rw [pow_add];exact mul_dvd_mul (dvd_refl _) (hg i))

end StanleyM3.Three
end

-- === StanleyM3.Three.PairTests ===
section
/-! Products with the base or with the previous mark are already
known for every generated column, prior to quadratic elimination. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}

open Finset

variable {Y L : RTree → Series}

abbrev SpanMarks (r a : ℕ) (l h : Multiset RTree) :=
  Generated (l+h) sourceQ (Icc r a) deriv

structure Tests (l h : Multiset RTree) (w z : ℕ) (Y : RTree → Series) : Prop where
  single : X^(w+1) ∣ bracket l h Y
  base : X^(w+1) ∣ bracket l h (fun x => sourceQ x*Y x)
  old : X^(w+1) ∣ bracket l h (fun x => deriv z x*Y x)

theorem OnCase.tests (V : OnCase q r z (Icc r a) x w G N δ)
    (hY : SpanMarks r a l h Y) : Tests l h w z Y := by
  induction hY with
  | base => exact ⟨V.force_base,V.force_square,V.force_single V.prev⟩
  | one =>
    refine ⟨by rw [constant_bracket q];exact dvd_zero _,?_,?_⟩
    · simpa using V.force_base
    simpa using V.force_slope V.prev
  | slope i hi =>
    refine ⟨V.force_slope hi,?_,V.force_old hi⟩
    simpa only [mul_comm] using V.force_single hi
  | scale c h ih =>
    refine ⟨?_,?_,?_⟩
    · rw [bracket_mul];exact dvd_mul_of_dvd_right ih.single _
    · simp only [mul_left_comm (sourceQ _) c,bracket_mul]
      exact dvd_mul_of_dvd_right ih.base _
    simp only [mul_left_comm (deriv z _) c,bracket_mul]
    exact dvd_mul_of_dvd_right ih.old _
  | add h h' ih ih' =>
    constructor <;> simp only [mul_add,Disjoint.bracket_add]
    · exact dvd_add ih.single ih'.single
    · exact dvd_add ih.base ih'.base
    exact dvd_add ih.old ih'.old
  | congr h he ih =>
    refine ⟨?_,?_,?_⟩
    · rw [← bracket_eq he];exact ih.single
    · exact (bracket_eq (fun x hx => congrArg (sourceQ x * ·) (he x hx))) ▸ ih.base
    exact (bracket_eq (fun x hx => congrArg (deriv z x * ·) (he x hx))) ▸ ih.old

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem path_linear :
    ∃ L, SpanMarks r a l h L ∧ ∀ x ∈ l+h, Close (P.d+e) (L x) (P.L x) := by
  apply T.next.affpath T.initial
  intro i hi
  rw [mem_Icc,T.newSize]
  omega

theorem paired_tests (hY : SpanMarks r a l h Y)
    (hclose : ∀ i, X^(w+1-P.geo) ∣ pairedDiff D Y i) :
    Against (w+1) (pairedDiff D sourceQ) (leftVals D Y) ∧
    Against (w+1) (pairedDiff D (deriv z)) (leftVals D Y) := by
  have hh := T.row.tests hY
  refine ⟨paired_short (U := sourceQ (D.left 0)) hh.single ?_ hclose hh.base,
    paired_short (U := deriv z (D.left 0)) hh.single ?_ hclose hh.old⟩
  · intro i
    exact (q.close_Q (T.index.right_all i) (T.index.left_all 0)).mono T.trail.geo_lt.le
  intro i
  rw [T.prev (T.index.left_all 0),T.prev (T.index.right_all i)]
  exact P.slope_agree T.trail (T.index.right_all i) (T.index.left_all 0)

end TripleFrame

end StanleyM3.Three
end

-- === StanleyM3.Three.PairModel ===
section
/-! When the correction agrees within pairs, each new slope is the
product of a paired value and the recovered path to the required order. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}

open Finset

variable {Y L : RTree → Series}

def localNames (P : Record q) (e : ℕ) (D : Deck 3 l h) (ι : Fin 3) :=
  curves P e D ι - P.defect e (D.left ι)

abbrev recover (P : Record q) (e : ℕ) (L : RTree → Series) :=
  ∀ x ∈ l+h, Close (P.d+e) (L x) (P.L x)

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

omit T in
theorem name_close (ι : Fin 3) : Close e (localNames P e D ι) (curves P e D ι) := by
  rw [Close,localNames,sub_right_comm,sub_self,zero_sub,dvd_neg,Record.defect]
  split
  · exact dvd_mul_left _ _
  exact dvd_zero _

theorem path_product (hsa : SameAt P e D.left D.right) (hc : recover P e L) (ι : Fin 3) :
    Close (P.d+e) (deriv r (D.left ι)) (localNames P e D ι * L (D.left ι)) ∧
    Close (P.d+e) (deriv r (D.right ι)) (localNames P e D ι * L (D.right ι)) := by
  have hd : P.defect e (D.right ι) = P.defect e (D.left ι) := by
    unfold Record.defect
    split
    · rename_i he;rw [hsa he]
    rfl
  have hl := T.index.left_all ι
  have hr := T.index.right_all ι
  rw [T.subsequent hl,T.subsequent hr,mul_comm (localNames _ _ _ ι) (L (D.left ι)),
    mul_comm (localNames _ _ _ ι) (L (D.right ι))]
  have hv := P.corrected_transfer hr T.room.outer
  rw [T.same_name,hd] at hv
  exact ⟨(P.corrected_transfer hl T.room.outer).trans ((hc _ hl).symm.mul_right _),
    hv.trans ((hc _ hr).symm.mul_right _)⟩

theorem path_center (hc : recover P e L) (ι : Fin 3) :
    Close (b₀ ι) (L (D.left ι)) (L (D.right ι)) ∧
      (L (D.left ι)-L (D.right ι)).coeff (b₀ ι) ≠ 0 := by
  have ht := T.old ι
  have := ht.high
  have hv := (hc _ (T.index.right_all ι)).sub (hc _ (T.index.left_all ι))
  refine ⟨Close.symm ((hv.mono (by omega)).dvd (ht.L_close T.trail)),?_⟩
  rw [← neg_sub,coeff_neg,neg_ne_zero,hv.coeff (by omega),ht.L_head T.trail]
  exact ht.hit

theorem path_criterion (hsa : SameAt P e D.left D.right) (hc : recover P e L) :
    Criterion P.d e w D.left D.right (localNames P e D) L (deriv r) := by
  obtain ⟨hin,hr⟩ := reach_congr T.injective T.short (name_close (P:=P) (e:=e) (D:=D))
  have hp := P.positive.trans P.geo_lt
  have hL (x) (hx : x ∈ l+h) := ((hc _ hx).coeff (by omega : 0<P.d+e)).trans (path_zero ..)
  refine ⟨by decide,hin,fun i j => by rw [hr];exact (T.short _ _).le,
    fun i => ⟨hL _ (T.index.left_all i),hL _ (T.index.right_all i)⟩,T.path_product hsa hc,
    fun i => ⟨b₀ i,by have := (T.old i).high;omega,by rw [hr];exact T.total i,
      T.path_center hc i⟩⟩

end TripleFrame

end StanleyM3.Three
end

-- === StanleyM3.Three.PairTester ===
section
/-! A column separating the other two pairs while its own
within-pair errors do not affect the tested moments. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}

open Finset

variable {Y L : RTree → Series}

def Tester (P : Record q) (e w r : ℕ) (D : Deck 3 l h) (Y : RTree → Series) : Prop :=
  SpanMarks r a l h Y ∧
  (∀ i, X^(w+1-P.geo) ∣ pairedDiff D Y i) ∧
  Close e (Y (D.left 2) - Y (D.left 1)) (deriv r (D.left 2)-deriv r (D.left 1))

def Critical (P : Record q) (e : ℕ) (b₀ : Fin 3 → ℕ) : Prop :=
  e=P.geo ∧ ∀ i, b₀ i=P.geo

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem test_contact (hY : Tester P e w r D Y) :
    let n := distance P e D 1 2
    Close n (Y (D.left 1)) (Y (D.left 2)) ∧
      (Y (D.left 1)-Y (D.left 2)).coeff n ≠ 0 := by
  have J := T.distance_jump (by decide : (1:Fin 3) ≠ 2)
  have hv := T.short 1 2
  have ht := hY.2.2
  exact ⟨Close.symm ((ht.mono hv.le).dvd (T.derivative_of_close J.left J.right hv.le J.close)),
    by rw [← neg_sub,coeff_neg,neg_ne_zero,ht.coeff hv,T.jump_deriv J];exact J.hit⟩

theorem test_paired (hs : SameAt P e D.left D.right) :
    ∃ Y, Tester P e w r D Y := by
  obtain ⟨L,hL,hc⟩ := T.path_linear
  let Z := localNames P e D 0
  refine ⟨fun x => deriv r x-Z*L x,
    (Generated.slope _ T.band.mem).sub (Generated.scale Z hL),?_,?_⟩
  · intro i
    have ht : Close σ (localNames P e D i) Z := by
      have hv := T.first.high
      exact ((name_close _).mono (by omega)).trans
        ((T.first.before _ (T.index.left_all 0) _ (T.index.left_all i)).trans
          ((name_close 0).symm.mono (by omega)))
    have hp := (T.path_center hc i).1
    obtain ⟨hl,hr⟩ := T.path_product hs hc i
    have hu := (hl.sub hr).sub (Close.refl _ (Z*(L (D.left i)-L (D.right i))))
    rw [← mul_sub,← sub_mul] at hu
    have := T.first.high
    have := (T.old i).high
    have := T.error_bound i
    unfold pairedDiff
    rw [sub_sub_sub_comm,← mul_sub]
    refine (hu.mono (by omega)).dvd (mono_dvd (n:=σ+b₀ i) ?_ (by omega))
    rw [pow_add];exact mul_dvd_mul ht hp
  have hv : Close e (L (D.left 2)) (L (D.left 1)) := by
    refine ((hc _ (T.index.left_all 2)).mono (by omega)).trans ?_
    exact ((P.current T.trail.prior (T.index.left_all 2) (T.index.left_all 1)).product.mono
      T.next.bounded).trans ((hc _ (T.index.left_all 1)).symm.mono (by omega))
  rw [sub_sub_sub_comm,Close,sub_right_comm,sub_self,zero_sub,dvd_neg]
  exact hv.mul_left Z

theorem critical_cancel (hc : Critical P e b₀) (i : Fin 3) :
    X^(P.geo+1) ∣ pairedDiff D (deriv r) i := by
  have J := T.old i
  have hs := T.same_name i
  have he := J.B_head T.trail T.room T.next.pos hs
  rw [T.next.corrected_zero T.room.outer J.left,ite_eq_left ⟨hc.1,hc.2 i⟩,sub_self,mul_zero] at he
  rw [pairedDiff,T.subsequent J.left,T.subsequent J.right,← hc.2 i]
  exact Close.symm (lift_dvd (J.B_close T.trail T.room hs) he)

theorem test_critical (hc : Critical P e b₀) (hw : w < 2*P.geo) :
    Tester P e w r D (deriv r) :=
  ⟨Generated.slope _ T.band.mem,fun i => mono_dvd (T.critical_cancel hc i) (by omega),Close.refl ..⟩

end TripleFrame

end StanleyM3.Three
end

-- === StanleyM3.Three.Dequad ===
section
/-! Remove all paired double-mark terms in the second moments.
The distinct-type case and the cancellation case use the same test. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}

open Finset

variable {Y : RTree → Series}

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem mixed_paired (hi : i ∈ Icc r a) (hj : j ∈ Icc r a) (ι : Fin 3) :
    Disjoint.mix i j (D.left ι) = Disjoint.mix i j (D.right ι) :=
  (T.on_mixed (T.index.left_all ι) (T.index.right_all ι) (T.index.paired ι) hi hj).symm

theorem old_contact (ι : Fin 3) :
    X^(b₀ ι) ∣ pairedDiff D (deriv z) ι ∧
      (pairedDiff D (deriv z) ι).coeff (b₀ ι) ≠ 0 := by
  have ht := T.old ι
  rw [pairedDiff,T.prev ht.left,T.prev ht.right,← neg_sub,dvd_neg,coeff_neg,neg_ne_zero]
  exact ⟨ht.close,ht.hit⟩

theorem remove_double (hY : Tester P e w r D Y) (hi : i ∈ Icc r a) (hj : j ∈ Icc r a) :
    X^(w+1) ∣ bracket l h (fun x => Disjoint.mix i j x * sourceQ x) := by
  have hm := (T.row.force_three hi hj).1
  rw [paired_equal (T.mixed_paired hi hj)] at hm ⊢
  have ht := T.distance_jump (by decide : (1 : Fin 3) ≠ 2)
  have hz := (T.old 0).bound T.trail
  obtain ⟨ha,hb⟩ := T.paired_tests hY.1 hY.2.1
  obtain ⟨h₀,h₁⟩ := T.old_contact 0
  obtain ⟨h₂,h₃⟩ := T.test_contact hY
  apply eliminate_paired h₀ h₁ _ (paired_unit D (T.row.force_slope T.band.prev))
    (paired_unit D T.row.force_base) hb ha hm h₂ h₃
  · exact (T.mixed_close ht.left ht.right hi hj (T.short 1 2).le ht.close).symm
  exact (q.close_Q (T.index.left_all 0) (T.index.right_all 0)).mono hz

theorem force_pair (hY : Tester P e w r D Y) (hi : i ∈ Icc r a) (hj : j ∈ Icc r a) :
    X^(w+1) ∣ bracket l h (fun x => deriv i x * deriv j x) :=
  (dvd_add_left (T.remove_double hY hi hj)).mp (T.row.force_double hi hj)

theorem dequad (hY : Tester P e w r D Y) :
    Joint l h (w+1) 3 sourceQ (Icc r a) deriv := by
  intro js hs n hn
  match js with
  | [] =>
    simp only [List.length_nil] at hn
    have : n ≤ 2 := by omega
    interval_cases n
    · simp [constant_bracket q]
    · simpa using T.row.force_base
    simpa only [sq,List.map_nil,List.prod_nil,one_mul] using T.row.force_square
  | [i] =>
    simp only [List.length_cons,List.length_nil] at hn
    have : n ≤ 1 := by omega
    interval_cases n
    · simpa using T.row.force_slope (hs i (by simp))
    simpa using T.row.force_single (hs i (by simp))
  | [i,j] =>
    simp only [List.length_cons,List.length_nil] at hn
    have hz : n=0 := by omega
    simpa [hz] using T.force_pair hY (hs i (by simp)) (hs j (by simp))
  | _ :: _ :: _ :: _ => simp only [List.length_cons] at hn;omega

theorem critical : Critical P e b₀ := by
  rcases T.choice with hc|hs
  · exact hc
  obtain ⟨L,hL,hc⟩ := T.path_linear
  obtain ⟨Y,hY⟩ := T.test_paired hs
  exact ((T.path_criterion hs hc).impossible T.index (T.dequad hY) hL
    (.slope _ T.band.mem)).elim

theorem crit_order : w = e+2*σ := by rw [T.center,T.critical.2,← T.critical.1]

theorem crit_distance (hne : ι ≠ κ) : distance P e D ι κ = σ := by
  have ht := T.side.1
  rw [T.critical.2,T.crit_order,← T.critical.1] at ht
  have h₀ : distance P e D 1 2 = σ := by omega
  have h₁ := T.distance_first (by decide : (1:Fin 3) ≠ 0)
  have h₂ := T.distance_first (by decide : (2:Fin 3) ≠ 0)
  have h₃ := distance_symm P e D
  fin_cases ι <;> fin_cases κ <;> simp_all only [Fin.zero_eta,Fin.reduceFinMk] <;> grind

end TripleFrame

end StanleyM3.Three
end

-- === StanleyM3.Three.CriticalHead ===
section
/-! The two earlier and later residues at a critical step. Their
first mixed moment fixes the sign of the three-factor coefficient. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)

def leadD (P : Record q) (D : Deck 3 l h) (i : Fin 3) :=
  P.γ (D.left i) - P.γ (D.right i)

def variation (P : Record q) (e : ℕ) (D : Deck 3 l h) (i : Fin 3) :=
  curves P e D i - curves P e D 0

def xi (P : Record q) (e σ : ℕ) (D : Deck 3 l h) (i : Fin 3) :=
  (variation P e D i).coeff σ

theorem variation_base (P : Record q) (e : ℕ) (D : Deck 3 l h) :
    variation P e D 0 = 0 := sub_self _

theorem xi_base (P : Record q) (e σ : ℕ) (D : Deck 3 l h) :
    xi P e σ D 0 = 0 := by rw [xi,variation_base,coeff_zero]

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem actual (i : Fin 3) : b₀ i=e := (T.critical.2 i).trans T.critical.1.symm

theorem D_lead (i : Fin 3) :
    (pairedDiff D (deriv z) i).coeff e = leadD P D i := by
  have hh := T.old i
  have he := hh.gamma_head T.trail (T.critical.2 i)
  rw [pairedDiff,T.prev hh.left,T.prev hh.right,← neg_sub,coeff_neg,← T.actual i,
    ← he,leadD,neg_sub]

theorem D_low (i : Fin 3) : X^e ∣ pairedDiff D (deriv z) i := by
  rw [← T.actual i];exact (T.old_contact i).1

theorem D_ne (i : Fin 3) : leadD P D i ≠ 0 := by
  rw [← T.D_lead i,← T.actual i];exact (T.old_contact i).2

theorem L_lead (i : Fin 3) : (pairedDiff D P.L i).coeff e = leadD P D i := by
  rw [pairedDiff,coeff_sub,Record.L,Record.L,T.critical.1,
    P.leading T.trail.prior (T.index.left_all _) (T.index.right_all _)]
  rfl

theorem D_total : ∑ i, leadD P D i=0 := by
  have h := X_pow_dvd_iff.mp (T.row.force_slope T.band.prev) e (by have := T.crit_order;omega)
  rw [← paired_sum D,finsetSum_coeff] at h
  simpa only [T.D_lead] using h

theorem L_common (hx : x ∈ l+h) (hy : y ∈ l+h) : Close e (P.L x) (P.L y) := by
  rw [T.critical.1]
  exact (P.current T.trail.prior hx hy).product

theorem S_low (i : Fin 3) : X^σ ∣ variation P e D i :=
  T.first.before _ (T.index.left_all 0) _ (T.index.left_all i)

theorem xi_ne (hi : ι ≠ 0) : xi P e σ D ι ≠ 0 := by
  have J := T.distance_jump (Ne.symm hi)
  rw [T.crit_distance (Ne.symm hi)] at J
  exact J.hit

theorem off_value (J : NewJump P e (D.left 0) (D.right ι) σ)
    (hF : HighCol.At (entries (Icc r a) (D.right ι)-entries (Icc r a) (D.left 0)) σ (p r*F)) :
    clearMarks F = xi P e σ D ι := by
  rw [Frame.difference q J.left J.right] at hF
  rw [T.first_read hF.coeff,T.jump_deriv J,T.same_name]
  rfl

theorem leading_value :
    read z G = leadD P D 0 * xi P e σ D 1 * xi P e σ D 2 := by
  obtain ⟨A,_,hA⟩ := T.off_term T.lower
  obtain ⟨B,_,hB⟩ := T.off_term T.upper
  obtain ⟨F,hF,hz,hc⟩ := T.on_term (T.old 0) (T.index.paired 0)
  have ht : h = D.right 1 ::ₘ D.right 2 ::ₘ D.right 0 ::ₘ 0 := by
    refine D.listR.symm.trans ?_
    rw [Fin.univ_val_map]
    change D.right 0 ::ₘ D.right 1 ::ₘ D.right 2 ::ₘ 0 = _
    rw [Multiset.cons_swap (D.right 0) (D.right 1),Multiset.cons_swap (D.right 0) (D.right 2)]
  have he := (array_three ht hA hB hc).coeff
  rw [T.actual,← T.crit_order,T.row.start.coeff] at he
  have hh : G = -(A*(B*F)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero r : p r ≠ 0))
    linear_combination -he
  have hd := T.D_lead 0
  rw [pairedDiff,T.prev (T.index.left_all _),T.prev (T.index.right_all _),
    ← neg_sub,coeff_neg,← T.actual 0,← hz] at hd
  rw [hh,read_neg,read_mul,read_mul,map_mul,hF.constant,T.off_value T.lower hA,
    T.off_value T.upper hB,← hd]
  ring

end TripleFrame
end StanleyM3.Three
end

-- === StanleyM3.Three.CriticalMoments ===
section
/-! Linear moments at the critical first step. In the short range
double marks are removed by the paired test. Outside it every double
mark already has a common value. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem lone_room (hz : read z (N 0) ≠ 0) : 4*k+e+s+1 ≤ a+2*σ := by
  have := Frame.on_lone T.row T.coeffs hz
  have := T.crit_order
  have := T.newSize
  have := T.oldSize
  have := T.room.outer
  have := T.initial
  omega

theorem shifted_short (hz : read z (N 0)=0) : w < 2*e := by
  have := (T.row.shifted_limit hz).2
  have := T.newSize
  have := T.oldSize
  have := T.room.outer
  have := T.initial
  have := q.narrow
  omega

theorem lone_common (hz : read z (N 0) ≠ 0) : a<2*r+σ := by
  have := T.lone_room hz
  have := T.newSize
  have := T.room.outer
  have := T.initial
  have := T.first.high
  have := T.next.bounded
  have := T.trail.geo_lt
  omega

theorem slope_pair (hi : i ∈ Icc r a) (hj : j ∈ Icc r a) :
    X^(w+1) ∣ bracket l h (fun x => deriv i x * deriv j x) := by
  by_cases hz : read z (N 0) = 0
  · exact T.force_pair (T.test_critical T.critical (by rw [← T.critical.1];exact T.shifted_short hz))
      hi hj
  have hm := T.lone_common hz
  have hn := T.first.high
  have hs := T.first.pos
  have hw := mem_Icc.mp hi
  have hv := mem_Icc.mp hj
  have hc (y) (hy : y ∈ l+h) : Disjoint.mix i j y = Disjoint.mix i j (D.left 0) :=
    T.mixed_equal (T.index.left_all 0) hy hi hj (by omega : σ≤e)
      (T.first.before _ (T.index.left_all 0) _ hy) (by omega)
  refine (dvd_add_left ?_).mp (T.row.force_double hi hj)
  rw [bracket_eq (g := fun y => Disjoint.mix i j (D.left 0)*sourceQ y)
    (fun y hy => by rw [hc y hy]),bracket_mul]
  exact dvd_mul_of_dvd_right T.row.force_base _

theorem moments : Joint l h (w+1) 3 sourceQ (Icc r a) deriv := by
  intro js hs n hn
  match js with
  | [] =>
    simp only [List.length_nil] at hn
    have : n ≤ 2 := by omega
    interval_cases n
    · simp [constant_bracket q]
    · simpa using T.row.force_base
    simpa only [sq,List.map_nil,List.prod_nil,one_mul] using T.row.force_square
  | [i] =>
    simp only [List.length_cons,List.length_nil] at hn
    have : n ≤ 1 := by omega
    interval_cases n
    · simpa using T.row.force_slope (hs i (by simp))
    simpa using T.row.force_single (hs i (by simp))
  | [i,j] =>
    simp only [List.length_cons,List.length_nil] at hn
    have hz : n=0 := by omega
    simpa [hz] using T.slope_pair (hs i (by simp)) (hs j (by simp))
  | _ :: _ :: _ :: _ => simp only [List.length_cons] at hn;omega

theorem square {Y : RTree → Series} (hY : SpanMarks r a l h Y) :
    X^(w+1) ∣ bracket l h (fun x => (Y x)^2) :=
  T.moments.power hY (by decide : 2<3)

theorem joint {Y V : RTree → Series} (hY : SpanMarks r a l h Y) (hV : SpanMarks r a l h V) :
    X^(w+1) ∣ bracket l h (fun x => Y x * V x) := by
  have ht := T.moments.moment.list [Y,V] (by simp [hY,hV]) (by decide : 2<3)
  exact Ideal.mem_span_singleton.mp (by simpa using ht)

theorem earlier_agree (hx : x ∈ l+h) (hy : y ∈ l+h) : Close e (deriv z x) (deriv z y) := by
  rw [T.prev hx,T.prev hy,T.critical.1]
  exact P.slope_agree T.trail hx hy

theorem head_change (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (deriv z x-deriv z y).coeff e = P.γ x-P.γ y := by
  rw [T.prev hx,T.prev hy,T.critical.1,
    (P.slope_difference T.trail hx hy).coeff P.geo_lt,Record.L,Record.L,coeff_sub,
    P.leading T.trail.prior hx hy]

theorem leading_B (i : Fin 3) :
    Close σ (deriv r (D.left i)) (deriv r (D.left 0)) ∧
    (deriv r (D.left i)-deriv r (D.left 0)).coeff σ = xi P e σ D i := by
  have hu := T.first.high
  have hl := T.index.left_all
  refine ⟨T.derivative_of_close (hl 0) (hl i) (by omega : σ≤e) (T.first.before _ (hl 0) _ (hl i)),?_⟩
  rw [T.subsequent (hl i),T.subsequent (hl 0),
    (B_difference T.trail T.room T.next.bounded (hl 0) (hl i)).coeff (by omega : σ < e),
    left_edge _ _ (T.first.before _ (hl 0) _ (hl i)),Record.L,path_zero,one_mul]
  rfl

end TripleFrame

theorem coeff_cross {K : Type} [CommRing K] {f g : K[X]} (hf : X^i ∣ f) (hg : X^j ∣ g) :
    (f*g).coeff (i+j) = f.coeff i*g.coeff j := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨g,rfl⟩ := hg
  rw [mul_mul_mul_comm,← pow_add,coeff_X_pow_mul',coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_left le_rfl,ite_eq_left le_rfl,ite_eq_left le_rfl,Nat.sub_self,Nat.sub_self,
    Nat.sub_self,Obstruction.mul_0]

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem orthogonal : ∑ i, xi P e σ D i * leadD P D i = 0 := by
  have ht := T.crit_order
  have hs := T.first.high
  have he : σ+e+1 ≤ w+1 := by omega
  have h₁ := (paired_unit D (T.row.force_slope T.band.prev)).short he
  have h₂ := paired_short (D:=D) (U:=deriv z (D.left 0))
    (mono_dvd (T.row.force_slope T.band.mem) he)
    (fun i => T.earlier_agree (T.index.right_all i) (T.index.left_all 0))
    (fun i => mono_dvd (T.critical_cancel T.critical i) (by rw [← T.critical.1];omega))
    (mono_dvd (T.row.force_old T.band.mem) he)
  have hh := X_pow_dvd_iff.mp (h₂.minus (h₁.constant (deriv r (D.left 0)))) (σ+e) (by omega)
  rw [finsetSum_coeff] at hh
  have hm (i) := coeff_cross (T.leading_B i).1 (T.D_low i)
  simpa only [leftVals,hm,fun i => (T.leading_B i).2,T.D_lead] using hh

theorem second_value : ∑ i, (xi P e σ D i)^2 * leadD P D i = read z G := by
  have he := T.orthogonal
  have hh := T.D_total
  rw [Fin.sum_univ_three,xi_base] at he
  rw [Fin.sum_univ_three] at hh
  rw [Fin.sum_univ_three,xi_base,T.leading_value]
  linear_combination (xi P e σ D 1 + xi P e σ D 2) * he -
    (xi P e σ D 1 * xi P e σ D 2) * hh

theorem old_square (hw : 2*e ≤ w) :
    bracket l h (fun x => P.γ x ^ 2) = 0 := by
  let x := D.left 0
  have hx := T.index.left_all 0
  let f y := deriv z y-deriv z x
  have hf : SpanMarks r a l h f := (Generated.slope _ T.band.prev).sub (Generated.const _)
  have he (y) (hy : y ∈ l+h) :
      (f y ^ 2).coeff (e+e) = (P.γ y-P.γ x)^2 := by
    rw [sq,coeff_cross (T.earlier_agree hy hx) (T.earlier_agree hy hx),
      T.head_change hy hx,sq]
  have ht := X_pow_dvd_iff.mp (T.square hf) (e+e) (by omega)
  rw [bracket_coeff,bracket_eq he] at ht
  have hu := T.D_total
  rw [← paired_sum D] at ht ⊢
  simp only [pairedDiff] at ht ⊢
  have hh (i) : (P.γ (D.left i)-P.γ x)^2-(P.γ (D.right i)-P.γ x)^2 =
      P.γ (D.left i)^2-P.γ (D.right i)^2 - (2*P.γ x)*leadD P D i := by unfold leadD;ring
  simpa only [hh,sum_sub_distrib,← mul_sum,hu,mul_zero,sub_zero] using ht

end TripleFrame

end StanleyM3.Three
end

-- === StanleyM3.Three.CenterSquare ===
section
/-! A centered square supplies the critical sign directly. In the
mixed and last terms the path factor may be replaced by its common
pref. The variation of its first square term is retained. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {L : RTree → Series} {U V W R₀ b₁ : Series}

theorem x_order {K : Type} [CommRing K] {A B : K[X]} (h : X^i ∣ A) (g : X^j ∣ B) :
    X^(i+j) ∣ A*B := by rw [pow_add];exact mul_dvd_mul h g

theorem at_head {K : Type} [CommRing K] {A : K[X]} {c : K} (h : X^i ∣ A)
    (hc : A.coeff i = c) : Close (i+1) A (C c*X^i) :=
  (Close.of_dvd h (dvd_mul_left _ _)).inc (by rw [hc,coeff_C_mul_X_pow,ite_eq_left rfl])

theorem pair_square (hu : Close e U V) (hs : X^σ ∣ W) (hd : X^e ∣ R₀) (he : σ<e) :
    Close (e+2*σ+1) ((U*(W-R₀))^2)
      (U^2*W^2 + V^2*(R₀^2-2*R₀*W)) := by
  rw [Close,show (U*(W-R₀))^2 - (U^2*W^2 + V^2*(R₀^2-2*R₀*W)) =
    (U^2-V^2)*(R₀^2-2*R₀*W) by ring]
  have hh : X^(e+σ) ∣ R₀^2-2*R₀*W := by
    rw [sq]
    exact dvd_sub (x_order hd (mono_dvd hd he.le)) (x_order (dvd_mul_of_dvd_right hd _) hs)
  exact mono_dvd (x_order (hu.pow 2) hh) (by omega)

theorem square_accuracy (hh : Close d U V) (hd : X^i ∣ V) (hi : i ≤ d) :
    Close (d+i) (U^2) (V^2) := by
  have hu := (hh.mono hi).dvd hd
  rw [Close,sq_sub_sq,mul_comm]
  exact x_order hh (dvd_add hu hd)

def centeredB (P : Record q) (e r : ℕ) (D : Deck 3 l h) (L : RTree → Series) (x : RTree) :=
  deriv r x - curves P e D 0 * L x

def pathSquare (P : Record q) (e : ℕ) (D : Deck 3 l h) (i : Fin 3) (x : RTree) :=
  (P.L x)^2 * (variation P e D i)^2 +
    (P.L (D.left 0))^2 * ((X^e*C (P.γ x))^2-2*(X^e*C (P.γ x))*variation P e D i)

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem centered_approx (hc : recover P e L) (hx : x ∈ l+h) (i : Fin 3)
    (hi : P.corrected e x = curves P e D i) :
    Close (P.d+e) (centeredB P e r D L x)
      (P.L x * (variation P e D i-X^e*C (P.γ x))) := by
  rw [centeredB,T.subsequent hx]
  have he := (P.corrected_transfer hx T.room.outer).sub ((hc _ hx).mul_left (curves P e D 0))
  rw [hi,Record.defect,ite_eq_left T.critical.1] at he
  convert he using 1
  unfold variation
  ring

theorem square_change (hc : recover P e L) (hx : x ∈ l+h) (i : Fin 3)
    (hi : P.corrected e x = curves P e D i) :
    Close (w+1) (centeredB P e r D L x ^ 2) (pathSquare P e D i x) := by
  have ht := T.crit_order
  have hs := T.first.high
  have he := T.next.bounded
  have hd := P.geo_lt
  have hp := T.S_low i
  have hu := T.centered_approx hc hx i hi
  refine (square_accuracy hu (dvd_mul_of_dvd_right
    (dvd_sub hp (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : σ ≤ e)) _)) _) (by omega)).mono
    (show w+1 ≤ _ by omega) |>.trans ?_
  rw [ht]
  exact pair_square (T.L_common hx (T.index.left_all 0)) hp (dvd_mul_right _ _) (by omega)

theorem square_test :
    X^(w+1) ∣ ∑ i, (pathSquare P e D i (D.left i)-pathSquare P e D i (D.right i)) := by
  obtain ⟨L,hL,hc⟩ := T.path_linear
  have hu := T.square (show SpanMarks r a l h (centeredB P e r D L) from
    (Generated.slope _ T.band.mem).sub (Generated.scale _ hL))
  rw [← paired_sum D] at hu
  refine Close.dvd (Close.sum univ ?_) hu
  intro i _
  exact ((T.square_change hc (T.index.left_all i) i rfl).sub
    (T.square_change hc (T.index.right_all i) i (T.same_name i))).symm

end TripleFrame

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem head_square (i : Fin 3) :
    Close (w+1)
      ((variation P e D i)^2 * ((P.L (D.left i))^2-(P.L (D.right i))^2))
      (C (2 * ((xi P e σ D i)^2 * leadD P D i)) * X^w) := by
  have hl := T.L_common (T.index.left_all i) (T.index.right_all i)
  have hs := T.S_low i
  have ht := x_order hs hs
  rw [← sq] at ht
  have hw : w=σ+σ+e := by have := T.crit_order;omega
  rw [hw]
  apply at_head (x_order ht (hl.pow 2))
  have hd := T.L_lead i
  rw [pairedDiff,coeff_sub] at hd
  rw [coeff_cross ht (hl.pow 2),coeff_sub,
    pow_edge hl (path_zero ..) (path_zero ..),hd,show (variation P e D i)^2 =
      variation P e D i*variation P e D i from sq _,coeff_cross hs hs,xi]
  push_cast
  ring

theorem square_front :
    Close (w+1) (∑ i, (variation P e D i)^2 *
      ((P.L (D.left i))^2-(P.L (D.right i))^2)) (C (2*read z G)*X^w) := by
  have hh := Close.sum univ (fun i _ => T.head_square i)
  rw [← sum_mul,← map_sum,← mul_sum,T.second_value] at hh
  exact hh

theorem square_back :
    X^(w+1) ∣ ∑ i, ((X^e*C (P.γ (D.left i)))^2-(X^e*C (P.γ (D.right i)))^2) := by
  by_cases he : 2*e≤w
  · have hh := T.old_square he
    rw [← paired_sum D] at hh
    simp only [mul_pow,← mul_sub,← mul_sum,← map_pow,← map_sub,← map_sum]
    unfold pairedDiff at hh
    rw [hh,map_zero,mul_zero];exact dvd_zero _
  apply dvd_sum
  intro i _
  apply dvd_sub <;> rw [mul_pow,← pow_mul] <;>
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

end TripleFrame

end StanleyM3.Three
end

-- === StanleyM3.Three.Plus ===
section
/-! The sign identity and the strict bound 2σ < e. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)

def plusSum (P : Record q) (e : ℕ) (D : Deck 3 l h) :=
  ∑ i, C (leadD P D i) * variation P e D i

theorem cancel_x {K : Type} [CommRing K] [IsDomain K] {F : K[X]}
    (he : X^(n+i) ∣ X^n * F) : X^i ∣ F := by
  rw [pow_add] at he
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp he

theorem split_square (P : Record q) (e : ℕ) (D : Deck 3 l h) (i : Fin 3) :
    pathSquare P e D i (D.left i)-pathSquare P e D i (D.right i) =
      (variation P e D i)^2 * ((P.L (D.left i))^2-(P.L (D.right i))^2) +
        (P.L (D.left 0))^2 *
          ((X^e*C (P.γ (D.left i)))^2-(X^e*C (P.γ (D.right i)))^2) -
        (2*X^e*(P.L (D.left 0))^2) * (C (leadD P D i) * variation P e D i) := by
  rw [pathSquare,pathSquare,leadD,map_sub]
  ring

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem plus_centered : Close (w+1) (C (2*read z G)*X^w)
    ((2*X^e*(P.L (D.left 0))^2) * plusSum P e D) := by
  have hh := T.square_test
  simp_rw [split_square] at hh
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,add_sub_right_comm] at hh
  exact T.square_front.symm.trans ((dvd_add_left
    (dvd_mul_of_dvd_right T.square_back _)).mp hh)

theorem plus_weighted :
    Close (2*σ+1) (C (read z G) * X^(2*σ)) ((P.L (D.left 0))^2*plusSum P e D) := by
  have hh := T.plus_centered
  rw [T.crit_order,Close,map_mul,map_ofNat,pow_add _ e,
    show ∀ A B L : Series, (2*A)*(X^e * B) - 2*X^e*L*plusSum P e D =
      2*(X^e*(A*B - L*plusSum P e D)) by intros;ring,add_assoc] at hh
  exact cancel_x (cancel_two hh)

theorem plus : Close (2*σ+1) (plusSum P e D) (C (read z G)*X^(2*σ)) := by
  let F := (P.L (D.left 0))^2
  have he : F.coeff 0 = 1 := by unfold F;rw [sq,Obstruction.mul_0,Record.L,path_zero];simp
  have hh : Close 1 1 F := Close.of_coeff fun i hi => by rw [show i=0 by omega,he];simp
  have hi := hh.times (dvd_mul_left (X^(2*σ)) (C (read z G)))
  rw [one_mul,add_comm 1] at hi
  exact (T.plus_weighted.symm.trans hi).cancel (he.trans_ne one_ne_zero)

theorem plus_low : X^(2*σ) ∣ plusSum P e D :=
  (T.plus.mono (Nat.le_succ _)).dvd (dvd_mul_left _ _)

theorem plus_coeff : (plusSum P e D).coeff (2*σ) = read z G := by
  rw [T.plus.coeff (Nat.lt_succ_self _),coeff_C_mul_X_pow,ite_eq_left rfl]

theorem variation_degree (i : Fin 3) : (variation P e D i).natDegree < e := by
  have hx := T.index.left_all
  have he (i) : (geom (P.new e (D.left i)).P).natDegree < e :=
    (geom_P_degree _).trans_eq
      ((T.next.actual (by have := T.room.outer;omega) (hx i)).upper_order T.next.pos)
  rw [variation,curves,names,names,T.next.corrected_difference T.trail T.room.outer (hx i) (hx 0)]
  exact (natDegree_sub_le ..).trans_lt (max_lt (he i) (he 0))

theorem short_new : 2*σ<e := by
  have he : (plusSum P e D).natDegree ≤ e-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_le ..).trans (by have := T.variation_degree i;omega)
  have hh := le_natDegree_of_ne_zero (T.plus_coeff.trans_ne T.row.ne)
  have := T.next.pos
  omega

theorem short_weight : w < 2*e := by have := T.short_new;have := T.crit_order;omega

end TripleFrame
end StanleyM3.Three
end

-- === StanleyM3.Three.OldWeights ===
section
/-! Every earlier column common below e annihilates the centered
variations at full precision, after multiplication by the common
path unit. Use this for both the slope and the path itself. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {L : RTree → Series}

theorem weaken_against {K : Type} [CommRing K] {F G W : Trio K[X]}
    (hh : Against n W F) (hw : ∀ i, X^e ∣ W i) (he : n≤e+d) (hc : ∀ i, Close d (G i) (F i)) :
    Against n W G := by
  apply Close.dvd (G := ∑ i, F i * W i) _ hh
  apply Close.sum
  intro i _
  exact ((hc i).times (hw i)).mono (by omega)

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem against_B (hL : SpanMarks r a l h L)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, Close e (L x) (L y)) :
    Against (w+1) (pairedDiff D L) (variation P e D) := by
  have hv := T.short_weight
  have hB : SpanMarks r a l h (deriv r) := Generated.slope _ T.band.mem
  have he := T.critical.1
  have ht := paired_short (D:=D) (U := L (D.left 0)) (T.row.force_slope T.band.mem)
    (fun i => hc _ (T.index.right_all i) _ (T.index.left_all 0))
    (fun i => mono_dvd (T.critical_cancel T.critical i) (by omega)) (T.joint hL hB)
  have hp := paired_unit D (T.row.tests hL).single
  have hu (i) : X^e ∣ pairedDiff D L i := hc _ (T.index.left_all i) _ (T.index.right_all i)
  have hh : Against (w+1) (pairedDiff D L)
      (fun i => P.L (D.left 0)*variation P e D i) := by
    apply weaken_against (d:=e) (ht.minus (hp.constant (deriv r (D.left 0)))) hu (by omega)
    intro i
    rw [leftVals,T.subsequent (T.index.left_all i),T.subsequent (T.index.left_all 0)]
    exact (B_difference T.trail T.room T.next.bounded
      (T.index.left_all 0) (T.index.left_all i)).symm
  exact Against.unscale ((path_zero ..).trans_ne one_ne_zero) hh

theorem against_E : Against (w+1) (pairedDiff D (deriv z)) (variation P e D) :=
  T.against_B (.slope _ T.band.prev) (fun _ hx _ hy => T.earlier_agree hx hy)

theorem against_L : Against (w+1) (pairedDiff D P.L) (variation P e D) := by
  obtain ⟨L,hL,hc⟩ := T.path_linear
  have hh (x) (hx : x ∈ l+h) := (hc _ hx).mono (Nat.le_add_left e P.d)
  have hu := T.against_B hL (fun _ hx _ hy =>
    ((hh _ hx).trans (T.L_common hx hy)).trans (hh _ hy).symm)
  have he : w+1 ≤ P.d+e := by
    have := T.short_weight;have := T.next.bounded;have := P.geo_lt;omega
  refine Close.dvd (G := ∑ i, variation P e D i * pairedDiff D L i) ?_ hu
  exact Close.sum _ (fun i _ => (((hc _ (T.index.left_all i)).sub (hc _ (T.index.right_all i))).symm.mono he).mul_left _)

theorem path_constant : ∃ C : Series, C.coeff 0 = 1 ∧
    ∀ x ∈ l+h, P.L x = C*P.Rseg x := by
  refine ⟨pathProd (D.left 0) (P.b-P.d),path_zero ..,fun x hx => ?_⟩
  rw [Record.L,P.current_path hx,pathProd,Path.product,
    Record.initial_route T.initial hx (T.index.left_all 0)]
  rfl

theorem against_R : Against (w+1) (pairedDiff D P.Rseg) (variation P e D) := by
  obtain ⟨C,hC,hL⟩ := T.path_constant
  refine Against.unscale (hC.trans_ne one_ne_zero) ?_
  have he : pairedDiff D P.L = (fun i => C * pairedDiff D P.Rseg i) := by
    funext i;rw [pairedDiff,pairedDiff,hL _ (T.index.left_all _),hL _ (T.index.right_all _),mul_sub]
  have hh := T.against_L
  rw [he,Against] at hh
  simpa only [Against,mul_left_comm _ C,mul_assoc,← mul_sum] using hh

end TripleFrame
end StanleyM3.Three
end

-- === StanleyM3.Three.OldDegree ===
section
/-! Two annihilating rows determine the first non-proportional
coefficient of the path increments. Equal orders at t = 1 then
force one more coefficient of space in the old segment. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {H : Series}

theorem peel_order {K : Type} [CommRing K] [IsDomain K] {F G : K[X]}
    (hF : X^i ∣ F) (hf : F.coeff i ≠ 0) (h : X^(i+n) ∣ F*G) :
    X^n ∣ G := by
  obtain ⟨A,hA⟩ := hF
  rw [hA,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hf
  rw [hA,mul_assoc] at h
  have hc : Close n (A*G) (A*0) := by rw [Close,mul_zero,sub_zero]; exact cancel_x h
  simpa [Close] using hc.cancel hf

theorem extra_degree {K : Type} [CommRing K] {F : K[X]}
    (hv : X^n ∣ F) (hn : F.coeff n ≠ 0) (he : F.eval 1 = 0) : n < F.natDegree := by
  by_contra! hd
  have hc : F = C (F.coeff n)*X^n := by
    ext i : 2
    rw [coeff_C_mul_X_pow]
    rcases lt_trichotomy i n with hi|rfl|hi
    · rw [ite_eq_right hi.ne,X_pow_dvd_iff.mp hv _ hi]
    · rw [ite_eq_left rfl]
    rw [ite_eq_right hi.ne',coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]
  exact hn (by simpa using (show eval 1 (C (F.coeff n)*X^n)=0 from
    (congrArg (eval 1) hc).symm.trans he))

def oldMinor (P : Record q) (D : Deck 3 l h) :=
  C (leadD P D 2) * pairedDiff D P.Rseg 1 - C (leadD P D 1)*pairedDiff D P.Rseg 2

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem R_head (i : Fin 3) :
    X^e ∣ pairedDiff D P.Rseg i ∧ (pairedDiff D P.Rseg i).coeff e = leadD P D i := by
  have ht := T.old i
  have hh := ht.R_head T.trail
  have hc := ht.R_close T.trail
  rw [T.actual] at hc hh
  refine ⟨hc.symm,?_⟩
  rw [pairedDiff,← neg_sub,coeff_neg,hh,← T.D_lead i,pairedDiff,T.prev ht.left,T.prev ht.right,
    ← coeff_neg,neg_sub]

theorem R_minor :
    Close (w+1) (variation P e D 1 * oldMinor P D) (-(plusSum P e D * pairedDiff D P.Rseg 2)) := by
  have hh := dvd_mul_of_dvd_right T.against_R.three (C (leadD P D 2))
  rw [variation_base,zero_mul,zero_add] at hh
  rw [Close,oldMinor,plusSum,Fin.sum_univ_three,variation_base,mul_zero,zero_add]
  convert hh using 1
  ring

theorem R_contact : X^(e+σ) ∣ oldMinor P D ∧ (oldMinor P D).coeff (e+σ) ≠ 0 := by
  have he : σ+(e+σ)=w := by have := T.crit_order;omega
  have h₁ := T.xi_ne (by decide : (1:Fin 3) ≠ 0)
  have h₂ := T.R_head 2
  have h₃ := x_order T.plus_low h₂.1
  have ho : 2*σ+e = w := by omega
  rw [ho] at h₃
  have hf : X^(e+σ) ∣ oldMinor P D :=
    peel_order (T.S_low 1) h₁ (by rw [he];exact (T.R_minor.mono (Nat.le_succ _)).dvd (dvd_neg.mpr h₃))
  have hv := T.R_minor.coeff (Nat.lt_succ_self _)
  rw [show w = _ from he.symm,coeff_cross (T.S_low _) hf,coeff_neg,
    show σ+(e+σ)=2*σ+e by omega,coeff_cross T.plus_low h₂.1,T.plus_coeff,h₂.2] at hv
  refine ⟨hf,fun h => ?_⟩
  rw [h,mul_zero] at hv
  exact neg_ne_zero.mpr (mul_ne_zero T.row.ne (T.D_ne 2)) hv.symm

theorem depth_room : e+σ+2 ≤ P.d := by
  have hz (i) : (pairedDiff D P.Rseg i).eval 1=0 :=
    Conv.eval_equal ((P.order (T.index.left_all i)).trans (P.order (T.index.right_all i)).symm)
  have hd (i) : (pairedDiff D P.Rseg i).natDegree < P.d :=
    (natDegree_sub_le ..).trans_lt (max_lt
      ((geom_P_degree _).trans_eq (P.order (T.index.left_all i)))
      ((geom_P_degree _).trans_eq (P.order (T.index.right_all i))))
  have hu : (oldMinor P D).natDegree < P.d :=
    (natDegree_sub_le ..).trans_lt (max_lt
      ((natDegree_C_mul_le ..).trans_lt (hd 1)) ((natDegree_C_mul_le ..).trans_lt (hd 2)))
  have ht : (oldMinor P D).eval 1=0 := by
    rw [oldMinor,eval_sub,eval_mul,eval_mul,hz,hz,mul_zero,mul_zero,sub_zero]
  have := extra_degree T.R_contact.1 T.R_contact.2 ht
  omega

end TripleFrame
end StanleyM3.Three
end

-- === StanleyM3.Three.Negative ===
section
/-! The earlier slope gives the negative of the critical coefficient.
The sign follows by a two-column elimination, without division by a
residue or a power-series change of basis. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)

def eSum (P : Record q) (e z σ : ℕ) (D : Deck 3 l h) :=
  ∑ i, C (xi P e σ D i) * pairedDiff D (deriv z) i

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem ortho_two :
    C (xi P e σ D 1) * C (leadD P D 1) +
    C (xi P e σ D 2) * C (leadD P D 2) = (0 : Series) := by
  have ht := T.orthogonal
  rw [Fin.sum_univ_three,xi_base,zero_mul,zero_add] at ht
  rw [← map_mul,← map_mul,← map_add,ht,map_zero]

theorem E_minor :
    Close (w+1) (variation P e D 1 * (C (leadD P D 2) * eSum P e z σ D))
      (-(C (xi P e σ D 1) * (plusSum P e D * pairedDiff D (deriv z) 2))) := by
  have hh := dvd_mul_of_dvd_right T.against_E.three (C (leadD P D 2) * C (xi P e σ D 1))
  rw [variation_base,zero_mul,zero_add] at hh
  rw [Close,eSum,plusSum,Fin.sum_univ_three,Fin.sum_univ_three,xi_base,map_zero,
    zero_mul,zero_add,variation_base,mul_zero,zero_add]
  refine hh.trans (dvd_of_eq ?_)
  linear_combination -(variation P e D 1 * pairedDiff D (deriv z) 2) * T.ortho_two

theorem E_minor_low : X^(e+σ) ∣ C (leadD P D 2) * eSum P e z σ D := by
  apply peel_order (T.S_low 1) (T.xi_ne (by decide : (1:Fin 3) ≠ 0))
  have hh := T.crit_order
  rw [show σ+(e+σ)=w by omega]
  apply (T.E_minor.mono (Nat.le_succ _)).dvd
  rw [dvd_neg]
  apply dvd_mul_of_dvd_right
  rw [show w=2*σ+e by omega]
  exact x_order T.plus_low (T.D_low 2)

theorem negative : (eSum P e z σ D).coeff (e+σ) = -read z G := by
  have he := T.E_minor.coeff (Nat.lt_succ_self _)
  have ht := T.crit_order
  rw [show w=σ+(e+σ) by omega,coeff_cross (T.S_low _) T.E_minor_low,
    coeff_C_mul,coeff_neg,coeff_C_mul,show σ+(e+σ)=2*σ+e by omega,
    coeff_cross T.plus_low (T.D_low _),T.plus_coeff,T.D_lead] at he
  apply mul_left_cancel₀ (T.D_ne 2)
  apply mul_left_cancel₀ (T.xi_ne (by decide : (1:Fin 3) ≠ 0))
  change xi P e σ D 1 * _ = _ at he
  rw [he]
  ring

end TripleFrame

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem mixed_change (hi : i ∈ Icc r a) (ha : σ+r+i = a) (k : Fin 3) :
    Disjoint.mix r i (D.left k) = Disjoint.mix r i (D.left 0) +
      C (if i=r then (2:ℚ[X]) else 1)*(X^σ * C (xi P e σ D k)) := by
  have hl := T.index.left_all
  have hs := T.first.high
  have hm := T.mixed_close (hl 0) (hl k) T.band.mem hi (by omega : σ ≤ e)
    (T.first.before _ (hl 0) _ (hl k))
  have hx := q.maximal _ (hl 0)
  have hy := q.maximal _ (hl k)
  have hv := mem_Icc.mp hi
  have hn := T.band.big
  let b : ℚ[X] := if i=r then 2 else 1
  have he : (Disjoint.mix r i (D.left k)-Disjoint.mix r i (D.left 0)).coeff σ =
      b * xi P e σ D k := by
    rw [mix_edge hx hy (by omega) (by omega) T.first.pos ha hm,(T.leading_B k).2]
    unfold b
    rcases hv.1.eq_or_lt with rfl|ht
    · rw [ite_eq_left rfl,(T.leading_B k).2,two_mul]
    rw [ite_eq_right ht.ne',X_pow_dvd_iff.mp (T.middle_all (hl 0) (hl k) ht hv.2) _ (by omega),
      zero_add,one_mul]
  have hd : (Disjoint.mix r i (D.left k)-Disjoint.mix r i (D.left 0)).natDegree < σ+1 :=
    (natDegree_sub_le ..).trans_lt (max_lt ((mix_bound hy _ _).trans_lt (by omega))
      ((mix_bound hx _ _).trans_lt (by omega)))
  have hh := (at_head hm he).full hd ((natDegree_C_mul_X_pow_le ..).trans_lt (Nat.lt_succ_self _))
  rw [map_mul,mul_right_comm] at hh
  rw [show Disjoint.mix r i (D.left k) = _ from sub_eq_iff_eq_add.mp hh]
  ring

theorem mixed_test (hi : i ∈ Icc r a) (ha : σ+r+i=a) :
    (bracket l h (fun x => Disjoint.mix r i x * deriv z x)).coeff w =
      (if i=r then (2:ℚ[X]) else 1) * (-read z G) := by
  let H := C (if i=r then (2:ℚ[X]) else 1)
  have he : bracket l h (fun x => Disjoint.mix r i x * deriv z x) =
      Disjoint.mix r i (D.left 0)*bracket l h (deriv z) + H*(X^σ*eSum P e z σ D) := by
    rw [paired_equal (T.mixed_paired T.band.mem hi),← paired_sum D,eSum,mul_sum,mul_sum,mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [leftVals,T.mixed_change hi ha k];unfold H;ring
  rw [he,coeff_add,X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (T.row.force_slope T.band.prev)
    (Disjoint.mix r i (D.left 0))) w (by omega),zero_add]
  unfold H
  rw [coeff_C_mul,show w=e+σ+σ by have := T.crit_order;omega,coeff_X_pow_mul,T.negative]

theorem no_shift : read z (N 0) ≠ 0 := by
  intro hz
  have hv := T.on_room T.row T.first hz
  let i := a-(σ+r)
  have hi : i ∈ Icc r a := mem_Icc.mpr ⟨by unfold i;omega,by unfold i;omega⟩
  have hh := (T.row.force_three T.band.mem hi).2
  rw [T.mixed_test hi (by unfold i;omega),(T.row.shifted hz).1] at hh
  apply T.row.ne
  by_cases he : i=r
  · rw [ite_eq_left he,ite_eq_left ⟨rfl,he⟩] at hh
    exact (mul_eq_zero.mp (show (4:ℚ[X])*read z G=0 by linear_combination -hh)).resolve_left
      (by norm_num)
  rw [ite_eq_right he,ite_eq_right (by simp [he]),one_mul,neg_eq_zero] at hh
  exact hh

theorem critroom : 2*σ<e ∧ 4*k+e+s+1 ≤ a+2*σ ∧ e+σ+2 ≤ P.d ∧ 2*(k+e+σ)<a := by
  have hd := T.depth_room
  have hn := T.short_new
  have hh := T.lone_room T.no_shift
  have hk := T.trail.small
  exact ⟨hn,hh,hd,by omega⟩

end TripleFrame

end StanleyM3.Three
end

-- === StanleyM3.Three.CriticalStep ===
section
/-! Recovering the original spacing after the first variation.
The new original weight is at most σ directly from the leading
coefficient of the new mark. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {Q U : Record q}

theorem step_tight (tr : Trail q true P) (hd : P.disjoint)
    (hn : P.Next e) (ha : 2*(P.b+e)<a) : e ≤ P.raw := by
  by_contra! he
  obtain ⟨i,hi,h⟩ := raw_disjoint tr hd (by omega)
  exact h.vary (hn.before i (hi.trans_lt he))

theorem step_with (tr : Trail q true P) (hd : P.disjoint)
    (hn : P.Next e) (ha : 2*(P.b+e)<a) :
    ∃ Q : Record q, Step P Q ∧ Q.b=P.b+e ∧
      ∀ x ∈ l+h, ∀ y ∈ l+h, Q.seg x = Q.seg y ↔ P.new e x = P.new e y := by
  obtain ⟨Q,hb,_,hc⟩ := hn.extend ha
  exact ⟨Q,⟨tr,by rwa [hb,Nat.add_sub_cancel_left],by rw [hb,Nat.add_sub_cancel_left]
                                                      exact step_tight tr hd hn ha⟩,hb,hc⟩

structure Junction (P Q : Record q) (D : Deck 3 l h) : Prop where
  step : Step P Q
  first : P.b=k
  tight : Q.b=P.b+P.raw
  length : 2*Q.raw<P.raw
  space : P.raw+Q.raw+2≤P.d
  room : 2*(Q.b+Q.raw)<a
  paired : Q.matched
  index : Index (P.new P.raw) l h D.left D.right
  nz : ∀ i, P.α (D.left i) ≠ P.α (D.right i)

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem raw_eq : P.raw=e := by
  have hv := T.critroom.2.2.2
  have he := step_tight T.trail T.disjoint T.next (by rw [T.initial];omega)
  exact le_antisymm (P.raw_le.trans_eq T.critical.1.symm) he

theorem raw_ne (i : Fin 3) : P.α (D.left i) ≠ P.α (D.right i) := by
  intro he
  apply T.D_ne i
  apply sub_eq_zero.mpr
  rw [Record.α,T.raw_eq,T.critical.1] at he
  exact congrArg HFT.High.barR he

theorem new_raw (hs : Step P Q) (hb : Q.b=P.b+e) : Q.raw ≤ σ := by
  by_contra! hn
  have he := geom_close (mark_agree hs.trail (T.index.left_all 1) (T.index.left_all 0))
  have h₁ := (T.leading_B 1).2
  rw [T.subsequent (T.index.left_all 1),T.subsequent (T.index.left_all 0)] at h₁
  rw [hb] at he
  exact T.xi_ne (by decide : (1:Fin 3) ≠ 0)
    (h₁.symm.trans (X_pow_dvd_iff.mp he _ hn))

theorem junction (h₀ : l.map (P.new e) = h.map (P.new e)) (h₁ : (l.map (P.new e)).Nodup) : ∃ Q, Junction P Q D := by
  obtain ⟨he,_,hd,ha⟩ := T.critroom
  have hk := T.initial
  obtain ⟨Q,hs,hb,hc⟩ := step_with T.trail T.disjoint T.next (by omega)
  have hr := T.new_raw hs hb
  have ht := T.raw_eq
  have ix := T.index
  rw [← ht] at ix
  refine ⟨Q,hs,hk,by omega,by omega,by omega,by omega,?_,ix,T.raw_ne⟩
  exact transfer_match (fun _ hx _ hy => (hc _ hx _ hy).symm) h₀ h₁

end TripleFrame
end StanleyM3.Three
end

-- === StanleyM3.Three.RawBridge ===
section
/-! First differences before the geometric specialization. The
upper tree in each pair is identical. The variation of its host
contributes exactly the negative of the earlier initial layer. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {Q U : Record q}

def original (P : Record q) := columnAt P.raw (markRow P.b)
def unitPath (P : Record q) (x : RTree) := wt (routeProduct P.b x)
def hostSlope (P : Record q) (x : RTree) := wt (E (bottom P.b x) P.raw)
def dRow (P : Record q) (D : Deck 3 l h) (i : Fin 3) := P.α (D.left i) - P.α (D.right i)

theorem one_path (P : Record q) (x : RTree) : (unitPath P x).coeff 0=1 := route_zero ..

theorem signal_head (ht : Trail q true P) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (original P x-original P y).coeff 0 = P.α x-P.α y := by
  rw [original,columnAt,columnAt,coeff_sub,tail_coeff,tail_coeff,add_zero,
    mark_route P hx _ P.raw_lt,mark_route P hy _ P.raw_lt,route_lead ht hx hy]

theorem old_restore (ht : Trail q true P) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    wt (markRow P.b x)-wt (markRow P.b y) = X^P.raw*(original P x-original P y) :=
  restore_tail (mark_agree ht hx hy)

namespace Junction
variable (J : Junction P Q D)
include J

theorem next : P.Next P.raw := by
  have h := J.step.next
  rwa [J.tight,Nat.add_sub_cancel_left] at h

theorem high : P.b + (P.b+P.raw) < a := by have := J.room;have := J.tight;omega

theorem local_pair (i : Fin 3) :
    hostSlope P (D.left i) - hostSlope P (D.right i) =
      -(X^P.raw * C (dRow P D i)) := by
  have hx := J.index.left_all i
  have hy := J.index.right_all i
  have hs : SameThrough (bottom P.b (D.left i)) (bottom P.b (D.right i)) (P.raw-1) := J.next.through hx hy
  have hh := hs.first_eq P.raw_pos (by rw [bottom,P.lower_order hx];exact J.next.inner)
    (bottom_agree J.step.old hx hy)
  have he : code (bottom P.b (D.left i)) P.raw = code (bottom P.b (D.right i)) P.raw :=
    code_eq_iff.mpr ⟨iff_of_true (J.next.actual J.high.le hx) (J.next.actual J.high.le hy),
      fun _ => (J.index.paired i).symm⟩
  rw [show extra _ _ = _ from extra_eq he,sub_self,add_zero,
    bottom_lead J.step.old hx hy] at hh
  have ht : Pure P.raw (dRow P D i) := by
    rw [dRow,Pure,map_sub,alpha_weight,alpha_weight,map_sub,sub_mul]
  rw [hostSlope,hostSlope,← map_sub,hh,map_neg,show P.α _ - P.α _ = dRow P D i from rfl,ht,mul_comm]

theorem raw_return (hx : x ∈ l+h) :
    Close (P.d+P.raw) (wt (markRow Q.b x)) (unitPath P x * hostSlope P x) := by
  rw [J.tight,unitPath,hostSlope,← map_mul]
  exact close_wt (return_mark P hx J.high)

theorem local_common (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close Q.raw (hostSlope P x) (hostSlope P y) := by
  have h := J.length
  have hl := close_wt (mark_agree J.step.trail hx hy)
  have hh := (((J.raw_return hx).symm.mono (by omega : Q.raw ≤ _)).trans hl).trans
    ((J.raw_return hy).mono (by omega))
  exact hh.left_cancel ((close_wt (route_agree J.step.old hx hy)).mono (by omega))
    ((one_path ..).trans_ne one_ne_zero)

theorem raw_path (i : Fin 3) :
    Close (P.raw+Q.raw) (pairedDiff D (unitPath P) i)
      (X^P.raw*pairedDiff D (original P) i) := by
  have hx := J.index.left_all i
  have hy := J.index.right_all i
  rw [pairedDiff,pairedDiff,← old_restore J.step.old hx hy]
  exact (((close_wt (mark_route P hx)).sub (close_wt (mark_route P hy))).symm.mono
    (by have := J.space;omega))

theorem identity (i : Fin 3) :
    Close (P.raw+Q.raw) (X^Q.raw * pairedDiff D (original Q) i)
      (X^P.raw * (hostSlope P (D.left 0)*pairedDiff D (original P) i -
        unitPath P (D.left 0)*C (dRow P D i))) := by
  have hx := J.index.left_all i
  have hy := J.index.right_all i
  have hz := J.index.left_all 0
  have hm := J.length
  rw [pairedDiff,← old_restore J.step.trail hx hy]
  apply (((J.raw_return hx).sub (J.raw_return hy)).mono (by have := J.space;omega)).trans
  have hf := J.raw_path i
  have hg := (J.local_common hx hz).times
    (dvd_mul_right (X^P.raw) (pairedDiff D (original P) i))
  rw [add_comm Q.raw] at hg
  have hl := ((close_wt (route_agree J.step.old hy hz)).mono
    (show Q.raw≤P.raw by omega)).times (dvd_mul_right (X^P.raw) (C (dRow P D i)))
  rw [add_comm Q.raw] at hl
  have hu := (((hf.mul_left (hostSlope P (D.left i))).trans hg).sub hl)
  rw [pairedDiff,unitPath,unitPath] at hu
  unfold unitPath
  have hq := J.local_pair i
  rw [sub_eq_iff_eq_add] at hq
  convert hu using 1
  · rw [hq];ring
  ring

end Junction
end StanleyM3.Three
end

-- === StanleyM3.Three.RawWeights ===
section
/-! A constant annihilating row. The paired difference of the new
normalized mark is zero for at least as many layers as the next
segment can use. The square moment gives the sharper precision for
that mark itself. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {Q U : Record q}
variable {f g : RTree → R[X]}

abbrev rawRow (P : Record q) (D : Deck 3 l h) := fun i => C (dRow P D i)
abbrev rawHead (P : Record q) (D : Deck 3 l h) := leftVals D (original P)

theorem Against.exchange {K : Type} [CommRing K] {F G : Trio K[X]}
    (h : Against n F G) : Against n G F := by simpa only [Against,mul_comm] using h

theorem measured_pair {q : Alpha a 3 s c k l h u v} (h₁ : Observable a k l h f)
    (h₂ : Observable a k l h g) (hn : n ≤ k) (hh : ∀ i, X^n ∣ pairedDiff D g i) :
    Against n (pairedDiff D f) (leftVals D g) :=
  paired_short (d:=0) (U:=0) (mono_dvd (h₂.first q) hn) (fun i => by simp)
    (fun i => by rw [Nat.sub_zero];exact hh i) (mono_dvd (h₁.joint q h₂) hn)

theorem measured_square {q : Alpha a 3 s c k l h u v} (h₁ : Observable a k l h f)
    (hn : n ≤ k) (hh : ∀ i, X^d ∣ pairedDiff D f i) (hd : n≤d+d) :
    Against n (pairedDiff D f) (leftVals D f) := by
  have he := mono_dvd (h₁.joint q h₁) hn
  rw [← paired_sum D] at he
  have hs : X^n ∣ ∑ i, pairedDiff D f i * pairedDiff D f i :=
    dvd_sum (fun i _ => mono_dvd (x_order (hh i) (hh i)) hd)
  apply cancel_two
  rw [mul_sum]
  apply dvd_trans (dvd_add he hs)
  rw [← sum_add_distrib]
  exact dvd_of_eq (sum_congr rfl fun i _ => by unfold pairedDiff leftVals;ring)

namespace Junction
variable (J : Junction P Q D)
include J

theorem early (i : Fin 3) :
    X^(P.raw-Q.raw) ∣ pairedDiff D (original Q) i := by
  have he := (J.identity i).mono (Nat.le_add_right P.raw Q.raw)
  have hh := he.dvd (dvd_mul_right _ _)
  apply cancel_x (n:=Q.raw)
  rw [Nat.add_sub_of_le (by have := J.length;omega : Q.raw ≤ P.raw)]
  exact hh

theorem weight (hf : Observable a k l h f) :
    Against Q.raw (pairedDiff D f) (rawHead Q D) :=
  measured_pair (q:=q) hf (observe J.step.trail) (below_k J.step.trail).le
    (fun i => mono_dvd (J.early i) (by have := J.length;omega))

theorem row_sum : ∑ i, dRow P D i=0 := by
  have hp : X^k ∣ bracket l h (original P) := (observe J.step.old).first q
  have hh := X_pow_dvd_iff.mp hp 0 q.positive
  rw [← paired_sum D,finsetSum_coeff] at hh
  exact (sum_congr rfl (g := fun i => (pairedDiff D (original P) i).coeff 0)
    (fun i _ => (signal_head J.step.old (J.index.left_all i) (J.index.right_all i)).symm)).trans hh

theorem fixed_weight : Against Q.raw (rawRow P D) (rawHead Q D) := by
  have hs : Against P.raw (pairedDiff D (original Q)) (rawHead Q D) :=
    measured_square (q:=q) (observe J.step.trail) (below_k J.step.old).le J.early
      (by have := J.length;omega)
  let L := hostSlope P (D.left 0)
  let C₀ := unitPath P (D.left 0)
  let Z (i) := L*pairedDiff D (original P) i-C₀*rawRow P D i
  have hu : Against (P.raw+Q.raw) (rawHead Q D)
      (fun i => X^Q.raw*pairedDiff D (original Q) i) := by
    rw [Nat.add_comm]
    unfold Against
    simp only [mul_assoc,← mul_sum]
    exact x_order (dvd_refl _) hs.exchange
  have hh : Against (P.raw+Q.raw) (rawHead Q D) (fun i => X^P.raw*Z i) :=
    hu.same fun i => (J.identity i).symm
  have he := Against.remove (Nat.le_add_right P.raw Q.raw) hh
  rw [Nat.add_sub_cancel_left] at he
  have hp : Against Q.raw (rawHead Q D) (fun i => L*pairedDiff D (original P) i) :=
    (J.weight (observe J.step.old)).exchange.scale L
  have ht := hp.minus he
  simp only [Z,sub_sub_cancel] at ht
  exact (ht.unscale (show C₀.coeff 0 ≠ 0 from (one_path P (D.left 0)).trans_ne one_ne_zero)).exchange

end Junction
end StanleyM3.Three
end

-- === StanleyM3.Three.FixedRow ===
section
/-! Two independent rows leave a single possible line for paired
differences. The line has a constant generator at all needed weights. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {Q U : Record q}
variable {f : RTree → R[X]} {H Z W : Trio R[X]}

theorem Against.reduce (h₀ : Against n Z (fun _ => 1)) (h₁ : Against n Z H) :
    X^n ∣ (H 0-H 2)*Z 0+(H 1-H 2)*Z 1 := by
  convert dvd_sub h₁.three (dvd_mul_of_dvd_right h₀.first (H 2)) using 1
  ring

theorem line_kernel (hh : (H 0).coeff 0 ≠ (H 2).coeff 0 ∨ (H 1).coeff 0 ≠ (H 2).coeff 0)
    (h₀ : Against n Z (fun _ => 1)) (h₁ : Against n Z H)
    (g₀ : Against n W (fun _ => 1)) (g₁ : Against n W H) (i : Fin 3) :
    Close n (Z 0*W i) (Z i*W 0) := by
  have hL := h₀.reduce h₁
  have hR := g₀.reduce g₁
  have hp : X^n ∣ Z 0*W 1-Z 1*W 0 := by
    rcases hh with h|h
    · apply cancel_cost (g:=H 0-H 2) (by rw [coeff_sub];exact sub_ne_zero.mpr h)
      convert dvd_sub (dvd_mul_of_dvd_left hL (W 1)) (dvd_mul_of_dvd_left hR (Z 1)) using 1
      ring
    apply cancel_cost (g:=H 1-H 2) (by rw [coeff_sub];exact sub_ne_zero.mpr h)
    convert dvd_sub (dvd_mul_of_dvd_left hR (Z 0)) (dvd_mul_of_dvd_left hL (W 0)) using 1
    ring
  fin_cases i
  · exact Close.refl ..
  · exact hp
  rw [Close]
  convert dvd_sub (dvd_sub (dvd_mul_of_dvd_left g₀.first (Z 0))
    (dvd_mul_of_dvd_left h₀.first (W 0))) hp using 1
  simp;ring

namespace Junction
variable (J : Junction P Q D)
include J

theorem paired_seg (i : Fin 3) : Q.seg (D.left i)=Q.seg (D.right i) := by
  rw [Record.seg,J.tight]
  exact (J.next.new_eq (by rw [← J.tight];exact Q.half)
    (J.index.left_all i) (J.index.right_all i)).mpr (J.index.paired i).symm

theorem independent_head :
    (rawHead Q D 0).coeff 0 ≠ (rawHead Q D 2).coeff 0 ∨
      (rawHead Q D 1).coeff 0 ≠ (rawHead Q D 2).coeff 0 := by
  by_contra! h
  have he (i) (hi : (rawHead Q D i).coeff 0 = (rawHead Q D 2).coeff 0) :
      Q.α (D.left i)=Q.α (D.left 2) := by
    rw [← sub_eq_zero,← signal_head J.step.trail (J.index.left_all _) (J.index.left_all _),
      coeff_sub]
    exact sub_eq_zero.mpr hi
  exact EndData.common_all D
    (fun i => congrArg (fun x:RTree => layer x.P Q.raw) (J.paired_seg i)) ⟨he _ h.1,he _ h.2⟩

theorem constant_unit : Against Q.raw (rawRow P D) (fun _ => 1) := by
  simp only [Against,rawRow,one_mul,← map_sum,J.row_sum,map_zero,dvd_zero]

theorem fixed (hf : Observable a k l h f) (i : Fin 3) :
    Close Q.raw (C (dRow P D 0) * pairedDiff D f i)
      (C (dRow P D i) * pairedDiff D f 0) :=
  line_kernel J.independent_head J.constant_unit J.fixed_weight
    ((paired_unit D (hf.first q)).short (below_k J.step.trail).le) (J.weight hf) i

theorem earlier_unit :
    (pairedDiff D (original P) 0).coeff 0 ≠ 0 := by
  rw [pairedDiff,signal_head J.step.old (J.index.left_all _) (J.index.right_all _)]
  exact sub_ne_zero.mpr (J.nz _)

theorem annihilate (hf : Observable a k l h f) (hn : n ≤ Q.raw)
    (hh : ∀ i, X^n ∣ pairedDiff D f i) :
    Against n (rawRow P D) (leftVals D f) := by
  have he := measured_pair (q:=q) (observe J.step.old) hf
    (hn.trans (below_k J.step.trail).le) hh
  have ht : Against n (leftVals D f)
      (fun i => pairedDiff D (original P) 0 * rawRow P D i) := by
    apply (he.exchange.scale (C (dRow P D 0))).same
    intro i
    rw [mul_comm]
    exact ((J.fixed (observe J.step.old) i).mono hn).symm
  exact (ht.unscale J.earlier_unit).exchange

end Junction
end StanleyM3.Three
end

end
