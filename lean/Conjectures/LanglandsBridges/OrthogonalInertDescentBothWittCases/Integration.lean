import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Bases
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finset.Lattice.Fold
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Flags
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Frames
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Averages

/- 极小闭不变集、边界检测、轨道积分与有限和消去。 -/

namespace LiuInert

namespace IT

open TopologicalSpace

variable {D : Type} [Group D] {P U : Subgroup D} {x : D}

theorem orbit_stable (P U : Subgroup D) (x : D) : Stable P U (orbit P U x) := by
  rintro _ ⟨p,hp,u,hu,rfl⟩ a ha b hb
  exact ⟨a*p,P.mul_mem ha hp,u*b,U.mul_mem hu hb,by simp only [mul_assoc]⟩

variable [TopologicalSpace D] [IsTopologicalGroup D] {Y O : Set D} {f : ℕ → D → ℂ}

theorem dense_hits (hY : Persistent P U f Y)
    (hmin : ∀ Z ⊆ Y, Persistent P U f Z → Y ⊆ Z)
    (habs : ∀ m l, m ≤ l → ∀ x, (∀ u ∈ U, f m (x*u) = 0) → f l x = 0)
    (ho : IsOpen O) (hne : (Y ∩ O).Nonempty) :
    Dense ((Subtype.val : ↥Y → D) ⁻¹' hits P U O) := by
  apply dense_iff_inter_open.mpr
  intro W hw hW
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hw
  obtain ⟨w,hw⟩ := hW
  have hV : (Y ∩ V).Nonempty := ⟨w.val,w.property,hw⟩
  obtain ⟨i,hi⟩ := late_hits hY hmin habs ho hne
  obtain ⟨j,hj⟩ := late_hits hY hmin habs hv hV
  obtain ⟨x,hx,hf⟩ := hY.witness (max i j)
  obtain ⟨p,hp,u,hu,he⟩ := hj _ (le_max_right _ _) x hx hf
  exact ⟨⟨_,hY.stable _ hx _ hp _ hu⟩,he,
    hits_stable P U O _ (hi _ (le_max_left _ _) x hx hf) _ hp _ hu⟩

variable [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]

omit [T2Space D] in
theorem dense_orbit (hY : Persistent P U f Y)
    (hmin : ∀ Z ⊆ Y, Persistent P U f Z → Y ⊆ Z)
    (habs : ∀ m l, m ≤ l → ∀ x, (∀ u ∈ U, f m (x*u) = 0) → f l x = 0) :
    ∃ x ∈ Y, closure (orbit P U x) = Y := by
  let _ : LocallyCompactSpace ↥Y := hY.closed.locallyCompactSpace
  obtain ⟨z,hz,_⟩ := hY.witness 0
  let _ : Nonempty ↥Y := ⟨z,hz⟩
  let B := {W ∈ countableBasis D | (Y ∩ W).Nonempty}
  let H (W : Set D) := (Subtype.val : ↥Y → D) ⁻¹' hits P U W
  have hc : B.Countable := (countable_countableBasis D).mono fun _ h => h.1
  have ho (W) (hw : W ∈ B) : IsOpen (H W) :=
    (hits_open P U (isOpen_of_mem_countableBasis hw.1)).preimage continuous_subtype_val
  have hd (W) (hw : W ∈ B) : Dense (H W) :=
    dense_hits hY hmin habs (isOpen_of_mem_countableBasis hw.1) hw.2
  obtain ⟨x,hx⟩ := (dense_biInter_of_isOpen ho hc hd).nonempty
  refine ⟨x.val,x.property,Set.Subset.antisymm
    (closure_minimal (hY.stable.orbit_subset x.property) hY.closed) ?_⟩
  intro y hy
  apply mem_closure_iff.mpr
  intro V hv hyv
  obtain ⟨W,hw,hyw,hwv⟩ := (isBasis_countableBasis D).exists_subset_of_mem_open hyv hv
  have h : W ∈ B := ⟨hw,y,hy,hyw⟩
  obtain ⟨p,hp,u,hu,he⟩ := Set.mem_iInter₂.mp hx W h
  exact ⟨_,hwv he,p,hp,u,hu,rfl⟩

theorem detect_orbit (P U : Subgroup D) (K T : Set D) (f : ℕ → D → ℂ)
    (hK : IsCompact K) (hPK : ∀ x, ∃ p ∈ P, ∃ k ∈ K, x = p*k)
    (hloc : ∀ x, IsLocallyClosed (orbit P U x))
    (hclosed : ∀ m, IsClosed {x | f m x ≠ 0})
    (hleft : ∀ m, ∀ p ∈ P, ∀ x, f m x = 0 → f m (p*x) = 0)
    (habs : ∀ m l, m ≤ l → ∀ x, (∀ u ∈ U, f m (x*u) = 0) → f l x = 0)
    (hT : IsClosed T) (hst : Stable P U T) (hne : ∀ m, ∃ x ∈ T, f m x ≠ 0) :
    ∃ x ∈ T, (∀ m, ∃ u ∈ U, f m (x*u) ≠ 0) ∧
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ y ∈ closure (orbit P U x) \ orbit P U x, f m y = 0 := by
  obtain ⟨Y,hYT,hY,hmin⟩ := minimal_persistent P U K T f hK hPK hclosed hleft ⟨hT,hst,hne⟩
  obtain ⟨x,hx,he⟩ := dense_orbit hY hmin habs
  obtain ⟨O,Z,ho,hz,hO⟩ := hloc x
  have hZ : Y ⊆ Z := by
    rw [← he]
    exact closure_minimal (by rw [hO];exact Set.inter_subset_right) hz
  have hxo : x ∈ O := ((show x ∈ O ∩ Z from hO ▸ self_orbit P U x)).1
  obtain ⟨m₀,hm⟩ := late_hits hY hmin habs ho ⟨x,hx,hxo⟩
  have late (l) (hl : m₀ ≤ l) (y) (hy : y ∈ Y) (hf : f l y ≠ 0) :
      y ∈ orbit P U x := by
    obtain ⟨p,hp,u,hu,hpu⟩ := hm l hl y hy hf
    have hz' : p*y*u ∈ orbit P U x := by
      rw [hO]
      exact ⟨hpu,hZ (hY.stable _ hy _ hp _ hu)⟩
    have h := orbit_stable P U x _ hz' _ (P.inv_mem hp) _ (U.inv_mem hu)
    simpa only [mul_assoc,mul_inv_cancel,inv_mul_cancel_left,mul_one] using h
  refine ⟨x,hYT hx,?_,m₀,fun l hl y hy => ?_⟩
  · intro m
    by_contra! hn
    obtain ⟨y,hy,hf⟩ := hY.witness (max m m₀)
    obtain ⟨p,hp,v,hv,rfl⟩ := late _ (le_max_right _ _) y hy hf
    apply hf
    apply habs m _ (le_max_left _ _)
    intro u hu
    simp only [mul_assoc]
    exact hleft _ _ hp _ (hn _ (U.mul_mem hv hu))
  · by_contra hn
    exact hy.2 (late l hl y (he ▸ hy.1) hn)

end IT

namespace IT

open scoped Pointwise

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    {P U B : Subgroup D} {A : ℕ → Subgroup D} {x : D}

theorem orbit_closed (hP : IsClosed (P : Set D)) (hB : IsCompact (B : Set D)) (x : D) :
    IsClosed (orbit P B x) := by
  have he : orbit P B x = (P : Set D) * ((fun u => x*u) '' (B : Set D)) := by
    ext y
    rw [Set.mem_mul]
    constructor
    · rintro ⟨p,hp,u,hu,rfl⟩
      exact ⟨p,hp,x*u,⟨u,hu,rfl⟩,(mul_assoc _ _ _).symm⟩
    · rintro ⟨p,hp,_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨p,hp,u,hu,(mul_assoc _ _ _).symm⟩
  rw [he]
  exact hP.mul_right_of_isCompact (hB.image (continuous_const.mul continuous_id))

omit [TopologicalSpace D] [IsTopologicalGroup D] in
theorem orbit_mono (P : Subgroup D) (x : D) (h : B ≤ U) :
    orbit P B x ⊆ orbit P U x := by
  rintro _ ⟨p,hp,u,hu,rfl⟩
  exact ⟨p,hp,u,h hu,rfl⟩

variable [LocallyCompactSpace D]

theorem orbit_piece (hP : IsClosed (P : Set D)) (hA : ∀ m, IsCompact (A m : Set D))
    (hcov : ∀ u ∈ U, ∃ m, u ∈ A m) (hloc : IsLocallyClosed (orbit P U x)) :
    ∃ (m : ℕ) (O : Set D), IsOpen O ∧ (O ∩ orbit P U x).Nonempty ∧
      O ∩ orbit P U x ⊆ orbit P (A m) x := by
  let Y := orbit P U x
  let _ : LocallyCompactSpace ↥Y := hloc.locallyCompactSpace
  let _ : Nonempty ↥Y := ⟨x,self_orbit P U x⟩
  let F (m : ℕ) := (Subtype.val : ↥Y → D) ⁻¹' orbit P (A m) x
  have hc (m) : IsClosed (F m) := (orbit_closed hP (hA m) x).preimage continuous_subtype_val
  have hh : ⋃ m, F m = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨_,p,hp,u,hu,rfl⟩
    obtain ⟨m,hm⟩ := hcov u hu
    exact Set.mem_iUnion.mpr ⟨m,p,hp,u,hm,rfl⟩
  obtain ⟨m,y,hy⟩ := nonempty_interior_of_iUnion_of_closed hc hh
  obtain ⟨O,ho,he⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F m))
  have hi (z : ↥Y) : z.val ∈ O ↔ z ∈ interior (F m) := Set.ext_iff.mp he z
  refine ⟨m,O,ho,⟨y.val,(hi y).mpr hy,y.property⟩,?_⟩
  intro z hz
  exact show (⟨z,hz.2⟩ : ↥Y) ∈ F m from interior_subset ((hi ⟨z,hz.2⟩).mp hz.1)

theorem orbit_compact_stage (P U : Subgroup D) (A : ℕ → Subgroup D) (x : D)
    (hP : IsClosed (P : Set D)) (hA : ∀ m, IsCompact (A m : Set D))
    (hmono : Monotone A) (hcov : ∀ u ∈ U, ∃ m, u ∈ A m)
    (hloc : IsLocallyClosed (orbit P U x))
    (S : Set D) (hc : IsCompact S) (hs : S ⊆ orbit P U x) :
    ∃ m, S ⊆ orbit P (A m) x := by
  let V (m : ℕ) := (closure (orbit P U x \ orbit P (A m) x))ᶜ
  have ho (m) : IsOpen (V m) := isClosed_closure.isOpen_compl
  have hm : Monotone V := by
    intro i j hij z hz h
    apply hz
    have hs : orbit P U x \ orbit P (A j) x ⊆ orbit P U x \ orbit P (A i) x :=
      fun _ hw => ⟨hw.1,fun he => hw.2 (orbit_mono P x (hmono hij) he)⟩
    exact closure_mono hs h
  obtain ⟨m,O,hO,⟨z,hz,hzo⟩,hsmall⟩ := orbit_piece hP hA hcov hloc
  have hcover : S ⊆ ⋃ l, V l := by
    intro y hy
    obtain ⟨p,hp,u,hu,he⟩ := hs hy
    obtain ⟨q,hq,v,hv,hz'⟩ := hzo
    let a := q*p⁻¹
    let b := u⁻¹*v
    have ha : a ∈ P := P.mul_mem hq (P.inv_mem hp)
    have hb : b ∈ U := U.mul_mem (U.inv_mem hu) hv
    obtain ⟨l,hl⟩ := hcov b hb
    have he' : a*y*b = z := by
      simp only [a,b,hz',he,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]
    refine Set.mem_iUnion.mpr ⟨max m l,?_⟩
    intro hcl
    have hop : IsOpen ((fun t => a*t*b) ⁻¹' O) :=
      hO.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    obtain ⟨w,hw,hwo,hwn⟩ := mem_closure_iff.mp hcl _ hop (show a*y*b ∈ O by rwa [he'])
    have hr := hsmall (show a*w*b ∈ O ∩ orbit P U x from
      ⟨hw,orbit_stable _ _ _ _ hwo _ ha _ hb⟩)
    have h' := orbit_mono P x (hmono (le_max_left m l)) hr
    have h'' := orbit_stable P (A (max m l)) x _ h' _ (P.inv_mem ha) _
      ((A (max m l)).inv_mem (hmono (le_max_right m l) hl))
    exact hwn (by simpa only [mul_assoc,mul_inv_cancel,inv_mul_cancel_left,mul_one] using h'')
  obtain ⟨l,hl⟩ := hc.elim_directed_cover V ho hcover
    (fun i j => ⟨max i j,hm (le_max_left _ _),hm (le_max_right _ _)⟩)
  refine ⟨l,fun y hy => ?_⟩
  by_contra he
  exact hl hy (subset_closure ⟨hs hy,he⟩)

theorem support_stage (P U : Subgroup D) (K : Set D) (A : ℕ → Subgroup D) (x : D) (f : D → ℂ)
    (hP : IsClosed (P : Set D)) (hK : IsCompact K) (hPK : ∀ y, ∃ p ∈ P, ∃ k ∈ K, y = p*k)
    (hA : ∀ m, IsCompact (A m : Set D)) (hmono : Monotone A)
    (hcov : ∀ u ∈ U, ∃ m, u ∈ A m) (hloc : IsLocallyClosed (orbit P U x))
    (hclosed : IsClosed {y | f y ≠ 0})
    (hleft : ∀ p ∈ P, ∀ y, f y = 0 → f (p*y) = 0)
    (hz : ∀ y ∈ closure (orbit P U x) \ orbit P U x, f y = 0) :
    ∃ m, ∀ u ∈ U, f (x*u) ≠ 0 → ∃ v ∈ A m, ∃ p ∈ P, x*u = p*x*v := by
  let S := K ∩ (closure (orbit P U x) ∩ {y | f y ≠ 0})
  have hc : IsCompact S := hK.inter_right (isClosed_closure.inter hclosed)
  have hs : S ⊆ orbit P U x := by
    intro y hy
    by_contra hn
    exact hy.2.2 (hz y ⟨hy.2.1,hn⟩)
  obtain ⟨m,hm⟩ := orbit_compact_stage P U A x hP hA hmono hcov hloc S hc hs
  refine ⟨m,fun u hu hn => ?_⟩
  obtain ⟨p,hp,k,hk,he⟩ := hPK (x*u)
  have he' : k = p⁻¹*x*u := by rw [mul_assoc,he,inv_mul_cancel_left]
  have hk' : k ∈ orbit P U x := ⟨_,P.inv_mem hp,_,hu,he'⟩
  have hfk : f k ≠ 0 := fun h => hn (by rw [he];exact hleft _ hp _ h)
  obtain ⟨q,hq,v,hv,hh⟩ := hm (show k ∈ S from ⟨hk,subset_closure hk',hfk⟩)
  exact ⟨v,hv,p*q,P.mul_mem hp hq,by simp only [he,hh,mul_assoc]⟩

end IT

noncomputable section
namespace IT

variable {G : Type} [Group G] {A B S : Subgroup G}

abbrev Cosets (A B : Subgroup G) := ↥B ⧸ A.subgroupOf B

theorem index_card (A B : Subgroup G) [Fintype (Cosets A B)] :
    A.relIndex B = Fintype.card (Cosets A B) := Nat.card_eq_fintype_card

theorem coset_repr (i : Cosets A B) (x : ↥B) (he : QuotientGroup.mk x = i) :
    x.val⁻¹*i.out.val ∈ A :=
  show x⁻¹*i.out ∈ A.subgroupOf B from
    QuotientGroup.eq.mp (he.trans (QuotientGroup.out_eq' i).symm)

theorem coset_shift (b : ↥B) (i : Cosets A B) :
    (b.val*i.out.val)⁻¹*(b • i).out.val ∈ A :=
  coset_repr (b • i) (b*i.out) (MulAction.Quotient.mk_smul_out _ b i)

theorem quotient_sum [Fintype (Cosets A B)] (S : Subgroup G) (f : G → ℂ) (z : ℂ)
    (hA : ∀ b ∈ B, ∀ a ∈ A, f (b*a) = f b)
    (hS : ∀ b ∈ B, b ∈ S → f b = z)
    (hs : ∀ b ∈ B, f b ≠ 0 → ∃ s ∈ S, ∃ a ∈ A, b = s*a)
    (hle : A ≤ B) :
    (∑ i : Cosets A B, f i.out.val) = ((A ⊓ S).relIndex (B ⊓ S) : ℂ) * z := by
  let e : Cosets A (B ⊓ S) ↪ Cosets A B :=
    Subgroup.quotientSubgroupOfEmbeddingOfLE A inf_le_left
  let _ : Fintype (Cosets A (B ⊓ S)) := Fintype.ofInjective e e.injective
  have zero (i : Cosets A B) (hi : i ∉ Set.range e) : f i.out.val = 0 := by
    by_contra hn
    obtain ⟨s,hs,a,ha,he⟩ := hs _ i.out.property hn
    have hb : s ∈ B := by
      have h := B.mul_mem i.out.property (B.inv_mem (hle ha))
      rwa [he,mul_inv_cancel_right] at h
    let x : ↥(B ⊓ S) := ⟨s,hb,hs⟩
    apply hi
    refine ⟨QuotientGroup.mk x,?_⟩
    change (QuotientGroup.mk (⟨s,hb⟩ : ↥B) : Cosets A B) = i
    apply Eq.trans _ (QuotientGroup.out_eq' i)
    apply QuotientGroup.eq.mpr
    change s⁻¹*i.out.val ∈ A
    rwa [he,inv_mul_cancel_left]
  have val (i : Cosets A (B ⊓ S)) : z = f (e i).out.val := by
    let s : ↥B := ⟨i.out.val,i.out.property.1⟩
    have he : QuotientGroup.mk s = e i := congrArg e (QuotientGroup.out_eq' i)
    have h := hA s.val s.property _ (coset_repr _ _ he)
    rw [mul_inv_cancel_left,hS _ s.property i.out.property.2] at h
    exact h.symm
  have h := (Fintype.sum_of_injective e e.injective (fun _ => z)
    (fun i : Cosets A B => f i.out.val) zero val).symm
  have hidx : (A ⊓ S).relIndex (B ⊓ S) = A.relIndex (B ⊓ S) := by
    rw [← Subgroup.inf_relIndex_right (A ⊓ S) (B ⊓ S),inf_assoc,
      inf_of_le_right (show B ⊓ S ≤ S from inf_le_right),Subgroup.inf_relIndex_right]
  rw [hidx,index_card]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h

end IT
end

noncomputable section
namespace IT

variable {G : Type} [Group G] {A B S U : Subgroup G}
    {X : Submodule ℂ (G → ℂ)} {ζ : G → ℂ} {P Q : ↥X →ₗ[ℂ] ↥X}

def TranslationStable (X : Submodule ℂ (G → ℂ)) : Prop :=
  ∀ x : ↥X, ∀ a : G, ∃ y : ↥X, ∀ h, y.val h = x.val (h*a)

theorem TranslationStable.rot_mem (ht : TranslationStable X) (ζ : G → ℂ)
    (x : ↥X) (a : G) : ∃ y : ↥X, y.val = rot ζ a x.val := by
  obtain ⟨y,hy⟩ := ht x a
  refine ⟨(ζ a)⁻¹ • y,funext fun h => ?_⟩
  change (ζ a)⁻¹ * y.val h = _
  rw [hy,rot]

theorem rot_eigen (hP : Average ζ X A P) (x : ↥X)
    (hζ : ∀ b ∈ B, ∀ a ∈ A, ζ (b*a) = ζ b * ζ a)
    (b : G) (hb : b ∈ B) (a : G) (ha : a ∈ A) (w : G) :
    rot ζ (b*a) (P x).val w = rot ζ b (P x).val w := by
  rw [rot,rot,hζ b hb a ha,mul_inv,← mul_assoc w b a,hP.eigen x a ha,
    mul_assoc,inv_mul_cancel_left₀ (hP.nonzero a ha)]

theorem average_expand [Fintype (Cosets A B)] (ht : TranslationStable X)
    (hP : Average ζ X A P) (hQ : Average ζ X B Q)
    (hζ : ∀ b ∈ B, ∀ a ∈ B, ζ (b*a) = ζ b * ζ a)
    (hle : A ≤ B) (x : ↥X) (w : G) :
    (A.relIndex B : ℂ) * (Q x).val w = ∑ i : Cosets A B, rot ζ i.out.val (P x).val w := by
  choose y hy using fun i : Cosets A B => ht.rot_mem ζ (P x) i.out.val
  let Y := ∑ i, y i
  have hrot (a b : G) (ha : a ∈ B) (hab : a⁻¹*b ∈ A) (z : G) :
      rot ζ b (P x).val z = rot ζ a (P x).val z := by
    simpa only [mul_inv_cancel_left] using
      rot_eigen hP x (fun u hu l hl => hζ u hu l (hle hl)) a ha _ hab z
  have hf : Q Y = Y := by
    apply hQ.fixes
    intro b hb z
    let a : ↥B := ⟨b,hb⟩
    let e : Equiv.Perm (Cosets A B) := MulAction.toPerm a
    have he (i : Cosets A B) : (y i).val (z*b) = ζ b * (y (e i)).val z := by
      rw [hy,hy,hrot (b*i.out.val) (e i).out.val (B.mul_mem hb i.out.property) (coset_shift a i)]
      rw [rot,rot,hζ b hb _ i.out.property,mul_inv,mul_assoc z b,
        mul_assoc,mul_inv_cancel_left₀ (hQ.nonzero b hb)]
    dsimp only [Y]
    rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => he i).trans
      (Equiv.sum_comp e fun i => ζ b * (y i).val z)
  have he (i) : Q (y i) = Q x :=
    (hQ.inv (P x) _ _ i.out.property (hy i)).trans (hQ.absorb hP hle x)
  have hY : Y = Fintype.card (Cosets A B) • Q x := by
    rw [← hf]
    dsimp only [Y]
    simp only [map_sum,he,Finset.sum_const,Finset.card_univ]
  have h := congrArg (fun v : ↥X => v.val w) hY.symm
  rw [index_card]
  simpa only [Y,Submodule.coe_sum,Finset.sum_apply,hy,Submodule.coe_smul_of_tower,
    Pi.smul_apply,nsmul_eq_mul] using h

end IT
end

noncomputable section
namespace IT

variable {G : Type} [Group G] {A B C S U : Subgroup G}
    {X : Submodule ℂ (G → ℂ)} {ζ : G → ℂ} {P Q : ↥X →ₗ[ℂ] ↥X} {w : G} {x : ↥X}

def Within (w : G) (U S A : Subgroup G) (x : ↥X) : Prop :=
  ∀ u ∈ U, x.val (w*u) ≠ 0 → ∃ s ∈ S, ∃ v ∈ A, u = s*v

def BoundedAt (w : G) (U S : Subgroup G) (A : ℕ → Subgroup G) (x : ↥X) : Prop :=
  ∃ m, Within w U S (A m) x

theorem Within.mono (h : Within w U S A x) (hle : A ≤ B) : Within w U S B x := by
  intro u hu hn
  obtain ⟨s,hs,v,hv,he⟩ := h u hu hn
  exact ⟨s,hs,v,hle hv,he⟩

theorem Within.average (h : Within w U S A x) (hAU : A ≤ U) (hP : Average ζ X A P) :
    Within w U S A (P x) := by
  intro u hu hn
  by_contra he
  apply hn
  apply hP.zero
  intro a ha
  by_contra hx
  obtain ⟨s,hs,v,hv,hv'⟩ := h (u*a) (U.mul_mem hu (hAU ha)) (by rwa [← mul_assoc])
  refine he ⟨s,hs,v*a⁻¹,A.mul_mem hv (A.inv_mem ha),?_⟩
  rw [← mul_assoc,← hv',mul_inv_cancel_right]

theorem Within.zero (h : Within w U S A x) (hAU : A ≤ U) (hP : Average ζ X A P)
    (hs : ∀ y : ↥X, ∀ s ∈ S, y.val (w*s) = ζ s * y.val w)
    (hz : (P x).val w = 0) : ∀ u ∈ U, (P x).val (w*u) = 0 := by
  intro u hu
  by_contra hn
  obtain ⟨s,hs',v,hv,hv'⟩ := h.average hAU hP _ hu hn
  rw [hv',← mul_assoc,hP.eigen x _ hv,hs _ _ hs',hz,mul_zero,mul_zero] at hn
  exact hn rfl

def ratio (S A B : Subgroup G) : ℂ :=
  (A.relIndex B : ℂ) / ((A ⊓ S).relIndex (B ⊓ S) : ℂ)

theorem ratio_ne_zero (S : Subgroup G) (hf : A.relIndex B ≠ 0) : ratio S A B ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.mpr hf)
    (Nat.cast_ne_zero.mpr (Subgroup.relIndex_inter_ne_zero hf S))

theorem ratio_mul (S : Subgroup G) (hab : A ≤ B) (hbc : B ≤ C) :
    ratio S A B * ratio S B C = ratio S A C := by
  unfold ratio
  rw [div_mul_div_comm,index_tower hab hbc,
    index_tower (inf_le_inf hab (le_refl S)) (inf_le_inf hbc (le_refl S))]

theorem ratio_eval (ht : TranslationStable X) (hP : Average ζ X A P) (hQ : Average ζ X B Q)
    (hζ : ∀ b ∈ U, ∀ a ∈ U, ζ (b*a) = ζ b * ζ a)
    (hAB : A ≤ B) (hBU : B ≤ U) (hf : A.relIndex B ≠ 0)
    (hs : ∀ y : ↥X, ∀ s ∈ S, y.val (w*s) = ζ s * y.val w)
    (hx : Within w U S A x) :
    ratio S A B * (Q x).val w = (P x).val w := by
  classical
  let _ : Finite (Cosets A B) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (Cosets A B) from Nat.pos_of_ne_zero hf)).2
  let _ : Fintype (Cosets A B) := Fintype.ofFinite _
  have he := average_expand ht hP hQ
    (fun b hb a ha => hζ b (hBU hb) a (hBU ha)) hAB x w
  have hv : (∑ i : Cosets A B, rot ζ i.out.val (P x).val w) =
      ((A ⊓ S).relIndex (B ⊓ S) : ℂ) * (P x).val w := by
    refine quotient_sum S (fun b => rot ζ b (P x).val w) _ ?_ ?_ ?_ hAB
    · exact fun b hb a ha =>
        rot_eigen hP x (fun u hu v hv => hζ u (hBU hu) v (hBU (hAB hv))) b hb a ha w
    · intro b hb hbs
      rw [rot,hs _ _ hbs,inv_mul_cancel_left₀ (hQ.nonzero b hb)]
    · intro b hb hn
      refine hx.average (hAB.trans hBU) hP b (hBU hb) (fun hz => hn ?_)
      rw [rot,hz,mul_zero]
  have hne : ((A ⊓ S).relIndex (B ⊓ S) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Subgroup.relIndex_inter_ne_zero hf S)
  rw [ratio,div_mul_eq_mul_div,he,hv,mul_div_cancel_left₀ _ hne]

end IT
end

namespace IT

variable {G : Type} [Group G] {X : Submodule ℂ (G → ℂ)}
    {P U S : Subgroup G} {A : ℕ → Subgroup G} {w w' : G}

theorem bounded_of_stage (w : G) (x : ↥X) (hAU : ∀ i, A i ≤ U)
    (hS : ∀ u, u ∈ S ↔ u ∈ U ∧ w*u*w⁻¹ ∈ P)
    (h : ∃ m, ∀ u ∈ U, x.val (w*u) ≠ 0 → ∃ v ∈ A m, ∃ p ∈ P, w*u = p*w*v) :
    BoundedAt w U S A x := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,fun u hu hn => ?_⟩
  obtain ⟨v,hv,p,hp,he⟩ := hm u hu hn
  refine ⟨u*v⁻¹,(hS _).mpr ⟨U.mul_mem hu (U.inv_mem (hAU m hv)),?_⟩,v,hv,?_⟩
  · rwa [← mul_assoc w u,he,mul_inv_cancel_right,mul_inv_cancel_right]
  · rw [inv_mul_cancel_right]

theorem orbit_same (hw : w' ∈ orbit P U w) : orbit P U w' = orbit P U w := by
  refine Set.Subset.antisymm ((orbit_stable P U w).orbit_subset hw)
    ((orbit_stable P U w').orbit_subset ?_)
  obtain ⟨p,hp,u,hu,rfl⟩ := hw
  exact ⟨_,P.inv_mem hp,_,U.inv_mem hu,
    by simp only [mul_assoc,mul_inv_cancel,inv_mul_cancel_left,mul_one]⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

theorem bounded_at (P U S : Subgroup G) (K : Set G) (A : ℕ → Subgroup G) (w : G) (x : ↥X)
    (hP : IsClosed (P : Set G)) (hK : IsCompact K) (hPK : ∀ y, ∃ p ∈ P, ∃ k ∈ K, y = p*k)
    (hA : ∀ m, IsCompact (A m : Set G)) (hmono : Monotone A)
    (hAU : ∀ m, A m ≤ U) (hcov : ∀ u ∈ U, ∃ m, u ∈ A m)
    (hloc : IsLocallyClosed (orbit P U w))
    (hS : ∀ u, u ∈ S ↔ u ∈ U ∧ w*u*w⁻¹ ∈ P)
    (hclosed : IsClosed {y | x.val y ≠ 0})
    (hleft : ∀ p ∈ P, ∀ y, x.val y = 0 → x.val (p*y) = 0)
    (hz : ∀ y ∈ closure (orbit P U w) \ orbit P U w, x.val y = 0) :
    BoundedAt w U S A x :=
  bounded_of_stage w x hAU hS (support_stage P U K A w x.val hP hK hPK hA
    hmono hcov hloc hclosed hleft hz)

theorem bounded_at_rep (P U S : Subgroup G) (K : Set G) (A : ℕ → Subgroup G) (w : G) (x : ↥X)
    (hP : IsClosed (P : Set G)) (hK : IsCompact K) (hPK : ∀ y, ∃ p ∈ P, ∃ k ∈ K, y = p*k)
    (hA : ∀ m, IsCompact (A m : Set G)) (hmono : Monotone A)
    (hAU : ∀ m, A m ≤ U) (hcov : ∀ u ∈ U, ∃ m, u ∈ A m)
    (hloc : IsLocallyClosed (orbit P U w))
    (hS : ∀ u, u ∈ S ↔ u ∈ U ∧ w*u*w⁻¹ ∈ P)
    (hclosed : IsClosed {y | x.val y ≠ 0})
    (hleft : ∀ p ∈ P, ∀ y, x.val y = 0 → x.val (p*y) = 0)
    (hw : w' ∈ orbit P U w)
    (hz : ∀ y ∈ closure (orbit P U w') \ orbit P U w', x.val y = 0) :
    BoundedAt w U S A x := by
  rw [orbit_same hw] at hz
  exact bounded_at P U S K A w x hP hK hPK hA hmono hAU hcov hloc hS hclosed hleft hz

end IT

namespace IT

variable {D : Type} [Group D] {X : Submodule ℂ (D → ℂ)} {ζ : D → ℂ}
    {A B : Subgroup D} {P Q : ↥X →ₗ[ℂ] ↥X}

theorem Average.vanish_mono (hP : Average ζ X A P) (hQ : Average ζ X B Q)
    (hBA : B ≤ A) (w : ↥X) (x : D) (hz : ∀ u ∈ A, (Q w).val (x*u) = 0) :
    (P w).val x = 0 := by
  rw [← hP.absorb hQ hBA w]
  exact hP.zero _ _ hz

variable [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D] [LocallyCompactSpace D]
    [SecondCountableTopology D]

theorem detect_stage (P U : Subgroup D) (K T : Set D) (A : ℕ → Subgroup D) (f : ℕ → D → ℂ)
    (hP : IsClosed (P : Set D)) (hK : IsCompact K) (hPK : ∀ y, ∃ p ∈ P, ∃ k ∈ K, y = p*k)
    (hA : ∀ m, IsCompact (A m : Set D)) (hmono : Monotone A)
    (hAU : ∀ m, A m ≤ U) (hcov : ∀ u ∈ U, ∃ m, u ∈ A m)
    (hloc : ∀ x, IsLocallyClosed (orbit P U x))
    (hclosed : ∀ m, IsClosed {y | f m y ≠ 0})
    (hleft : ∀ m, ∀ p ∈ P, ∀ y, f m y = 0 → f m (p*y) = 0)
    (hright : ∀ m, ∀ a ∈ A m, ∀ y, f m y = 0 → f m (y*a) = 0)
    (habs : ∀ m l, m ≤ l → ∀ y, (∀ a ∈ A l, f m (y*a) = 0) → f l y = 0)
    (hT : IsClosed T) (hst : Stable P U T) (hne : ∀ m, ∃ y ∈ T, f m y ≠ 0) :
    ∃ x ∈ T, ∃ N : ℕ, ∀ m ≥ N, f m x ≠ 0 ∧
      ∀ y ∈ closure (orbit P U x) \ orbit P U x, f m y = 0 := by
  obtain ⟨x,hx,hx',m₀,hm⟩ := detect_orbit P U K T f hK hPK hloc hclosed hleft
    (fun i j hij y hz => habs i j hij y (fun a ha => hz a (hAU j ha))) hT hst hne
  obtain ⟨j,hj⟩ := support_stage P U K A x (f m₀) hP hK hPK hA hmono hcov (hloc x)
    (hclosed m₀) (hleft m₀) (hm _ le_rfl)
  refine ⟨x,hx,max m₀ j,fun m h => ⟨?_,hm _ ((le_max_left _ _).trans h)⟩⟩
  intro hz
  obtain ⟨b,hb,hn⟩ := hx' m
  apply hn
  apply habs m₀ m ((le_max_left _ _).trans h)
  intro a ha
  by_contra hne'
  obtain ⟨w,hw,p,hp,he⟩ := hj (b*a) (U.mul_mem hb (hAU m ha)) (by rwa [← mul_assoc])
  have hw' : w ∈ A m := hmono ((le_max_right _ _).trans h) hw
  have hr := hright m _ ((A m).mul_mem hw' ((A m).inv_mem ha)) x hz
  have hxb : x*b = p*(x*(w*a⁻¹)) := by
    rw [← mul_assoc,← mul_assoc,← he]
    simp only [mul_assoc,mul_inv_cancel,mul_one]
  exact hn (by rw [hxb]; exact hleft m _ hp _ hr)

theorem detect_average (P U : Subgroup D) (K T : Set D) (A : ℕ → Subgroup D)
    (w : ↥X) (R : ℕ → (↥X →ₗ[ℂ] ↥X)) (hr : ∀ m, Average ζ X (A m) (R m))
    (hP : IsClosed (P : Set D)) (hK : IsCompact K) (hPK : ∀ y, ∃ p ∈ P, ∃ k ∈ K, y = p*k)
    (hA : ∀ m, IsCompact (A m : Set D)) (hmono : Monotone A)
    (hAU : ∀ m, A m ≤ U) (hcov : ∀ u ∈ U, ∃ m, u ∈ A m)
    (hloc : ∀ x, IsLocallyClosed (orbit P U x))
    (hclosed : ∀ z : ↥X, IsClosed {y | z.val y ≠ 0})
    (hleft : ∀ z : ↥X, ∀ p ∈ P, ∀ y, z.val y = 0 → z.val (p*y) = 0)
    (hT : IsClosed T) (hst : Stable P U T) (hne : ∀ m, ∃ y ∈ T, (R m w).val y ≠ 0) :
    ∃ x ∈ T, ∃ N : ℕ, ∀ m ≥ N, (R m w).val x ≠ 0 ∧
      ∀ y ∈ closure (orbit P U x) \ orbit P U x, (R m w).val y = 0 := by
  refine detect_stage P U K T A (fun m => (R m w).val) hP hK hPK hA hmono hAU hcov hloc
    (fun m => hclosed _) (fun m => hleft _) ?_ ?_ hT hst hne
  · intro m a ha y hy
    rw [(hr m).eigen _ _ ha,hy,mul_zero]
  · exact fun i j hij y => (hr j).vanish_mono (hr i) (hmono hij) w y

end IT

namespace IT

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {X : Submodule ℂ (G → ℂ)} {P U H : Subgroup G} {ζ : G → ℂ}
    {A : ℕ → Subgroup G} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}

theorem kill_orbit_point (ρ : G →* Module.End ℂ V) (F : ↥X →ₗ[ℂ] V)
    (hx : ∀ x : ↥X, ∀ a : G, ∃ y : ↥X, (∀ h, y.val h = x.val (h*a)) ∧ F y = ρ a (F x))
    (hleft : ∀ x : ↥X, ∀ p ∈ P, ∀ a, x.val a = 0 → x.val (p*a) = 0)
    (havg : ∀ m, Average ζ X (A m) (R m))
    (hAU : ∀ m, A m ≤ U) (hmono : Monotone A)
    (hc : ∀ h ∈ H, ∀ u ∈ U, h*u*h⁻¹ ∈ U ∧ ζ (h*u*h⁻¹) = ζ u)
    (ht : ∀ h ∈ H, ∀ i, ∃ j, ∀ a ∈ A i, h*a*h⁻¹ ∈ A j)
    (w : G) (x : ↥X) (h : G) (hh : h ∈ H) (y : ↥X) (hy : ∀ a, y.val a = x.val (a*h))
    (i : ℕ) (hi : ∀ u ∈ U, (R i y).val (w*u) = 0) :
    ∃ j : ℕ, ∀ l ≥ j, ∀ p ∈ P, ∀ u ∈ U, (R l x).val (p*w*h*u) = 0 := by
  obtain ⟨j,hj⟩ := ht _ (H.inv_mem hh) i
  obtain ⟨z,hz,_⟩ := hx (R i y) h⁻¹
  refine ⟨j,fun l hl p hp u hu => ?_⟩
  have he : R l z = R l x := by
    apply (havg l).move (havg i) ρ F hx h⁻¹ _ y x z _ hz
    · intro a ha
      exact ⟨hmono hl (hj _ ha),(hc _ (H.inv_mem hh) _ (hAU i ha)).2⟩
    · intro a
      rw [hy,inv_mul_cancel_right]
  rw [← he]
  apply (havg l).zero
  intro a ha
  rw [hz]
  have hv := (hc h hh (u*a) (U.mul_mem hu (hAU l ha))).1
  simpa only [mul_assoc] using hleft _ p hp _ (hi _ hv)

theorem kernel_from_orbits (ρ : G →* Module.End ℂ V) (F : ↥X →ₗ[ℂ] V)
    (hx : ∀ x : ↥X, ∀ a : G, ∃ y : ↥X, (∀ h, y.val h = x.val (h*a)) ∧ F y = ρ a (F x))
    (hleft : ∀ x : ↥X, ∀ p ∈ P, ∀ a, x.val a = 0 → x.val (p*a) = 0)
    (havg : ∀ m, Average ζ X (A m) (R m)) (hAU : ∀ m, A m ≤ U) (hmono : Monotone A)
    (hc : ∀ h ∈ H, ∀ u ∈ U, h*u*h⁻¹ ∈ U ∧ ζ (h*u*h⁻¹) = ζ u)
    (ht : ∀ h ∈ H, ∀ i, ∃ j, ∀ a ∈ A i, h*a*h⁻¹ ∈ A j)
    (w : G) (x : ↥X)
    (hdet : F x ∉ relations ρ U ζ → ∃ p ∈ P, ∃ h ∈ H, ∃ u ∈ U,
      ∃ N : ℕ, ∀ m ≥ N, (R m x).val (p*w*h*u) ≠ 0)
    (hz : ∀ h ∈ H, ∀ y : ↥X, (∀ a, y.val a = x.val (a*h)) →
      ∃ i, ∀ u ∈ U, (R i y).val (w*u) = 0) : F x ∈ relations ρ U ζ := by
  by_contra hn
  obtain ⟨p,hp,h,hh,u,hu,N,hN⟩ := hdet hn
  obtain ⟨y,hy,_⟩ := hx x h
  obtain ⟨i,hi⟩ := hz h hh y hy
  obtain ⟨j,hj⟩ := kill_orbit_point ρ F hx hleft havg hAU hmono hc ht w x h hh y hy i hi
  exact hN (max j N) (le_max_right _ _) (hj _ (le_max_left _ _) p hp u hu)

end IT

namespace IT

def Settles (f : ℕ → ℂ) (z : ℂ) : Prop := ∃ m, ∀ n ≥ m, f n = z

theorem Settles.unique {f : ℕ → ℂ} {z y : ℂ} (hz : Settles f z) (hy : Settles f y) :
    z = y := by
  obtain ⟨m,hm⟩ := hz
  obtain ⟨n,hn⟩ := hy
  exact (hm _ (le_max_left m n)).symm.trans (hn _ (le_max_right m n))

theorem Settles.add {f g : ℕ → ℂ} {z y : ℂ} (hf : Settles f z) (hg : Settles g y) :
    Settles (f+g) (z+y) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  exact ⟨max m n,fun i hi => congrArg₂ (· + ·) (hm _ ((le_max_left _ _).trans hi))
    (hn _ ((le_max_right _ _).trans hi))⟩

theorem Settles.smul {f : ℕ → ℂ} {z : ℂ} (hf : Settles f z) (c : ℂ) :
    Settles (c • f) (c • z) := by
  obtain ⟨m,hm⟩ := hf
  exact ⟨m,fun i hi => congrArg (c • ·) (hm i hi)⟩

theorem extend_limits :
    ∃ L : (ℕ → ℂ) →ₗ[ℂ] ℂ, ∀ f z, Settles f z → L f = z := by
  let T : Submodule ℂ (ℕ → ℂ) := Submodule.ofLinearComb (R := ℂ) {f | ∃ z, Settles f z}
    ⟨0,0,0,fun _ _ => rfl⟩ (by
      rintro _ ⟨z,hz⟩ _ ⟨y,hy⟩ a b
      exact ⟨_,(hz.smul a).add (hy.smul b)⟩)
  have h (f : ↥T) : ∃ z, Settles f.val z := f.property
  choose p hp using h
  let L : ↥T →ₗ[ℂ] ℂ := {
    toFun := p
    map_add' := fun f g => (hp _).unique ((hp f).add (hp g))
    map_smul' := fun c f => (hp _).unique ((hp f).smul c) }
  obtain ⟨E,he⟩ := L.exists_extend
  refine ⟨E,fun f z hz => ?_⟩
  let x : ↥T := ⟨f,z,hz⟩
  exact (congrArg (fun e : ↥T →ₗ[ℂ] ℂ => e x) he).trans ((hp x).unique hz)

end IT

noncomputable section
namespace IT

variable {G : Type} [Group G]

structure IntegralData (w : G) (U S : Subgroup G) (ζ : G → ℂ) (X : Submodule ℂ (G → ℂ))
    (A : ℕ → Subgroup G) (R : ℕ → (↥X →ₗ[ℂ] ↥X)) : Prop where
  mono : Monotone A
  sub : ∀ i, A i ≤ U
  finite : ∀ i j, (A i).relIndex (A j) ≠ 0
  shift : TranslationStable X
  one : ζ 1 = 1
  mul : ∀ a ∈ U, ∀ b ∈ U, ζ (a*b) = ζ a * ζ b
  orbit : ∀ x : ↥X, ∀ s ∈ S, x.val (w*s) = ζ s * x.val w
  twist : ∀ i, FiniteTwist ζ X (A i)
  avg : ∀ i, Average ζ X (A i) (R i)

variable {w : G} {U S : Subgroup G} {ζ : G → ℂ} {X : Submodule ℂ (G → ℂ)}
    {A : ℕ → Subgroup G} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}

def Distribution (w : G) (U S : Subgroup G) (A : ℕ → Subgroup G)
    (R : ℕ → (↥X →ₗ[ℂ] ↥X)) (Λ : ↥X →ₗ[ℂ] ℂ) : Prop :=
  ∀ (x : ↥X) (m : ℕ), Within w U S (A m) x →
    Λ x = ratio S (A 0) (A m) * (R m x).val w

theorem IntegralData.distribution (d : IntegralData w U S ζ X A R) :
    ∃ Λ : ↥X →ₗ[ℂ] ℂ, Distribution w U S A R Λ := by
  obtain ⟨L,hL⟩ := extend_limits
  let E : ↥X →ₗ[ℂ] (ℕ → ℂ) := {
    toFun := fun x m => ratio S (A 0) (A m) * (R m x).val w
    map_add' := by
      intro x y
      funext m
      simp only [map_add,Submodule.coe_add,Pi.add_apply,mul_add]
    map_smul' := by
      intro c x
      funext m
      simp only [map_smul,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      exact mul_left_comm _ _ _ }
  refine ⟨L.comp E,fun x m hx => hL _ _ ⟨m,?_⟩⟩
  intro n hn
  change ratio S (A 0) (A n) * (R n x).val w = _
  rw [← ratio_mul S (d.mono (Nat.zero_le m)) (d.mono hn),mul_assoc,
    ratio_eval d.shift (d.avg m) (d.avg n) d.mul (d.mono hn) (d.sub n)
      (d.finite m n) d.orbit hx]

theorem Distribution.zero_iff (d : IntegralData w U S ζ X A R)
    {Λ : ↥X →ₗ[ℂ] ℂ} (hΛ : Distribution w U S A R Λ) (x : ↥X)
    (hx : BoundedAt w U S A x) :
    Λ x = 0 ↔ ∃ m, ∀ u ∈ U, (R m x).val (w*u) = 0 := by
  obtain ⟨m,hm⟩ := hx
  constructor
  · intro h
    rw [hΛ x m hm] at h
    exact ⟨m,hm.zero (d.sub m) (d.avg m) d.orbit
      ((mul_eq_zero.mp h).resolve_left (ratio_ne_zero S (d.finite _ _)))⟩
  · rintro ⟨n,hn⟩
    let l := max m n
    have hz : (R l x).val w = 0 := by
      rw [← (d.avg l).absorb (d.avg n) (d.mono (le_max_right _ _)) x]
      exact (d.avg l).zero _ _ (fun a ha => hn _ (d.sub l ha))
    rw [hΛ x l (hm.mono (d.mono (le_max_left _ _))),hz,mul_zero]

theorem ratio_eventual {b : G} {μ ν : ℂ} (hmono : Monotone A) (hf : ∀ i j, (A i).relIndex (A j) ≠ 0)
    (hs : pull b S = S) (hu : Modulus A b μ) (hd : Modulus (fun m => A m ⊓ S) b ν) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ l ≥ m, pull b (A m) ≤ A l →
      ratio S (pull b (A m)) (A l) = μ/ν * ratio S (A m) (A l) := by
  have hm : Monotone (fun i => A i ⊓ S) := fun _ _ h => inf_le_inf (hmono h) le_rfl
  obtain ⟨i,hi⟩ := hu.eventual hmono hf
  obtain ⟨j,hj⟩ := hd.eventual hm (fun m l => Subgroup.relIndex_inter_ne_zero (hf m l) S)
  refine ⟨max i j,fun m h l hl hb => ?_⟩
  have hU := hi m ((le_max_left _ _).trans h) l hl hb
  have hB : pull b (A m ⊓ S) ≤ A l ⊓ S := by
    rw [pull_inf,hs]
    exact inf_le_inf hb le_rfl
  have hS := hj m ((le_max_right _ _).trans h) l hl hB
  rw [pull_inf,hs] at hS
  unfold ratio
  rw [hU,hS,div_mul_div_comm]

end IT
end

namespace IT

variable {G : Type} [Group G] {w : G} {U S : Subgroup G} {ζ : G → ℂ}
    {X : Submodule ℂ (G → ℂ)} {A : ℕ → Subgroup G} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}

theorem FiniteTwist.mono {B C : Subgroup G} (h : FiniteTwist ζ X C)
    (hle : B ≤ C) : FiniteTwist ζ X B := by
  intro x
  apply (h x).subset
  rintro _ ⟨b,rfl⟩
  exact ⟨⟨b.val,hle b.property⟩,rfl⟩

theorem IntegralData.pull_eval (d : IntegralData w U S ζ X A R) (b : G) (c : ℂ)
    (hz : ∀ a ∈ U, ζ (b*a*b⁻¹) = ζ a)
    (hi : ∀ i, ∃ j, pull b⁻¹ (A i) ≤ A j)
    (hc : ∀ z : ↥X, z.val (w*b) = c * z.val w)
    (x y : ↥X) (hy : ∀ h, y.val h = x.val (h*b))
    (m l : ℕ) (hB : pull b (A m) ≤ A l) (hs : Within w U S (pull b (A m)) x) :
    (R m y).val w = c * (ratio S (pull b (A m)) (A l) * (R l x).val w) := by
  let ρ : G →* Module.End ℂ ℂ := 1
  let F : ↥X →ₗ[ℂ] ℂ := 0
  have ht (z : ↥X) (a : G) : ∃ t : ↥X, (∀ h, t.val h = z.val (h*a)) ∧ F t = ρ a (F z) := by
    obtain ⟨t,h⟩ := d.shift z a
    exact ⟨t,h,by simp only [F,LinearMap.zero_apply,map_zero]⟩
  have hU := hB.trans (d.sub l)
  obtain ⟨Q,hQ⟩ := average ρ F ht d.one d.mul hU ((d.twist l).mono hB)
  have h₁ (a) (ha : a ∈ pull b (A m)) : b*a*b⁻¹ ∈ A m ∧ ζ (b*a*b⁻¹) = ζ a :=
    ⟨ha,hz _ (hU ha)⟩
  have h₂ (a) (ha : a ∈ A m) : b⁻¹*a*b ∈ pull b (A m) ∧ ζ (b⁻¹*a*b) = ζ a := by
    have he : b*(b⁻¹*a*b)*b⁻¹ = a := by simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]
    have hm : b⁻¹*a*b ∈ pull b (A m) := by rw [mem_pull,he];exact ha
    exact ⟨hm,(hz _ (hU hm)).symm.trans (congrArg ζ he)⟩
  obtain ⟨z,hz'⟩ := d.shift (Q x) b
  have he := (d.avg m).conjugate hQ ρ F ht b h₁ h₂ x y z hy hz'
  rw [← he,hz',hc,ratio_eval d.shift hQ (d.avg l) d.mul hB (d.sub l)
    (pull_index_ne b d.finite hi m l) d.orbit hs]

theorem Distribution.transform (d : IntegralData w U S ζ X A R)
    {Λ : ↥X →ₗ[ℂ] ℂ} (hΛ : Distribution w U S A R Λ)
    (b : G) (c μ ν : ℂ) (hs : pull b S = S)
    (hz : ∀ a ∈ U, ζ (b*a*b⁻¹) = ζ a)
    (hb : ∀ i, ∃ j, pull b (A i) ≤ A j) (hi : ∀ i, ∃ j, pull b⁻¹ (A i) ≤ A j)
    (hu : Modulus A b μ) (hd : Modulus (fun m => A m ⊓ S) b ν)
    (hc : ∀ z : ↥X, z.val (w*b) = c * z.val w)
    (x y : ↥X) (hx : BoundedAt w U S A x) (hy : BoundedAt w U S A y)
    (he : ∀ h, y.val h = x.val (h*b)) :
    Λ y = c * (μ/ν) * Λ x := by
  obtain ⟨i,hx⟩ := hx
  obtain ⟨j,hy⟩ := hy
  obtain ⟨k,hk⟩ := hi i
  obtain ⟨n,hn⟩ := ratio_eventual d.mono d.finite hs hu hd
  let m := max n (max j k)
  have hj : j ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hk' : k ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm := pull_mono b (hk.trans (d.mono hk'))
  rw [← pull_mul,inv_mul_cancel,pull_one] at hm
  obtain ⟨t,ht⟩ := hb m
  let l := max m t
  have hml : m ≤ l := le_max_left _ _
  have hl : pull b (A m) ≤ A l := ht.trans (d.mono (le_max_right _ _))
  have h := d.pull_eval b c hz hi hc x y he m l hl (hx.mono hm)
  have hr := hn m (le_max_left _ _) l hml hl
  rw [hΛ y m (hy.mono (d.mono hj)),h,hr,hΛ x l (hx.mono (hm.trans hl)),
    ← ratio_mul S (d.mono (Nat.zero_le m)) (d.mono hml)]
  ac_rfl

theorem integral (d : IntegralData w U S ζ X A R) :
    ∃ Λ : ↥X →ₗ[ℂ] ℂ,
      (∀ x : ↥X, BoundedAt w U S A x →
        (Λ x = 0 ↔ ∃ m, ∀ u ∈ U, (R m x).val (w*u) = 0)) ∧
      ∀ (b : G) (c μ ν : ℂ), pull b S = S →
        (∀ a ∈ U, ζ (b*a*b⁻¹) = ζ a) →
        (∀ i, ∃ j, pull b (A i) ≤ A j) → (∀ i, ∃ j, pull b⁻¹ (A i) ≤ A j) →
        Modulus A b μ → Modulus (fun m => A m ⊓ S) b ν →
        (∀ z : ↥X, z.val (w*b) = c * z.val w) →
        ∀ x y : ↥X, BoundedAt w U S A x → BoundedAt w U S A y →
          (∀ h, y.val h = x.val (h*b)) → Λ y = c * (μ/ν) * Λ x := by
  obtain ⟨Λ,hΛ⟩ := d.distribution
  exact ⟨Λ,hΛ.zero_iff d,hΛ.transform d⟩

end IT

namespace IT

variable {G : Type} [Group G] {w : G} {U S D B : Subgroup G} {ζ : G → ℂ}
    {X : Submodule ℂ (G → ℂ)} {A : ℕ → Subgroup G} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}

def Annihilates (w : G) (D : Subgroup G) (ζ : G → ℂ) (y : G → ℂ) : Prop :=
  ∃ (m : ℕ) (u : Fin m → G) (t : G), 0 < m ∧
    (∀ i, u i ∈ D ∧ ζ (u i) = 1) ∧ t ∈ D ∧ ζ t ≠ 1 ∧
    ∀ a ∈ D, (∑ i, y (w*(a*u i))) = ∑ i, y (w*(a*(u i*t)))

def Killed (w : G) (D : Subgroup G) (ζ : G → ℂ) (A : ℕ → Subgroup G) (y : ↥X) : Prop :=
  ∃ k : ℕ, ∀ l ≥ k, ∀ Q : ↥X →ₗ[ℂ] ↥X, Average ζ X (D ⊓ A l) Q → (Q y).val w = 0

theorem relation_zero (d : IntegralData w U S ζ X A R) (y : ↥X)
    (m : ℕ) (u : Fin m → G) (t : G) (hm : 0 < m)
    (hu : ∀ i, u i ∈ B ∧ ζ (u i) = 1) (ht : t ∈ B) (hnt : ζ t ≠ 1)
    (he : ∀ a ∈ B, (∑ i, y.val (w*(a*u i))) = ∑ i, y.val (w*(a*(u i*t))))
    (hb : B ≤ U) (Q : ↥X →ₗ[ℂ] ↥X) (hQ : Average ζ X B Q) : (Q y).val w = 0 := by
  choose z hz using fun i => d.shift.rot_mem ζ y (u i)
  choose z' hz' using fun i => d.shift.rot_mem ζ y (u i*t)
  let v := (∑ i, z i) - ζ t • (∑ i, z' i)
  have hv (a) (ha : a ∈ B) : v.val (w*a) = 0 := by
    have h (i) : (z i).val (w*a) = y.val (w*(a*u i)) := by
      rw [hz,rot,(hu i).2,inv_one,one_mul,mul_assoc]
    have h' (i) : ζ t * (z' i).val (w*a) = y.val (w*(a*(u i*t))) := by
      rw [hz',rot,d.mul _ (hb (hu i).1) _ (hb ht),(hu i).2,one_mul,
        mul_inv_cancel_left₀ (hQ.nonzero _ ht),mul_assoc]
    dsimp only [v]
    simp only [Submodule.coe_sub,Submodule.coe_smul,Submodule.coe_sum,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum,h,h',he a ha,sub_self]
  have hh (i) : Q (z i) = Q y := hQ.inv _ _ _ (hu i).1 (hz i)
  have hh' (i) : Q (z' i) = Q y := hQ.inv _ _ _ (B.mul_mem (hu i).1 ht) (hz' i)
  have h := hQ.zero v w hv
  dsimp only [v] at h
  simp only [map_sub,map_smul,map_sum,hh,hh',Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Submodule.coe_sub,Submodule.coe_smul,Submodule.coe_smul_of_tower,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,nsmul_eq_mul] at h
  rw [← one_sub_mul] at h
  have hn : 1 - ζ t ≠ 0 := sub_ne_zero.mpr (Ne.symm hnt)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)).resolve_left
    (Nat.cast_ne_zero.mpr hm.ne')

theorem killed_generator (d : IntegralData w U S ζ X A R) (hDU : D ≤ U)
    (hcov : ∀ u ∈ U, ∃ m, u ∈ A m) (y : ↥X) (hy : Annihilates w D ζ y.val) :
    Killed w D ζ A y := by
  obtain ⟨m,u,t,hm,hu,ht,hnt,he⟩ := hy
  choose k hk using fun i => hcov _ (hDU (hu i).1)
  obtain ⟨j,hj⟩ := hcov t (hDU ht)
  refine ⟨max j (Finset.univ.sup k),fun l hl Q hQ =>
    relation_zero (B := D ⊓ A l) d y m u t hm ?_ ?_ hnt (fun a ha => he a ha.1)
      (inf_le_left.trans hDU) Q hQ⟩
  · intro i
    have hi : k i ≤ l := (Finset.le_sup (f := k) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hl)
    exact ⟨⟨(hu i).1,d.mono hi (hk i)⟩,(hu i).2⟩
  · exact ⟨ht,d.mono ((le_max_left _ _).trans hl) hj⟩

theorem killed_span (d : IntegralData w U S ζ X A R) (hDU : D ≤ U)
    (hcov : ∀ u ∈ U, ∃ m, u ∈ A m) (Y : Set (G → ℂ)) (hY : X = Submodule.span ℂ Y)
    (hkill : ∀ y ∈ Y, Annihilates w D ζ y) (x : ↥X) :
    Killed w D ζ A x := by
  let Z : Submodule ℂ ↥X := Submodule.ofLinearComb (R := ℂ)
    {x | Killed w D ζ A x} ⟨0,0,fun _ _ Q _ => by rw [map_zero];rfl⟩ (by
      rintro y ⟨m,hm⟩ z ⟨n,hn⟩ a b
      refine ⟨max m n,fun l hl Q hQ => ?_⟩
      simp only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul,
        Pi.add_apply,Pi.smul_apply,hm l ((le_max_left _ _).trans hl) Q hQ,
        hn l ((le_max_right _ _).trans hl) Q hQ,smul_zero,zero_add])
  have hle : Submodule.span ℂ Y ≤ Z.map X.subtype := by
    apply Submodule.span_le.mpr
    intro y hy
    let z : ↥X := ⟨y,by rw [hY];exact Submodule.subset_span hy⟩
    exact ⟨z,killed_generator d hDU hcov z (hkill y hy),rfl⟩
  have hx' : x.val ∈ Submodule.span ℂ Y := by rw [← hY];exact x.property
  obtain ⟨z,hz,he⟩ := hle hx'
  have he' : z = x := Subtype.ext he
  exact he' ▸ hz

end IT

namespace IT

variable {G : Type} [Group G] {w : G} {U S D B : Subgroup G} {ζ : G → ℂ}
    {X : Submodule ℂ (G → ℂ)} {A : ℕ → Subgroup G} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}

theorem IntegralData.average_sub (d : IntegralData w U S ζ X A R) (j : ℕ) (h : B ≤ A j) :
    ∃ Q, Average ζ X B Q := by
  let ρ : G →* Module.End ℂ ℂ := 1
  let F : ↥X →ₗ[ℂ] ℂ := 0
  apply average ρ F _ d.one d.mul (h.trans (d.sub j)) ((d.twist j).mono h)
  intro x a
  obtain ⟨y,hy⟩ := d.shift x a
  exact ⟨y,hy,by simp only [F,LinearMap.zero_apply,map_zero]⟩

theorem IntegralData.rot_mul (d : IntegralData w U S ζ X A R)
    {a b : G} (ha : a ∈ U) (hb : b ∈ U) (x : G → ℂ) :
    rot ζ a (rot ζ b x) = rot ζ (a*b) x := by
  funext h
  simp only [rot,d.mul _ ha _ hb,mul_inv,mul_assoc]

theorem IntegralData.stab (d : IntegralData w U S ζ X A R)
    (s : G) (hs : s ∈ S) (z : ↥X) (b : G) :
    z.val (w*s*b) = ζ s * z.val (w*b) := by
  obtain ⟨t,ht⟩ := d.shift z b
  rw [← ht,d.orbit _ _ hs,ht]

theorem uniform_killed (d : IntegralData w U S ζ X A R)
    (h : ∀ y : ↥X, Killed w D ζ A y) (x : ↥X) (j : ℕ) :
    ∃ k : ℕ, ∀ l ≥ k, ∀ Q, Average ζ X (D ⊓ A l) Q →
      ∀ a ∈ A j, ∀ y : ↥X, y.val = rot ζ a x.val → (Q y).val w = 0 := by
  classical
  choose r hr using fun a : ↥(A j) => d.shift.rot_mem ζ x a.val
  have hf : (Set.range r).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    apply (d.twist j x).subset
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,(hr a).symm⟩
  let _ : Fintype ↥(Set.range r) := hf.fintype
  choose k hk using fun i : ↥(Set.range r) => h i.val
  refine ⟨Finset.univ.sup k,fun l hl Q hQ a ha y hy => ?_⟩
  let i : ↥(Set.range r) := ⟨r ⟨a,ha⟩,Set.mem_range_self _⟩
  have he : y = i.val := Subtype.ext (hy.trans (hr ⟨a,ha⟩).symm)
  rw [he]
  exact hk i l ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans hl) Q hQ

theorem terminal_push (d : IntegralData w U S ζ X A R) (hDU : D ≤ U)
    (hcomm : ∀ b ∈ D, ∀ s ∈ S, b*s = s*b) (x : ↥X) (j l : ℕ)
    (hx : Within w U S (A j) x) (Q : ↥X →ₗ[ℂ] ↥X) (hQ : Average ζ X (D ⊓ A l) Q)
    (hk : ∀ a ∈ A j, ∀ y : ↥X, y.val = rot ζ a x.val → (Q y).val w = 0)
    (a : G) (ha : a ∈ U) (y : ↥X) (hy : y.val = rot ζ a x.val) :
    (Q y).val w = 0 := by
  by_cases hz : ∀ v ∈ D ⊓ A l, y.val (w*v) = 0
  · exact hQ.zero y w hz
  push Not at hz
  obtain ⟨v,hv,hv'⟩ := hz
  have hnx : x.val (w*(v*a)) ≠ 0 := by
    intro he
    rw [hy,rot,mul_assoc,he,mul_zero] at hv'
    exact hv' rfl
  obtain ⟨s,hs,u,hu,he⟩ := hx (v*a) (U.mul_mem (hDU hv.1) ha) hnx
  have hsu : s ∈ U := by
    have h := U.mul_mem (U.mul_mem (hDU hv.1) ha) (U.inv_mem (d.sub j hu))
    rwa [he,mul_inv_cancel_right] at h
  obtain ⟨z,hz⟩ := d.shift.rot_mem ζ y v
  obtain ⟨z₀,hz₀⟩ := d.shift.rot_mem ζ x u
  have h : (Q (z-z₀)).val w = 0 := by
    apply hQ.zero
    intro b hb
    rw [Submodule.coe_sub,Pi.sub_apply,sub_eq_zero,hz,hy,d.rot_mul (hDU hv.1) ha,
      he,← d.rot_mul hsu (d.sub j hu),← hz₀,rot,mul_assoc,hcomm _ hb.1 _ hs,
      ← mul_assoc,d.stab _ hs,inv_mul_cancel_left₀ (zeta_ne d.one d.mul _ hsu)]
  rw [map_sub,hQ.inv _ _ _ hv hz,Submodule.coe_sub,Pi.sub_apply,hk _ hu _ hz₀,sub_zero] at h
  exact h

theorem terminal (d : IntegralData w U S ζ X A R) (D : Subgroup G) (hDU : D ≤ U)
    (hcomm : ∀ b ∈ D, ∀ s ∈ S, b*s = s*b) (hcov : ∀ u ∈ U, ∃ m, u ∈ A m)
    (Y : Set (G → ℂ)) (hY : X = Submodule.span ℂ Y)
    (hkill : ∀ y ∈ Y, Annihilates w D ζ y) (x : ↥X) (hx : BoundedAt w U S A x) :
    ∃ k : ℕ, ∀ m ≥ k, (R m x).val w = 0 := by
  obtain ⟨j,hx⟩ := hx
  obtain ⟨k,hk⟩ := uniform_killed d (killed_span d hDU hcov Y hY hkill) x j
  refine ⟨k,fun m hm => ?_⟩
  obtain ⟨Q,hQ⟩ := d.average_sub m (show D ⊓ A m ≤ A m from inf_le_right)
  have he := hQ.fixes (R m x) (fun a ha => (d.avg m).eigen _ _ ha.2)
  rw [← he]
  apply (d.avg m).push x (((LinearMap.proj w).comp X.subtype).comp Q) 0
  exact fun y a ha hy => terminal_push d hDU hcomm x j m hx Q hQ (hk m hm Q hQ)
    a (d.sub m ha) y hy

end IT

end LiuInert
