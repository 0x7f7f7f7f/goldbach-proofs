import Conjectures.Bsd.PortErStripZeroFree.L030

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- PlanarCrossing/Drawing/Sums.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {W T S A L : Type}

lemma finite_card_le (T : Type) [Finite T] (n : ℕ) : {R : Multiset T | R.card ≤ n}.Finite :=
  ((List.finite_length_le T n).image fun l : List T => (l : Multiset T)).subset fun R h =>
    ⟨R.toList, by simpa using h, by simp⟩

def fib [Finite T] (π : T → S) (G : Multiset S) : Finset (Multiset T) :=
  {R ∈ (finite_card_le T G.card).toFinset | R.map π = G}

@[simp] lemma mem_fib [Finite T] {π : T → S} {G R} : R ∈ fib π G ↔ R.map π = G := by
  simp only [fib, mem_filter, and_iff_right_iff_imp]; rintro rfl; simp

lemma sum_fib [Fintype T] [CommSemiring A] (π : T → S) (w : T → A) {G : Multiset S} (h : G.Nodup) :
    ∑ R ∈ fib π G, (R.map w).prod = (G.map fun s => ∑ t, if π t = s then w t else 0).prod := by
  induction G using Multiset.induction with
  | empty => rw [show fib π 0 = {0} by ext; simp]; simp
  | cons s G ih =>
    rw [Multiset.nodup_cons] at h
    rw [Multiset.map_cons, Multiset.prod_cons, ← ih h.2, ← sum_filter, sum_mul_sum, ← sum_product']
    refine (sum_bij (fun p _ => p.1 ::ₘ p.2) (fun p hp => ?_) (fun p hp q hq e => ?_) (fun R hR => ?_) (by simp)).symm
    · simp at hp; simp [hp]
    · simp at hp hq
      obtain e' | e' := Multiset.mem_cons.1 (e ▸ Multiset.mem_cons_self p.1 p.2)
      · exact Prod.ext e' (by simpa [e'] using e)
      · exact (h.1 (hq.2 ▸ hp.1 ▸ Multiset.mem_map_of_mem π e')).elim
    · obtain ⟨t, ht, e1, e2⟩ := (Multiset.map_eq_cons ..).2 (mem_fib.1 hR)
      exact ⟨(t, R.erase t), by simp [e1, e2], Multiset.cons_erase ht⟩

abbrev Arr (W : Type) := AddMonoidAlgebra Series (Multiset (Port W))

def mon (D : Multiset (Port W)) : Arr W := AddMonoidAlgebra.single D 1

lemma mon_zero : mon (0 : Multiset (Port W)) = 1 := rfl

lemma mon_add (D D' : Multiset (Port W)) : mon (D + D') = mon D * mon D' := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

def close : Arr W →ₗ[Series] Series := (AddMonoidAlgebra.basis _ Series).constr ℕ fun D => if Bal D then 1 else 0

lemma close_mon (D : Multiset (Port W)) : close (mon D) = if Bal D then 1 else 0 := by
  rw [mon, ← AddMonoidAlgebra.basis_apply, close, Module.Basis.constr_basis]

def Off (X : Set W) : Submodule Series (Arr W) := .span Series (mon '' {D | ∀ d ∈ D, d.1 ∉ X})

variable {X Y : Set W} {a b c : Arr W}

lemma mon_mem {D : Multiset (Port W)} (h : ∀ d ∈ D, d.1 ∉ X) : mon D ∈ Off X := Submodule.subset_span ⟨D, h, rfl⟩

lemma off_mul (ha : a ∈ Off X) (hb : b ∈ Off X) : a * b ∈ Off X := by
  have := Submodule.mul_mem_mul ha hb
  rw [Off, Submodule.span_mul_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨_, ⟨D, h, rfl⟩, _, ⟨D', h', rfl⟩, rfl⟩
  simp only [← mon_add]
  exact mon_mem fun d hd => (Multiset.mem_add.1 hd).elim (h d) (h' d)

lemma off_prod {G : Multiset T} {f : T → Arr W} (h : ∀ t ∈ G, f t ∈ Off X) : (G.map f).prod ∈ Off X :=
  Multiset.prod_induction (· ∈ Off X) _ (fun _ _ => off_mul) (mon_mem (D := 0) (by simp))
    (Multiset.forall_mem_map_iff.2 h)

def Eqv (X : Set W) (a b : Arr W) : Prop := ∀ r ∈ Off X, close (a * r) = close (b * r)

lemma eqv_of_mon (h : ∀ D : Multiset (Port W), (∀ d ∈ D, d.1 ∉ X) → close (a * mon D) = close (b * mon D)) :
    Eqv X a b := fun r hr => by
  induction hr using Submodule.span_induction with
  | mem _ h' => obtain ⟨D, hD, rfl⟩ := h'; exact h D hD
  | zero => simp
  | add x y _ _ hx hy => simp only [mul_add, map_add, hx, hy]
  | smul s x _ hx => simp only [mul_smul_comm, map_smul, hx]

lemma Eqv.trans (h : Eqv X a b) (h' : Eqv X b c) : Eqv X a c := fun r hr => (h r hr).trans (h' r hr)

lemma Eqv.mono (h : Eqv X a b) (s : X ⊆ Y) : Eqv Y a b := fun r hr =>
  h r (Submodule.span_mono (Set.image_mono (by intro D h d hd hX; exact h d hd (s hX))) hr)

lemma Eqv.mul (h : Eqv X a b) (hc : c ∈ Off X) : Eqv X (c * a) (c * b) := fun r hr => by
  simpa only [mul_assoc, mul_left_comm c] using h _ (off_mul hc hr)

lemma eqv_prod {G : Multiset T} (nd : G.Nodup) {X : T → Set W} {a b : T → Arr W} (h : ∀ t, Eqv (X t) (a t) (b t))
    (ha : ∀ t t', t' ≠ t → a t' ∈ Off (X t)) (hb : ∀ t t', b t' ∈ Off (X t)) {r : Arr W} (hr : ∀ t, r ∈ Off (X t)) :
    close ((G.map a).prod * r) = close ((G.map b).prod * r) := by
  induction G using Multiset.induction generalizing r with
  | empty => rfl
  | cons t G ih =>
    rw [Multiset.nodup_cons] at nd
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_assoc]
    rw [h t _ (off_mul (off_prod fun t' ht' => ha t t' fun e => nd.1 (e ▸ ht')) (hr t)), mul_left_comm (b t),
      ih nd.2 fun t' => off_mul (hb t' t) (hr t'), mul_left_comm (b t)]

lemma finite_of_good {S : Box L} {ls M} (h : S.Good ls M) : (S.diagrams ls).Finite :=
  (finite_card_le _ M).subset fun R hR => (h R hR).1

lemma nodup_of_good {S : Box L} {ls M} (h : S.Good ls M) {G} (hG : G ∈ S.diagrams ls) : G.Nodup := by
  have h := (h G hG).2
  rw [Multiset.nodup_iff_ne_cons_cons]
  rintro s G rfl
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (h.linked.ne (S.ports s) (by simp))
  have := h.nodup
  simp only [Multiset.map_cons, allPorts_cons] at this
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 this).2.2 hd (Multiset.mem_add.2 (.inl hd))

def Covers (P : Box (ℕ × ℕ)) (S : Box ℕ) (π : P.Tile → S.Tile) : Prop :=
  ∃ f : P.Edge → S.Edge, ∀ t, (P.ports t).map (ren (Sum.map Prod.fst f)) = S.ports (π t)

lemma map_ren_rim {E E' : Type} (f : E → E') (ls : List (ℕ × ℕ)) :
    (outerVertex ls).map (ren (Sum.map Prod.fst f)) = outerVertex (ls.map Prod.fst) := by
  simp [outerVertex, ren, Function.comp_def]

lemma legWords_fst (b x) : (legWords b x).map Prod.fst = List.range b := by simp [legWords, Function.comp_def]

namespace Covers
variable {P : Box (ℕ × ℕ)} {S : Box ℕ} {π : P.Tile → S.Tile} {b M : ℕ}

lemma mem (h : Covers P S π) {ls R} (hR : R ∈ P.diagrams ls) : R.map π ∈ S.diagrams (ls.map Prod.fst) := by
  obtain ⟨f, h⟩ := h
  have := Bal.map hR (Sum.map Prod.fst f)
  rw [← allPorts_map] at this
  change Bal _
  simpa only [Multiset.map_cons, map_ren_rim, Multiset.map_map, Function.comp_def, h] using this

lemma good (h : Covers P S π) (hS : S.Good (List.range b) M) (x) : P.Good (legWords b x) M := fun R hR => by
  rw [← legWords_fst b x] at hS
  have := hS _ (h.mem hR)
  obtain ⟨f, h⟩ := h
  refine ⟨by simpa using this.1, isDisc_of_map _ (map_ren_rim f _) hR (fun l => by simp [mem_allPorts, P.legs]) ?_⟩
  simpa only [Multiset.map_map, Function.comp_def, h] using this.2

lemma tight (h : Covers P S π) (hS : S.Tight id b) : P.Tight Prod.fst b := fun ls R hR => by
  simpa only [List.map_id] using hS _ _ (h.mem hR)

lemma total (h : Covers P S π) (hS : S.Good (List.range b) M) (x) (w : P.Tile → Series) {ρ : (ℕ × ℕ) ⊕ P.Edge → W}
    (hρ : ρ.Injective) {Z : S.Tile → Arr W}
    (hZ : ∀ s, Z s = ∑ t, if π t = s then w t • mon ((P.ports t).map (ren ρ) : List _) else 0) :
    P.total (legWords b x) w = ∑ G ∈ (finite_of_good hS).toFinset,
      close ((G.map Z).prod * mon ((outerVertex (legWords b x)).map (ren ρ) : List _)) := by
  obtain rfl := funext hZ
  rw [Box.total, finsum_mem_eq_finite_toFinset_sum _ (finite_of_good (h.good hS x)),
    ← sum_fiberwise_of_maps_to (g := Multiset.map π) (t := (finite_of_good hS).toFinset)
      fun R hR => by simpa [legWords_fst] using h.mem ((Set.Finite.mem_toFinset _).1 hR)]
  refine sum_congr rfl fun G hG => ?_
  have pr (R : Multiset P.Tile) : (R.map fun t => w t • mon ((P.ports t).map (ren ρ) : List _)).prod =
      (R.map w).prod • mon ((allPorts (R.map P.ports)).map (ren ρ)) := by
    induction R using Multiset.induction with
    | empty => simp [mon_zero]
    | cons t R ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih, allPorts_cons, Multiset.map_add, mon_add,
        smul_mul_smul_comm, Multiset.map_coe]
  have e := sum_fib (A := Arr W) π (fun t => w t • mon (Multiset.ofList ((P.ports t).map (ren ρ))))
    (nodup_of_good hS ((Set.Finite.mem_toFinset _).1 hG))
  rw [← e, sum_mul, map_sum]
  simp only [pr, smul_mul_assoc, map_smul, ← mon_add, close_mon]
  simp only [← Multiset.map_coe, ← Multiset.map_add, balanced_map_iff hρ, smul_eq_mul, mul_ite, mul_one, mul_zero, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext R
  simp [Box.diagrams, paired_iff, add_comm, and_comm]

end Covers

end GaussianFoundations.Seed.Draw
end
end

-- PlanarCrossing/Drawing/Arrays.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {E A : Type} {bd : ℕ ⊕ E → ℕ} {l u v B : List (Port (ℕ ⊕ E))} {ys zs : List ℕ} {X : Set (ℕ ⊕ E)} {m : ℕ}

def words (bd : ℕ ⊕ E → ℕ) : List (Port (ℕ ⊕ E)) → Finset (List ℕ)
  | [] => {[]}
  | d :: l => (range (bd d.1) ×ˢ words bd l).image fun p => p.1 :: p.2

lemma mem_words : ys ∈ words bd l ↔ List.Forall₂ (fun d y => y < bd d.1) l ys := by
  induction l generalizing ys with
  | nil => simp [words]
  | cons d l ih => cases ys <;> simp [words, ih]

lemma length_of_mem (h : ys ∈ words bd l) : l.length = ys.length := (mem_words.1 h).length_eq

lemma below_of_mem (hb : ∀ e, bd e ≤ m) (h : ys ∈ words bd l) : Below m l.length ys := by
  refine ⟨(length_of_mem h).symm, ?_⟩
  rw [mem_words] at h
  induction h with
  | nil => simp
  | cons h _ ih => exact List.forall_mem_cons.2 ⟨h.trans_le (hb _), ih⟩

lemma mem_words_const (hb : ∀ d ∈ l, bd d.1 = m) : ys ∈ words bd l ↔ Below m l.length ys := by
  rw [mem_words]
  induction l generalizing ys with
  | nil => cases ys <;> simp [Below]
  | cons d l ih =>
    rw [List.forall_mem_cons] at hb
    cases ys <;> simp [Below, ih hb.2, hb.1, and_left_comm]

lemma card_words_le (hb : ∀ e, bd e ≤ m) : (words bd l).card ≤ m ^ l.length := by
  induction l with
  | nil => simp [words]
  | cons d l ih =>
    refine card_image_le.trans ?_
    rw [card_product, card_range, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hb _) ih

section
variable [AddCommMonoid A] (f : List ℕ → A)

lemma sum_words_nil : ∑ ys ∈ words bd [], f ys = f [] := by simp [words]

lemma sum_words_cons (d) : ∑ ys ∈ words bd (d :: l), f ys = ∑ y ∈ range (bd d.1), ∑ ys ∈ words bd l, f (y :: ys) := by
  rw [words, sum_image (fun p _ q _ e => by simpa [Prod.ext_iff] using e), sum_product]

lemma sum_words_append : ∑ ys ∈ words bd (u ++ v), f ys = ∑ ys ∈ words bd u, ∑ zs ∈ words bd v, f (ys ++ zs) := by
  induction u generalizing f <;> simp [sum_words_nil, sum_words_cons, *]

lemma sum_words_reverse : ∑ ys ∈ words bd (B.map mate).reverse, f ys = ∑ ys ∈ words bd B, f ys.reverse := by
  refine (sum_bijective _ List.reverse_bijective (fun ys => ?_) fun _ _ => rfl).symm
  simp [mem_words, List.forall₂_reverse_iff]

end

def lab (l : List (Port (ℕ ⊕ E))) (ys : List ℕ) : Multiset (Port ((ℕ × ℕ) ⊕ (E × ℕ))) := List.zipWith addIndex l ys

def up (X : Set (ℕ ⊕ E)) : Set ((ℕ × ℕ) ⊕ (E × ℕ)) := Sum.map Prod.fst Prod.fst ⁻¹' X

lemma labelMultiset_cons (d y) : lab (d :: l) (y :: ys) = addIndex d y ::ₘ lab l ys := rfl

lemma lab_append_eq_add (h : ys ∈ words bd u) : lab (u ++ v) (ys ++ zs) = lab u ys + lab v zs := by
  simp [lab, List.zipWith_append (length_of_mem h)]

@[simp] lemma rename_addIndex (d : Port (ℕ ⊕ E)) (y) : ren (Sum.map Prod.fst Prod.fst) (addIndex d y) = d := by
  obtain ⟨_ | _, _⟩ := d <;> rfl

lemma addIndex_mem_up (d : Port (ℕ ⊕ E)) (y) : (addIndex d y).1 ∈ up X ↔ d.1 ∈ X := by
  obtain ⟨_ | _, _⟩ := d <;> rfl

lemma map_zip (h : l.length = ys.length) : (List.zipWith addIndex l ys).map (ren (Sum.map Prod.fst Prod.fst)) = l := by
  apply List.ext_getElem <;> simp [h]

lemma mem_up_of_mem_labelMultiset (h : ∀ d ∈ l, d.1 ∈ X) : ∀ d ∈ lab l ys, d.1 ∈ up X := by
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
  rw [List.getElem_zipWith, addIndex_mem_up]
  exact h _ (List.getElem_mem _)

lemma lab_notMem_up (h : ∀ d ∈ l, d.1 ∉ X) : ∀ d ∈ lab l ys, d.1 ∉ up X := mem_up_of_mem_labelMultiset (X := Xᶜ) h

lemma lab_reverse_eq_map_mate (h : ys ∈ words bd B) : lab (B.map mate).reverse ys.reverse = (lab B ys).map mate := by
  rw [lab, ← List.reverse_zipWith (by simpa using length_of_mem h), Multiset.coe_reverse, lab, Multiset.map_coe,
    List.map_zipWith, List.zipWith_map_left]
  rfl

lemma bal_lab_add_iff_eq (nd : (B.map Prod.fst).Nodup) (hy : B.length = ys.length) (hz : B.length = zs.length) :
    Bal (lab B ys + (lab B zs).map mate) ↔ ys = zs := by
  refine ⟨fun h => ?_, fun h => h ▸ balanced_both _⟩
  induction B generalizing ys zs with
  | nil => rw [List.length_eq_zero_iff.1 hy.symm, List.length_eq_zero_iff.1 hz.symm]
  | cons d B ih =>
    obtain ⟨y, ys, rfl⟩ := List.exists_of_length_succ _ hy.symm
    obtain ⟨z, zs, rfl⟩ := List.exists_of_length_succ _ hz.symm
    rw [List.map_cons, List.nodup_cons] at nd
    have off : ∀ d' ∈ B, d'.1 ∉ ({d.1} : Set _) := fun d' h e => nd.1 (List.mem_map.2 ⟨d', h, e⟩)
    have e : lab (d :: B) (y :: ys) + (lab (d :: B) (z :: zs)).map mate =
        lab B ys + (lab B zs).map mate + ({addIndex d y} + {mate (addIndex d z)}) := by
      simp only [labelMultiset_cons, Multiset.map_cons]; simp only [← Multiset.singleton_add]; abel
    rw [e, balanced_add_iff (· ∈ up {d.1})] at h
    · rw [ih nd.2 (by simpa using hy) (by simpa using hz) h.1]
      have := h.2.mem (d := addIndex d y) (d' := mate (addIndex d y)) (by simp) rfl
      obtain ⟨_ | _, _ | _⟩ := d <;> simpa [addIndex] using this
    · intro d' hd'
      obtain hd' | hd' := Multiset.mem_add.1 hd'
      · exact lab_notMem_up off _ hd'
      · obtain ⟨d', h', rfl⟩ := Multiset.mem_map.1 hd'; exact lab_notMem_up off d' h'
    · intro d' hd'
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hd'
      obtain rfl | rfl := hd' <;> exact (addIndex_mem_up _ _).2 rfl

def arr (bd : ℕ ⊕ E → ℕ) (l : List (Port (ℕ ⊕ E))) (F : List ℕ → ℕ) : Arr ((ℕ × ℕ) ⊕ (E × ℕ)) :=
  ∑ ys ∈ words bd l, F ys • mon (lab l ys)

lemma arr_mem_off_up (h : ∀ d ∈ l, d.1 ∉ X) (F) : arr bd l F ∈ Off (up X) :=
  sum_mem fun _ _ => nsmul_mem (mon_mem (lab_notMem_up h)) _

lemma eqv_peel {A : List (Port (ℕ ⊕ E))} (nd : (B.map Prod.fst).Nodup) (hB : ∀ d ∈ B, d.1 ∈ X)
    (hl : ∀ d ∈ u ++ (A ++ v), d.1 ∉ X) {T G F : List ℕ → ℕ}
    (h : ∀ us ∈ words bd u, ∀ as ∈ words bd A, ∀ vs ∈ words bd v,
      F (us ++ (as ++ vs)) = ∑ zs ∈ words bd B, T (as ++ zs.reverse) * G (us ++ (zs ++ vs))) :
    Eqv (up X) (arr bd (A ++ (B.map mate).reverse) T * arr bd (u ++ (B ++ v)) G) (arr bd (u ++ (A ++ v)) F) := by
  refine eqv_of_mon fun D hD => ?_
  simp only [arr]
  rw [sum_mul_sum, sum_comm]
  simp only [sum_mul, smul_mul_smul_comm]
  simp only [smul_mul_assoc, map_sum, map_nsmul, ← mon_add, close_mon, sum_words_append, sum_words_reverse]
  refine sum_congr rfl fun us hu => ?_
  rw [sum_comm, sum_comm (s := words bd A)]
  refine sum_congr rfl fun vs hv => ?_
  rw [sum_comm]
  refine sum_congr rfl fun as ha => ?_
  rw [h us hu as ha vs hv, sum_smul]
  refine sum_congr rfl fun zs hz => ?_
  have key (zs') (hz' : zs' ∈ words bd B) :
      Bal (lab (A ++ (B.map mate).reverse) (as ++ zs'.reverse) + lab (u ++ (B ++ v)) (us ++ (zs ++ vs)) + D) ↔
        Bal (lab (u ++ (A ++ v)) (us ++ (as ++ vs)) + D) ∧ zs = zs' := by
    rw [← bal_lab_add_iff_eq nd (length_of_mem hz) (length_of_mem hz'), ← balanced_add_iff (· ∈ up X)]
    · simp only [lab_append_eq_add hu, lab_append_eq_add ha, lab_append_eq_add hz, lab_reverse_eq_map_mate hz']
      exact iff_of_eq (congrArg Bal (by abel))
    · exact fun d hd => (Multiset.mem_add.1 hd).elim (lab_notMem_up hl d) (hD d)
    · intro d hd
      obtain hd | hd := Multiset.mem_add.1 hd
      · exact mem_up_of_mem_labelMultiset hB _ hd
      · obtain ⟨d, h', rfl⟩ := Multiset.mem_map.1 hd; exact mem_up_of_mem_labelMultiset hB d h'
  rw [sum_eq_single_of_mem zs hz fun zs' hz' ne => by simp [key zs' hz', ne.symm]]
  simp only [key zs hz, and_true]

end GaussianFoundations.Seed.Draw
end
end

-- PlanarCrossing/Drawing/VertexSplitting.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {W L E : Type}

lemma allPorts_peel (u A v B : List (Port W)) (G : Net W) :
    allPorts ((u ++ (B ++ v)) ::ₘ (A ++ (B.map mate).reverse) ::ₘ G) =
      allPorts ((u ++ (A ++ v)) ::ₘ G) + ((B : Multiset _) + (B : Multiset (Port W)).map mate) := by
  simp only [allPorts_cons]
  simp only [← Multiset.coe_add, Multiset.coe_reverse, Multiset.map_coe]; abel

lemma mem_both {B : List (Port W)} {d : Port W} :
    d ∈ (B : Multiset _) + (B : Multiset (Port W)).map mate ↔ d.1 ∈ B.map Prod.fst := by
  obtain ⟨e, _ | _⟩ := d <;> simp [or_comm]

lemma nodup_both {B : List (Port W)} (h : (B.map Prod.fst).Nodup) :
    ((B : Multiset _) + (B : Multiset (Port W)).map mate).Nodup := by
  have nd : (B : Multiset (Port W)).Nodup := h.of_map _
  refine Multiset.nodup_add.2 ⟨nd, nd.map mate_injective, Multiset.disjoint_right.2 ?_⟩
  intro d hd hd'
  obtain ⟨d, hd₀, rfl⟩ := Multiset.mem_map.1 hd
  exact mate_ne d (List.inj_on_of_nodup_map h hd' hd₀ rfl)

lemma flat_peel {u A v B : List (Port W)} {G : Net W} (nd : (B.map Prod.fst).Nodup)
    (fr : ∀ d ∈ allPorts ((u ++ (A ++ v)) ::ₘ G), d.1 ∉ B.map Prod.fst) (h : Flat ((u ++ (A ++ v)) ::ₘ G)) :
    Flat ((u ++ (B ++ v)) ::ₘ (A ++ (B.map mate).reverse) ::ₘ G) := by
  intro f hf
  have ev : ∀ w ∈ _, flux f w = 0 := hf.even
  simp only [Multiset.forall_mem_cons, flux_append_eq_add, flux_reverse_eq, flux_map_mate] at ev
  obtain ⟨φ, h1, h2⟩ := h (fun e => if e ∈ B.map Prod.fst then 0 else f e) ⟨fun w hw => by
    refine (flux_congr_of_eq (f := fun e => if e ∈ B.map Prod.fst then 0 else f e) (g := f) fun d hd =>
      ite_eq_right (fr d (mem_allPorts.2 ⟨w, hw, hd⟩))).trans ?_
    obtain rfl | hw := Multiset.mem_cons.1 hw
    · obtain ⟨e1, e2, -⟩ := ev
      simp only [flux_append_eq_add]; clear * - e1 e2; grind
    · exact ev.2.2 w hw, fun d hd => by
    split_ifs with hB
    · rfl
    · exact hf.supp d (by rw [allPorts_peel, Multiset.mem_add, mem_both]; tauto)⟩
  replace h1 (d) (hd) : f d.1 = φ d + φ (mate d) := (ite_eq_right (fr d hd)).symm.trans (h1 d hd)
  simp only [Multiset.forall_mem_cons, turns_append] at h2
  obtain ⟨⟨a, b, tu, c, tA, tv⟩, h2⟩ := h2
  obtain ⟨ψ, tB, hψ⟩ := exists_turns f nd b
  have : b + flux f B = c := by
    have e1 := eq_add_flux_of_turns tA fun d hd => h1 d (by simp [hd])
    have e2 := ev.2.1
    clear * - e1 e2; grind
  rw [this] at tB
  let χ (d : Port W) := if d.1 ∈ B.map Prod.fst then ψ d else φ d
  have old {a w b} (t : Turns φ a w b) (hw : ∀ d ∈ w, d ∈ allPorts ((u ++ (A ++ v)) ::ₘ G)) : Turns χ a w b :=
    turns_congr t fun d hd d' e => ite_eq_right (e ▸ fr d (hw d hd))
  have new : Turns χ b B c := turns_congr tB fun d hd d' e => ite_eq_left (e ▸ List.mem_map_of_mem hd)
  refine ⟨χ, fun d hd => ?_, ?_⟩
  · rw [allPorts_peel, Multiset.mem_add, mem_both] at hd
    by_cases hB : d.1 ∈ B.map Prod.fst
    · simpa only [χ, mate_fst, hB, ite_true] using hψ d
    · simpa only [χ, mate_fst, hB, ite_false] using h1 d (hd.resolve_right hB)
  · simp only [Multiset.forall_mem_cons, turns_append]
    exact ⟨⟨a, b, old tu fun d hd => by simp [hd], c, new, old tv fun d hd => by simp [hd]⟩,
      ⟨b, c, old tA fun d hd => by simp [hd], turns_reverse new⟩,
      fun w hw => (h2 w hw).imp fun a t => old t fun d hd => mem_allPorts.2 ⟨w, by simp [hw], hd⟩⟩

lemma isDisc_peel {ls : List L} {u A v B : List (Port (L ⊕ E))} {G : Net (L ⊕ E)} (hB : B ≠ [])
    (nd : (B.map Prod.fst).Nodup) (hr : ∀ l, .inl l ∉ B.map Prod.fst)
    (fr : ∀ d ∈ allPorts ((u ++ (A ++ v)) ::ₘ G), d.1 ∉ B.map Prod.fst) (h : IsDisc ls ((u ++ (A ++ v)) ::ₘ G)) :
    IsDisc ls ((u ++ (B ++ v)) ::ₘ (A ++ (B.map mate).reverse) ::ₘ G) := by
  have ne := Multiset.forall_mem_cons.1 h.linked.ne
  refine ⟨?_, ?_, fun l => ?_, ⟨?_, fun c hc => ?_⟩, ?_⟩
  · rw [paired_iff, allPorts_cons, allPorts_peel, ← add_assoc, (balanced_both _).add_iff, ← allPorts_cons]
    exact h.paired
  · rw [allPorts_peel]
    exact Multiset.nodup_add.2 ⟨h.nodup, nodup_both nd, Multiset.disjoint_left.2 fun hd hd' => fr _ hd (mem_both.1 hd')⟩
  · rw [allPorts_peel, Multiset.mem_add, mem_both, not_or]; exact ⟨h.legs l, hr l⟩
  · simp only [Multiset.forall_mem_cons]; exact ⟨by simp [hB], by simp [hB], ne.2⟩
  · simp only [Multiset.forall_mem_cons] at hc
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hB
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ne.1
    have c1 (d) (hd : d ∈ u ++ (B ++ v)) : c d.1 ↔ c b.1 := ⟨hc.1 d hd b (by simp [hb]), hc.1 b (by simp [hb]) d hd⟩
    have hb' : mate b ∈ A ++ (B.map mate).reverse := List.mem_append_right _ (List.mem_reverse.2 (List.mem_map_of_mem hb))
    have c2 (d) (hd : d ∈ u ++ (A ++ v)) : c d.1 ↔ c b.1 := by
      by_cases hA : d ∈ A
      · exact ⟨hc.2.1 d (by simp [hA]) (mate b) hb', hc.2.1 (mate b) hb' d (by simp [hA])⟩
      · exact c1 d (by simp only [List.mem_append] at hd ⊢; clear * - hd hA; tauto)
    have sp := h.linked.spread c (Multiset.forall_mem_cons.2 ⟨fun d hd d' hd' => by rw [c2 d hd, c2 d' hd']; exact id,
      hc.2.2⟩)
    have ha' := mem_allPorts.2 ⟨_, Multiset.mem_cons_self _ G, ha⟩
    have c3 (d) (hd : d ∈ allPorts ((u ++ (B ++ v)) ::ₘ (A ++ (B.map mate).reverse) ::ₘ G)) : c d.1 ↔ c b.1 := by
      rw [allPorts_peel, Multiset.mem_add, mem_both, List.mem_map] at hd
      obtain hd | ⟨d', hd', e⟩ := hd
      · exact Iff.trans ⟨sp d hd a ha', sp a ha' d hd⟩ (c2 a ha)
      · exact e ▸ c1 d' (by simp [hd'])
    intro d hd d' hd'
    rw [c3 d hd, c3 d' hd']; exact id
  · rw [Multiset.cons_swap, Multiset.cons_swap (outerVertex ls)]
    refine flat_peel nd (fun d hd => ?_) (by rw [Multiset.cons_swap]; exact h.plane)
    rw [Multiset.cons_swap, allPorts_cons, Multiset.mem_add] at hd
    obtain hd | hd := hd
    · obtain ⟨l, -, rfl⟩ := mem_outerVertex.1 hd; exact hr l
    · exact fr d hd

end GaussianFoundations.Seed.Draw
end
end

-- PlanarCrossing/Drawing/DrawnNetworksGadget.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {E : Type} {bd : ℕ ⊕ E → ℕ} {X X' : Set (ℕ ⊕ E)} {k m : ℕ} {F G : List ℕ → ℕ}

structure PlaneDrawingGadget (bd : ℕ ⊕ E → ℕ) (X : Set (ℕ ⊕ E)) (l : List (Port (ℕ ⊕ E))) (F : List ℕ → ℕ) (k : ℕ) where
  n : ℕ
  v : Fin (n + 1) → List (Port (ℕ ⊕ E))
  table : Fin (n + 1) → List ℕ → Bool
  lt : n < k
  deg : ∀ j, (v j).length ≤ 3
  ports : ∃ I, Bal I ∧ I.Nodup ∧ (∀ d ∈ I, d.1 ∈ X) ∧ ∑ j, (v j : Multiset (Port (ℕ ⊕ E))) = (l : Multiset _) + I
  const : ∀ μ : Fin (n + 1) → ℕ, (∀ j j', ∀ d ∈ v j, d.1 ∈ X → mate d ∈ v j' → μ j = μ j') → ∀ j, μ j = μ 0
  disc : ∀ ls G, (∀ d ∈ allPorts G, d.1 ∉ X) → IsDisc ls (l ::ₘ G) → IsDisc ls (∑ j, {v j} + G)
  eqv : Eqv (up X) (∏ j, arr bd (v j) fun ys => (table j ys).toNat) (arr bd l F)

lemma PlaneDrawingGadget.step {u A v B : List (Port (ℕ ⊕ E))} (g : PlaneDrawingGadget bd X' (u ++ (B ++ v)) G k) (T : List ℕ → Bool)
    (sub : X' ⊆ X) (hr : ∀ l, .inl l ∉ X) (ne : B ≠ []) (len : A.length + B.length ≤ 3) (nd : (B.map Prod.fst).Nodup)
    (hB : ∀ d ∈ B, d.1 ∈ X ∧ d.1 ∉ X') (hl : ∀ d ∈ u ++ (A ++ v), d.1 ∉ X)
    (h : ∀ us ∈ words bd u, ∀ as ∈ words bd A, ∀ vs ∈ words bd v,
      F (us ++ (as ++ vs)) = ∑ zs ∈ words bd B, if T (as ++ zs.reverse) then G (us ++ (zs ++ vs)) else 0) :
    Nonempty (PlaneDrawingGadget bd X (u ++ (A ++ v)) F (k + 1)) := by
  obtain ⟨I, bI, nI, xI, eI⟩ := g.ports
  have hB' : ∀ e ∈ B.map Prod.fst, e ∈ X ∧ e ∉ X' := List.forall_mem_map.2 hB
  have off : ∀ d ∈ A ++ (B.map mate).reverse, d.1 ∉ X' := by
    simp only [List.forall_mem_append, List.mem_reverse, List.forall_mem_map]
    exact ⟨fun d hd h => hl d (by simp [hd]) (sub h), fun d hd => (hB d hd).2⟩
  refine ⟨g.n + 1, Fin.cons (A ++ (B.map mate).reverse) g.v, Fin.cons T g.table, Nat.succ_lt_succ g.lt,
    Fin.cases (by simpa using len) g.deg, ?_, fun μ hμ => ?_, fun ls H hH hd => ?_, ?_⟩
  · refine ⟨_, bI.add_iff.2 (balanced_both (B : Multiset _)), Multiset.nodup_add.2 ⟨nodup_both nd, nI,
      Multiset.disjoint_left.2 fun hd hd' => (hB' _ (mem_both.1 hd)).2 (xI _ hd')⟩,
      fun d hd => (Multiset.mem_add.1 hd).elim (fun hd => (hB' _ (mem_both.1 hd)).1) fun hd => sub (xI d hd), ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, eI, ← Multiset.coe_add, Multiset.coe_reverse, Multiset.map_coe]; abel
  · have c := g.const (fun j => μ j.succ) fun j j' d hd hX hd' => hμ j.succ j'.succ d hd (sub hX) hd'
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 (show b ∈ ∑ j, (g.v j : Multiset (Port (ℕ ⊕ E))) by rw [eI]; simp [hb])
    have := hμ j.succ 0 b hj (hB b hb).1 (List.mem_append_right _ (List.mem_reverse.2 (List.mem_map_of_mem hb)))
    exact Fin.cases rfl fun j' => ((c j').trans (c j).symm).trans this
  · have := g.disc ls ((A ++ (B.map mate).reverse) ::ₘ H) (fun d hd => by
        rw [allPorts_cons] at hd
        exact (Multiset.mem_add.1 hd).elim (off d) fun hd h => hH d hd (sub h))
      (isDisc_peel ne nd (fun l h => hr l (hB' _ h).1) (fun d hd h => by
        rw [allPorts_cons] at hd
        exact (Multiset.mem_add.1 hd).elim (hl d) (hH d) (hB' _ h).1) hd)
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ, Multiset.singleton_add, Multiset.cons_add, Multiset.add_cons] using this
  · rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine ((g.eqv.mul (arr_mem_off_up off _)).mono (Set.preimage_mono sub)).trans
      (eqv_peel nd (fun d hd => (hB d hd).1) hl fun us hu as ha vs hv => (h us hu as ha vs hv).trans ?_)
    exact sum_congr rfl fun zs _ => by cases T _ <;> simp

lemma split_list {α : Type} {l : List α} {i j p : ℕ} (h : l.length = i + j + p) :
    ∃ u A v, l = u ++ (A ++ v) ∧ u.length = i ∧ A.length = p ∧ v.length = j :=
  ⟨l.take i, (l.drop i).take p, (l.drop i).drop p, by rw [List.take_append_drop, List.take_append_drop], by simp; omega⟩

def freshEdgesFrom (fresh : ℕ → E) (n : ℕ) : Set (ℕ ⊕ E) := {w | ∃ j, n ≤ j ∧ .inr (fresh j) = w}

theorem nonempty_planeDrawingGadget {fresh : ℕ → E} (inj : fresh.Injective) (hb : ∀ e, bd e ≤ m) (hf : ∀ j, bd (.inr (fresh j)) = m)
    {ℓ : ℕ} (h : Plane m k ℓ F) (n : ℕ) (l : List (Port (ℕ ⊕ E))) (len : l.length = ℓ)
    (hl : ∀ d ∈ l, d.1 ∉ freshEdgesFrom fresh n) : Nonempty (PlaneDrawingGadget bd (freshEdgesFrom fresh n) l F k) := by
  have sub (n) : freshEdgesFrom fresh (n + 2) ⊆ freshEdgesFrom fresh n := fun w ⟨j, h, e⟩ => ⟨j, by omega, e⟩
  have hr (n l) : .inl l ∉ freshEdgesFrom fresh n := by simp [freshEdgesFrom]
  have mem (n j) : .inr (fresh j) ∈ freshEdgesFrom fresh n ↔ n ≤ j := by simp [freshEdgesFrom, inj.eq_iff]
  have next {n} {u A v B : List (Port (ℕ ⊕ E))} (hl : ∀ d ∈ u ++ (A ++ v), d.1 ∉ freshEdgesFrom fresh n)
      (hB : ∀ d ∈ B, d.1 ∉ freshEdgesFrom fresh (n + 2)) : ∀ d ∈ u ++ (B ++ v), d.1 ∉ freshEdgesFrom fresh (n + 2) := by
    simp only [List.forall_mem_append] at hl ⊢
    exact ⟨fun d hd h => hl.1 d hd (sub n h), hB, fun d hd h => hl.2.2 d hd (sub n h)⟩
  induction h generalizing n l with
  | @cap k F hF =>
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 len
    refine ⟨0, fun _ => [d], fun _ ys => F ys = 1, by omega, by simp, ⟨0, rfl, by simp⟩,
      fun μ _ j => congrArg μ (Fin.eq_zero j), fun ls G _ h => by simpa using h, fun r _ => ?_⟩
    congr 2
    rw [prod_const, card_univ, Fintype.card_fin, pow_one]
    simp only [arr, sum_words_cons, sum_words_nil]
    refine sum_congr rfl fun a ha => ?_
    obtain e | e := Nat.le_one_iff_eq_zero_or_eq_one.1 (hF a ((mem_range.1 ha).trans_le (hb _))) <;> simp [e]
  | @merge k i j F G t _ hF ih =>
    obtain ⟨u, A, v, rfl, rfl, hA, rfl⟩ := split_list len
    obtain ⟨g⟩ := ih (n + 2) (u ++ ([(.inr (fresh n), true)] ++ v)) (by simp; omega) (next hl (by simp [mem]))
    refine g.step (fun ys => t (ys.getD 0 0) (ys.getD 1 0) (ys.getD 2 0)) (sub n) (hr n) (by simp) (by simp [hA])
      (by simp) (by simp [mem]) hl fun us hu as ha vs hv => ?_
    have ha := below_of_mem hb ha
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (ha.1.trans hA)
    simp only [sum_words_cons, sum_words_nil, hf]
    exact hF us vs (below_of_mem hb hu) (below_of_mem hb hv) a (ha.2 a (by simp)) b (ha.2 b (by simp))
  | @split k i j F G t _ hF ih =>
    obtain ⟨u, A, v, rfl, rfl, hA, rfl⟩ := split_list len
    obtain ⟨g⟩ := ih (n + 2) (u ++ ([(.inr (fresh n), true), (.inr (fresh (n + 1)), true)] ++ v)) (by simp; omega)
      (next hl (by simp [mem]))
    refine g.step (fun ys => t (ys.getD 0 0) (ys.getD 2 0) (ys.getD 1 0)) (sub n) (hr n) (by simp) (by simp [hA])
      (by simp [inj.eq_iff]) (by simp [mem]) hl fun us hu as ha vs hv => ?_
    have ha := below_of_mem hb ha
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (ha.1.trans hA)
    simp only [sum_words_cons, sum_words_nil, hf]
    exact hF us vs (below_of_mem hb hu) (below_of_mem hb hv) a (ha.2 a (by simp))

end GaussianFoundations.Seed.Draw
end
end

-- PlanarCrossing/Drawing/TagSubstitution.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {E Tag A : Type} {bd : ℕ ⊕ E → ℕ} {X : Tag → Set (ℕ ⊕ E)} {l : Tag → List (Port (ℕ ⊕ E))}
  {N : Tag → List ℕ → ℕ} {k : Tag → ℕ} (g : ∀ τ, PlaneDrawingGadget bd (X τ) (l τ) (N τ) (k τ))

abbrev Vertex := Σ τ, Fin ((g τ).n + 1)

def vertexPorts (t : Vertex g) : List (Port (ℕ ⊕ E)) := (g t.1).v t.2

def blow (G : Multiset Tag) : Multiset (Vertex g) := G.bind fun τ => univ.val.map fun j => ⟨τ, j⟩

lemma prod_blow [CommMonoid A] (f : Vertex g → A) (G) :
    ((blow g G).map f).prod = (G.map fun τ => ∏ j, f ⟨τ, j⟩).prod := by
  simp only [blow, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]; rfl

lemma count_blow (G) (t : Vertex g) : (blow g G).count t = G.count t.1 := by
  induction G using Multiset.induction with
  | empty => rfl
  | cons τ G ih =>
    rw [blow, Multiset.cons_bind, Multiset.count_add, ← blow, ih, Multiset.count_cons, add_comm]
    congr 1
    split_ifs with h
    · subst h
      exact Multiset.count_eq_one_of_mem (univ.nodup.map fun i j e => by simpa using e)
        (Multiset.mem_map_of_mem _ (mem_univ t.2))
    · exact Multiset.count_eq_zero.2 fun ht => by obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 ht; exact h rfl

lemma blow_injective : (blow g).Injective := fun G H e => Multiset.ext' fun τ => by
  simpa only [count_blow] using congrArg (Multiset.count (⟨τ, 0⟩ : Vertex g)) e

lemma map_blow_cons (τ G) : (blow g (τ ::ₘ G)).map (vertexPorts g) = ∑ j, {(g τ).v j} + (blow g G).map (vertexPorts g) := by
  rw [blow, Multiset.cons_bind, Multiset.map_add, Multiset.map_map, ← Multiset.bind_singleton]; rfl

lemma mem_vertexPorts {t : Vertex g} {d} (h : d ∈ vertexPorts g t) : d ∈ l t.1 ∨ d.1 ∈ X t.1 := by
  obtain ⟨I, -, -, hI, e⟩ := (g t.1).ports
  have : d ∈ ∑ j, ((g t.1).v j : Multiset (Port (ℕ ⊕ E))) := Multiset.mem_sum.2 ⟨t.2, mem_univ _, h⟩
  exact (Multiset.mem_add.1 (e ▸ this)).imp id (hI d)

lemma balanced_blow (G D) : Bal (D + allPorts ((blow g G).map (vertexPorts g))) ↔ Bal (D + allPorts (G.map l)) := by
  induction G using Multiset.induction generalizing D with
  | empty => rfl
  | cons τ G ih =>
    obtain ⟨I, hI, -, -, e⟩ := (g τ).ports
    have (s : Finset (Fin ((g τ).n + 1))) : allPorts (∑ j ∈ s, {(g τ).v j}) = ∑ j ∈ s, ((g τ).v j : Multiset _) := by
      induction s using cons_induction with
      | empty => rfl
      | cons j s hj ih => rw [sum_cons, sum_cons, Multiset.singleton_add, allPorts_cons, ih]
    rw [map_blow_cons, allPorts_add, ← add_assoc, ih, this, e, Multiset.map_cons, allPorts_cons, ← hI.add_iff (D := D + (_ + allPorts _))]
    exact iff_of_eq (congrArg Bal (by abel))

variable (hX : ∀ τ τ' e, e ∈ X τ → e ∈ X τ' → τ = τ') (hl : ∀ τ τ', ∀ d ∈ l τ', d.1 ∉ X τ)
include hX hl

lemma vertexPorts_off {τ} {t : Vertex g} (ne : t.1 ≠ τ) : ∀ d ∈ vertexPorts g t, d.1 ∉ X τ := fun d hd h =>
  (mem_vertexPorts g hd).elim (fun hd => hl _ _ d hd h) fun h' => ne (hX _ _ _ h' h)

lemma count_inner {t : Vertex g} {d} (hd : d ∈ vertexPorts g t) (hx : d.1 ∈ X t.1) (R : Multiset (Vertex g)) :
    (allPorts (R.map (vertexPorts g))).count d = R.count t := by
  obtain ⟨τ, j⟩ := t
  obtain ⟨I, -, nd, -, e⟩ := (g τ).ports
  have le : ∑ j, Multiset.count d (vertexPorts g ⟨τ, j⟩) ≤ 1 := by
    rw [← Multiset.count_sum']
    simp only [vertexPorts]
    rw [e, Multiset.count_add, Multiset.count_eq_zero.2 fun h => hl _ _ d h hx, zero_add]
    exact Multiset.nodup_iff_count_le_one.1 nd d
  have pos : 0 < Multiset.count d (vertexPorts g ⟨τ, j⟩) := Multiset.count_pos.2 hd
  rw [← add_sum_erase _ _ (mem_univ j)] at le
  induction R using Multiset.induction with
  | empty => rfl
  | cons t R ih =>
    rw [Multiset.map_cons, allPorts_cons, Multiset.count_add, ih, Multiset.count_cons, add_comm]
    congr 1
    split_ifs with h
    · subst h; omega
    obtain ⟨τ', j'⟩ := t
    obtain rfl | ne := eq_or_ne τ' τ
    · exact sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase j, Multiset.count d (vertexPorts g ⟨τ', j⟩) = 0 by omega) j'
        (mem_erase.2 ⟨fun e => h (e ▸ rfl), mem_univ _⟩)
    · exact Multiset.count_eq_zero.2 fun h => vertexPorts_off g hX hl (t := ⟨τ', j'⟩) ne d h hx

lemma exists_blow [Fintype Tag] {R : Multiset (Vertex g)} {D} (hD : ∀ τ, ∀ d ∈ D, d.1 ∉ X τ)
    (h : Bal (D + allPorts (R.map (vertexPorts g)))) : ∃ G, blow g G = R := by
  refine ⟨∑ τ, Multiset.replicate (R.count ⟨τ, 0⟩) τ, Multiset.ext' fun ⟨τ, j⟩ => ?_⟩
  rw [count_blow, (g τ).const (fun j => R.count ⟨τ, j⟩) (fun j j' d hd hx hd' => ?_) j]
  · simp [Multiset.count_sum', Multiset.count_replicate]
  have := Multiset.count_map_eq_count' mate (D + allPorts (R.map (vertexPorts g))) mate_injective d
  rwa [h, Multiset.count_add, Multiset.count_add, count_inner g hX hl (t := ⟨τ, j⟩) hd hx,
    count_inner g hX hl (t := ⟨τ, j'⟩) hd' hx, Multiset.count_eq_zero.2 fun h => hD τ d h hx,
    Multiset.count_eq_zero.2 fun h => hD τ (mate d) h hx, zero_add, zero_add, eq_comm] at this

lemma isDisc_blow {ls} {G : Multiset Tag} (nd : G.Nodup) (H : Net (ℕ ⊕ E))
    (hH : ∀ τ ∈ G, ∀ d ∈ allPorts H, d.1 ∉ X τ) (h : IsDisc ls (G.map l + H)) :
    IsDisc ls ((blow g G).map (vertexPorts g) + H) := by
  induction G using Multiset.induction generalizing H with
  | empty => exact h
  | cons τ G ih =>
    rw [Multiset.nodup_cons] at nd
    rw [Multiset.forall_mem_cons] at hH
    rw [Multiset.map_cons, Multiset.cons_add] at h
    rw [map_blow_cons, add_assoc, add_left_comm]
    refine ih nd.2 _ (fun τ' hτ' d hd => ?_) ?_
    · rw [allPorts_add] at hd
      refine (Multiset.mem_add.1 hd).elim (fun hd => ?_) (hH.2 τ' hτ' d)
      obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
      obtain ⟨j, -, hv⟩ := Multiset.mem_sum.1 hv
      obtain rfl := Multiset.mem_singleton.1 hv
      exact vertexPorts_off g hX hl (t := ⟨τ, j⟩) (fun e : τ = τ' => nd.1 (e ▸ hτ')) d hd
    · rw [add_left_comm]
      refine (g τ).disc ls _ (fun d hd => ?_) h
      rw [allPorts_add] at hd
      refine (Multiset.mem_add.1 hd).elim (fun hd => ?_) (hH.1 d)
      obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
      obtain ⟨τ', -, rfl⟩ := Multiset.mem_map.1 hv
      exact hl _ _ d hd

lemma close_blow {G : Multiset Tag} (nd : G.Nodup) (c : Tag → Counter) {r} (hr : ∀ τ, r ∈ Off (up (X τ))) :
    close (((blow g G).map fun t => mono (if t.2 = 0 then c t.1 else 0) •
      arr bd (vertexPorts g t) fun ys => ((g t.1).table t.2 ys).toNat).prod * r) =
    close ((G.map fun τ => mono (c τ) • arr bd (l τ) (N τ)).prod * r) := by
  have e (τ) : ∏ j : Fin ((g τ).n + 1), mono (if j = 0 then c τ else 0) = mono (c τ) := by
    rw [Fintype.prod_eq_single 0 fun j hj => by rw [ite_eq_right hj]; rfl, ite_eq_left rfl]
  have e' (τ) (f : Fin ((g τ).n + 1) → Arr ((ℕ × ℕ) ⊕ E × ℕ)) :
      ∏ j, mono (if j = 0 then c τ else 0) • f j = mono (c τ) • ∏ j, f j := by
    simp only [Algebra.smul_def, prod_mul_distrib, ← map_prod, e]
  rw [prod_blow]
  dsimp only
  simp only [e']
  apply eqv_prod nd (X := fun τ => up (X τ)) _ _ _ hr
  · intro τ r hr
    simp only [smul_mul_assoc, map_smul, vertexPorts]
    rw [(g τ).eqv r hr]
  · intro τ τ' ne
    rw [prod_eq_multiset_prod]
    apply Submodule.smul_mem
    exact off_prod fun j _ => arr_mem_off_up (vertexPorts_off g hX hl (t := ⟨τ', j⟩) ne) _
  · intro τ τ'
    apply Submodule.smul_mem
    exact arr_mem_off_up (hl τ τ') _

end GaussianFoundations.Seed.Draw
end
end

-- PlanarCrossing/Drawing/Contraction.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {W : Type}

lemma mem_loose {G : Net W} {d : Port W} : d ∈ loose G ↔ d ∈ allPorts G ∧ mate d ∉ allPorts G := by
  simp [loose]

lemma allPorts_glue (u₁ u₂ v₁ v₂ : List (Port W)) (d : Port W) (G : Net W) :
    allPorts ((u₁ ++ d :: u₂) ::ₘ (v₁ ++ mate d :: v₂) ::ₘ G) =
      d ::ₘ mate d ::ₘ allPorts ((u₁ ++ (v₂ ++ (v₁ ++ u₂))) ::ₘ G) := by
  simp only [allPorts_cons]
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel

lemma flat_glue {u₁ u₂ v₁ v₂ : List (Port W)} {d : Port W} {G : Net W}
    (hd : ∀ d' ∈ allPorts ((u₁ ++ (v₂ ++ (v₁ ++ u₂))) ::ₘ G), d'.1 ≠ d.1)
    (h : Flat ((u₁ ++ d :: u₂) ::ₘ (v₁ ++ mate d :: v₂) ::ₘ G)) : Flat ((u₁ ++ (v₂ ++ (v₁ ++ u₂))) ::ₘ G) := by
  intro f hf
  let g := Function.update f d.1 (flux f u₁ + flux f u₂)
  have gd : g d.1 = flux f u₁ + flux f u₂ := Function.update_self ..
  have e (d') (h : d' ∈ allPorts ((u₁ ++ (v₂ ++ (v₁ ++ u₂))) ::ₘ G)) : g d'.1 = f d'.1 :=
    Function.update_of_ne (hd d' h) ..
  have e1 : flux g u₁ = flux f u₁ := flux_congr_of_eq fun d h => e d (by simp [h])
  have e2 : flux g u₂ = flux f u₂ := flux_congr_of_eq fun d h => e d (by simp [h])
  have e3 : flux g v₁ = flux f v₁ := flux_congr_of_eq fun d h => e d (by simp [h])
  have e4 : flux g v₂ = flux f v₂ := flux_congr_of_eq fun d h => e d (by simp [h])
  have ev : flux f _ = 0 := hf.even _ (Multiset.mem_cons_self ..)
  simp only [flux_append_eq_add] at ev
  obtain ⟨φ, h1, h2⟩ := h g ⟨by
    simp only [Multiset.forall_mem_cons]
    refine ⟨?_, ?_, fun v hv => ?_⟩ <;> change flux g _ = 0
    · simp only [flux_append_eq_add, flux_cons, e1, e2, gd]; clear * -; grind
    · simp only [flux_append_eq_add, flux_cons, e3, e4, mate_fst, gd]; linear_combination ev
    · have hv := Multiset.mem_cons_of_mem (b := u₁ ++ (v₂ ++ (v₁ ++ u₂))) hv
      exact (flux_congr_of_eq fun d h => e d (mem_allPorts.2 ⟨v, hv, h⟩)).trans (hf.even v hv), fun d' hd' => by
    simp only [allPorts_glue, Multiset.mem_cons, not_or] at hd'
    exact (Function.update_of_ne (fun e => (eq_or_eq_mate e).elim hd'.1 hd'.2.1) ..).trans (hf.supp _ hd'.2.2)⟩
  simp only [Multiset.forall_mem_cons, allPorts_glue, turns_append, Turns] at h1 h2
  refine ⟨φ, fun d' hd' => (e d' hd').symm.trans (h1.2.2 d' hd'), ?_⟩
  simp only [Multiset.forall_mem_cons, turns_append]
  obtain ⟨⟨a, _, t1, rfl, t2⟩, ⟨b, _, t3, rfl, t4⟩, h2⟩ := h2
  rw [mate_mate] at t4
  exact ⟨⟨a, _, t1, _, t4, _, t3, t2⟩, h2⟩

lemma flat_filter {v : List (Port W)} {G : Net W} (p : Port W → Bool) (hd : ∀ d ∈ v, d ∉ allPorts G)
    (h : Flat (v ::ₘ G)) : Flat (v.filter p ::ₘ G) := by
  intro f hf
  have z : ∀ d ∈ v, ¬ p d → f d.1 = 0 := fun d h hp => hf.supp d (by simp [hp, hd d h])
  have sub (d) (h : d ∈ allPorts (v.filter p ::ₘ G)) : d ∈ allPorts (v ::ₘ G) := by
    simp at h ⊢; tauto
  have e : flux f v = flux f (v.filter p) := by
    clear * - z
    induction v with
    | nil => rfl
    | cons d v ih =>
      rw [List.forall_mem_cons] at z
      rw [List.filter_cons]; split_ifs with hp
      · simp [ih z.2]
      · simp [ih z.2, z.1 hp]
  have ev := Multiset.forall_mem_cons.1 hf.even
  obtain ⟨φ, h1, h2⟩ := h f ⟨Multiset.forall_mem_cons.2 ⟨e.trans ev.1, ev.2⟩, fun d h => hf.supp d (mt (sub d) h)⟩
  obtain ⟨⟨a, t⟩, h2⟩ := Multiset.forall_mem_cons.1 h2
  refine ⟨φ, fun d h => h1 d (sub d h), Multiset.forall_mem_cons.2 ⟨⟨a, turns_filter p t fun d h hp => ?_⟩, h2⟩⟩
  have := (z d h hp).symm.trans (h1 d (by simp [h]))
  clear * - this; grind

lemma exists_flat (q : Net W) (z : List (Port W)) (nd : (allPorts (z ::ₘ q)).Nodup)
    (hc : ∀ q' ≤ q, q' ≠ 0 → ∃ d ∈ allPorts (z ::ₘ q), d ∉ allPorts q' ∧ mate d ∈ allPorts q') :
    ∃ v : List (Port W), (v : Multiset _) = loose (z ::ₘ q) ∧
      ∀ G, (∀ d ∈ allPorts (z ::ₘ q), d ∉ allPorts G) → Flat (z ::ₘ q + G) → Flat (v ::ₘ G) := by
  induction q using Multiset.strongInductionOn generalizing z with | _ q ih
  obtain rfl | hq := eq_or_ne q 0
  · refine ⟨z.filter fun d => mate d ∉ z, by simp [loose, allPorts], fun G hG h => flat_filter _ ?_ (by simpa using h)⟩
    exact fun d hd => hG d (mem_allPorts.2 ⟨z, by simp, hd⟩)
  obtain ⟨d, h1, h2, h3⟩ := hc q le_rfl hq
  obtain ⟨y, hy, h3⟩ := mem_allPorts.1 h3
  obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem (show d ∈ z by simpa [h2] using h1)
  obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem h3
  obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem hy
  have nd₀ := nd
  simp only [allPorts_glue, Multiset.nodup_cons, Multiset.mem_cons, not_or] at nd
  obtain ⟨v, hv, fl⟩ := ih q (Multiset.lt_cons_self ..) _ nd.2.2 fun q' hq' h0 => by
    obtain ⟨d', h1, h2⟩ := hc q' (hq'.trans (Multiset.le_cons_self ..)) h0
    have : mate d' ∈ allPorts ((u₁ ++ (v₂ ++ (v₁ ++ u₂))) ::ₘ q) := by
      obtain ⟨r, e⟩ := exists_add_of_le hq'; simp [e, h2.2]
    simp only [allPorts_glue, Multiset.mem_cons] at h1
    obtain rfl | rfl | h1 := h1
    · exact (nd.2.1 this).elim
    · rw [mate_mate] at this; exact (nd.1.2 this).elim
    · exact ⟨d', h1, h2⟩
  refine ⟨v, hv.trans ?_, fun G hG h => ?_⟩
  · refine (Multiset.Nodup.ext (nd.2.2.filter _) (nd₀.filter _)).2 fun d' => ?_
    simp only [Multiset.mem_filter, allPorts_glue, Multiset.mem_cons]
    have := mate_mate d
    have := mate_mate d'
    clear hc ih fl hv; grind
  simp only [allPorts_glue, Multiset.forall_mem_cons] at hG
  refine fl G hG.2.2 ?_
  simp only [Multiset.cons_add] at h ⊢
  refine flat_glue (fun d' hd' e => ?_) h
  rw [← Multiset.cons_add, allPorts_add, Multiset.mem_add] at hd'
  obtain rfl | rfl := eq_or_eq_mate e
  · exact hd'.elim nd.1.2 hG.1
  · exact hd'.elim nd.2.1 hG.2.1

lemma exists_exit {p q : Net W} (h : Linked (p + q)) (nd : (allPorts (p + q)).Nodup) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ d ∈ allPorts p, d ∉ allPorts q ∧ mate d ∈ allPorts q := by
  rw [allPorts_add, Multiset.nodup_add, Multiset.disjoint_left] at nd
  by_contra! hn
  have no (d) (hd : d ∈ allPorts p) : ¬ ∃ d' ∈ allPorts q, d'.1 = d.1 := by
    rintro ⟨d', hd', e⟩
    obtain rfl | rfl := eq_or_eq_mate e
    exacts [nd.2.2 hd hd', hn d hd (nd.2.2 hd) hd']
  obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hp
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero hq
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (h.ne u (by simp [hu]))
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (h.ne v (by simp [hv]))
  have ha := mem_allPorts.2 ⟨u, hu, ha⟩
  have hb := mem_allPorts.2 ⟨v, hv, hb⟩
  refine no a ha (h.spread (fun e => ∃ d' ∈ allPorts q, d'.1 = e) (fun w hw d hd d' hd' hc => ?_) b (by simp [hb]) a
    (by simp [ha]) ⟨b, hb, rfl⟩)
  obtain hw | hw := Multiset.mem_add.1 hw
  · exact (no d (mem_allPorts.2 ⟨w, hw, hd⟩) hc).elim
  · exact ⟨d', mem_allPorts.2 ⟨w, hw, hd'⟩, rfl⟩

lemma isDisc_contract {E : Type} {ls : List ℕ} {p G : Net (ℕ ⊕ E)} {v : List (Port (ℕ ⊕ E))}
    (hv : (v : Multiset _) = loose p) (hls : ls ≠ []) (hp : p ≠ 0) (h : IsDisc ls (p + G))
    (fl : Flat (outerVertex ls ::ₘ v ::ₘ G)) : IsDisc ls (v ::ₘ G) := by
  have nd := h.nodup
  rw [allPorts_add, Multiset.nodup_add, Multiset.disjoint_left] at nd
  have mem (d) : d ∈ v ↔ d ∈ allPorts p ∧ mate d ∉ allPorts p := by rw [← mem_loose, ← hv]; rfl
  obtain ⟨I, hI, e⟩ : ∃ I, Bal I ∧ allPorts (p + G) = allPorts (v ::ₘ G) + I := by
    refine ⟨(allPorts p).filter fun d => mate d ∈ allPorts p, ?_, ?_⟩
    · refine (Multiset.Nodup.ext ((nd.1.filter _).map mate_injective) (nd.1.filter _)).2 fun d => ?_
      conv_lhs => rw [← mate_mate d, Multiset.mem_map_of_injective mate_injective]
      simp [and_comm]
    · rw [allPorts_add, allPorts_cons, hv, add_right_comm, add_comm (loose p)]
      congr 1
      convert (Multiset.filter_add_not (fun d => mate d ∈ allPorts p) (allPorts p)).symm using 2
      unfold loose; congr
  have sub (d) (hd : d ∈ allPorts (v ::ₘ G)) : d ∈ allPorts (p + G) := e ▸ Multiset.mem_add.2 (.inl hd)
  refine ⟨?_, (Multiset.nodup_add.1 (e ▸ h.nodup)).1, fun l hl => h.legs l (sub _ hl), ⟨?_, fun c hc => ?_⟩, fl⟩
  · have := h.paired
    rwa [paired_iff, allPorts_cons, e, ← add_assoc, hI.add_iff, ← allPorts_cons] at this
  · refine Multiset.forall_mem_cons.2 ⟨?_, fun w hw => h.linked.ne w (by simp [hw])⟩
    obtain rfl | hG := eq_or_ne G 0
    · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hls
      have := Bal.mem h.paired (d := (.inl l, false)) (d' := (.inl l, true)) (by simp [mem_outerVertex, hl]) rfl
      exact List.ne_nil_of_mem ((mem (.inl l, true)).2 ⟨by simpa [mem_outerVertex] using this, by simpa using h.legs l⟩)
    · obtain ⟨d, h1, -, h2⟩ := exists_exit h.linked h.nodup hp hG
      exact List.ne_nil_of_mem ((mem d).2 ⟨h1, fun h => nd.2.2 h h2⟩)
  rw [Multiset.forall_mem_cons] at hc
  let c' (e : ℕ ⊕ E) : Prop := if ∃ d ∈ allPorts p, d.1 = e then ∃ d ∈ v, c d.1 else c e
  have inp (d) (hd : d ∈ allPorts p) : c' d.1 = ∃ d ∈ v, c d.1 := ite_eq_left ⟨d, hd, rfl⟩
  have inv (d) (hd : d ∈ v) : c' d.1 ↔ c d.1 := by
    rw [inp d ((mem d).1 hd).1]
    exact ⟨fun ⟨d', h1, h2⟩ => hc.1 d' h1 d hd h2, fun h => ⟨d, hd, h⟩⟩
  have same (d) (hd : d ∈ allPorts (v ::ₘ G)) : c' d.1 ↔ c d.1 := by
    rw [allPorts_cons, Multiset.mem_add] at hd
    obtain hd | hd := hd
    · exact inv d hd
    by_cases ex : ∃ d' ∈ allPorts p, d'.1 = d.1
    · obtain ⟨d', h1, e⟩ := ex
      obtain rfl | rfl := eq_or_eq_mate e
      · exact (nd.2.2 h1 hd).elim
      · exact inv (mate d) ((mem _).2 ⟨h1, fun h => nd.2.2 h (by simpa using hd)⟩)
    · exact iff_of_eq (ite_eq_right ex)
  intro d hd d' hd'
  rw [← same d hd, ← same d' hd']
  refine h.linked.spread c' (fun w hw d hd d' hd' => ?_) d (sub _ hd) d' (sub _ hd')
  obtain hw | hw := Multiset.mem_add.1 hw
  · rw [inp d (mem_allPorts.2 ⟨w, hw, hd⟩), inp d' (mem_allPorts.2 ⟨w, hw, hd'⟩)]; exact id
  · rw [same d (mem_allPorts.2 ⟨w, by simp [hw], hd⟩), same d' (mem_allPorts.2 ⟨w, by simp [hw], hd'⟩)]
    exact hc.2 w hw d hd d' hd'

theorem contract : ContractClaim := by
  intro E p
  by_cases ok : p ≠ 0 ∧ Linked p ∧ (allPorts p).Nodup
  swap
  · exact ⟨(loose p).toList, Multiset.coe_toList _, fun ls G _ h1 h2 h =>
      (ok ⟨h1, h2, (Multiset.nodup_add.1 (allPorts_add p G ▸ h.nodup)).1⟩).elim⟩
  obtain ⟨hp, hl, nd⟩ := ok
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hp
  obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem hz
  obtain ⟨v, hv, fl⟩ := exists_flat q z nd fun q' hq' h0 => by
    obtain ⟨r, rfl⟩ := exists_add_of_le hq'
    rw [add_comm, ← Multiset.cons_add] at hl nd ⊢
    obtain ⟨d, h1, h2⟩ := exists_exit hl nd (by simp) h0
    exact ⟨d, by rw [allPorts_add]; exact Multiset.mem_add.2 (.inl h1), h2⟩
  refine ⟨v, hv, fun ls G hls _ _ h => isDisc_contract hv hls hp h ?_⟩
  rw [Multiset.cons_swap]
  refine fl _ (fun d hd hd' => ?_) (by rw [Multiset.add_cons]; exact h.plane)
  rw [allPorts_cons, Multiset.mem_add] at hd'
  obtain hd' | hd' := hd'
  · obtain ⟨l, -, rfl⟩ := mem_outerVertex.1 hd'
    exact h.legs l (by rw [allPorts_add]; exact Multiset.mem_add.2 (.inl hd))
  · exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 (allPorts_add _ G ▸ h.nodup)).2.2 hd hd'

end GaussianFoundations.Seed.Draw
end
end

-- PlanarCrossing/Drawing/Main.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Draw

private theorem sum_blow_vertices {E Tag A : Type} [AddCommMonoid A] {bd : ℕ ⊕ E → ℕ}
    {X : Tag → Set (ℕ ⊕ E)} {l : Tag → List (Port (ℕ ⊕ E))}
    {N : Tag → List ℕ → ℕ} {k : Tag → ℕ} (g : ∀ τ, PlaneDrawingGadget bd (X τ) (l τ) (N τ) (k τ))
    (f : Vertex g → A) (G) :
    ((blow g G).map f).sum = (G.map fun τ => ∑ j, f ⟨τ, j⟩).sum := by
  simp only [blow, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map]; rfl

abbrev fill (S : Box ℕ) (bd : ℕ ⊕ S.Edge → ℕ) (T : S.Tile → List ℕ → Bool) : Box (ℕ × ℕ) where
  Edge := S.Edge × ℕ
  Tile := Σ s, ↥({ys ∈ words bd (S.ports s) | T s ys} : Finset _)
  ports t := List.zipWith addIndex (S.ports t.1) t.2
  legs t l h := S.legs t.1 l.1 <| by
    rw [← map_zip (length_of_mem (mem_filter.1 t.2.2).1)]; exact List.mem_map_of_mem h

section
variable (S : Box ℕ) (bd : ℕ ⊕ S.Edge → ℕ) (T : S.Tile → List ℕ → Bool) {b M m : ℕ}

lemma covers_fill : Covers (fill S bd T) S Sigma.fst :=
  ⟨Prod.fst, fun t => map_zip (length_of_mem (mem_filter.1 t.2.2).1)⟩

lemma covers_expand (m : ℕ) : Covers (S.expand m) S Sigma.fst :=
  ⟨Prod.fst, fun t => map_zip (by rw [List.length_map, t.2.2])⟩

lemma sum_sigma_fst {ι A : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)] [AddCommMonoid A] (i : ι)
    (f : Sigma κ → A) : (∑ t, if t.1 = i then f t else 0) = ∑ j, f ⟨i, j⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j hj => by simp [hj]]; simp

lemma total_fill (hS : S.Good (List.range b) M) (w : S.Tile → Series) (x) :
    (fill S bd T).total (legWords b x) (fun t => w t.1) = ∑ G ∈ (finite_of_good hS).toFinset,
      close ((G.map fun s => w s • arr bd (S.ports s) fun ys => (T s ys).toNat).prod *
        mon (.ofList (outerVertex (legWords b x)))) := by
  have e {W} (l : List (Port W)) : l.map (ren id) = l := List.map_id l
  refine ((covers_fill S bd T).total hS x _ Function.injective_id fun s => ?_).trans (by rw [e])
  refine Eq.trans ?_ (sum_sigma_fst s _).symm
  simp only [e]
  refine Eq.trans ?_ (sum_coe_sort _ fun ys => w s • mon (lab (S.ports s) ys)).symm
  rw [arr, smul_sum, sum_filter]
  exact sum_congr rfl fun ys _ => by cases T s ys <;> simp

lemma contraction_eq {E : Type} {f : S.Edge → E} (hf : f.Injective) (bd : ℕ ⊕ E → ℕ)
    (hb : ∀ e, bd (Sum.map id f e) = m) (hS : S.Good (List.range b) M) (F : S.Tile → List ℕ → Series) (x) :
    S.contraction m F b x = ∑ G ∈ (finite_of_good hS).toFinset,
      close ((G.map fun s => ∑ ys ∈ words bd ((S.ports s).map (ren (Sum.map id f))),
        F s ys • mon (lab ((S.ports s).map (ren (Sum.map id f))) ys)).prod *
        mon (.ofList (outerVertex (legWords b x)))) := by
  let ρ : (ℕ × ℕ) ⊕ S.Edge × ℕ → (ℕ × ℕ) ⊕ E × ℕ := Sum.map id (Prod.map f id)
  have hρ : ρ.Injective := Function.injective_id.sumMap (hf.prodMap Function.injective_id)
  have er : (outerVertex (legWords b x)).map (ren ρ) = outerVertex (legWords b x) := by simp [outerVertex, ren, ρ, Function.comp_def]
  have el (l ys) : (List.zipWith addIndex l ys).map (ren ρ) = List.zipWith addIndex (l.map (ren (Sum.map id f))) ys := by
    rw [List.map_zipWith, List.zipWith_map_left]
    congr; funext d y; obtain ⟨_ | _, _⟩ := d <;> rfl
  rw [← er]
  refine (covers_expand S m).total hS x _ hρ fun s => ?_
  refine Eq.trans (Eq.symm ?_) (sum_sigma_fst (κ := fun s => List.Vector (Fin m) (S.ports s).length) s _).symm
  have mem (ys) : ys ∈ words bd ((S.ports s).map (ren (Sum.map id f))) ↔ Below m (S.ports s).length ys := by
    rw [mem_words_const (List.forall_mem_map.2 fun d _ => hb d.1), List.length_map]
  refine sum_bij (fun v _ => v.1.map Fin.val)
    (fun v _ => (mem _).2 ⟨by rw [List.length_map, v.2], List.forall_mem_map.2 fun i _ => i.2⟩)
    (fun v _ v' _ e => Subtype.ext (Fin.val_injective.list_map e)) (fun ys hy => ?_) fun v _ => ?_
  · obtain ⟨len, lt⟩ := (mem _).1 hy
    lift ys to List (Fin m) using lt
    exact ⟨⟨ys, by simpa using len⟩, mem_univ _, rfl⟩
  · rw [lab, ← el]; rfl

end

theorem draw : DrawClaim := by
  intro S b M m m' K Tag _ shape count k N hb hm hmm hS hT hN
  let E := S.Edge ⊕ Tag × ℕ
  let emb : ℕ ⊕ S.Edge → ℕ ⊕ E := Sum.map id .inl
  let bd : ℕ ⊕ E → ℕ := Sum.elim (fun _ => m) (Sum.elim (fun _ => m) fun _ => m')
  let X (τ : Tag) : Set (ℕ ⊕ E) := freshEdgesFrom (fun j => .inr (τ, j)) 0
  let l (τ : Tag) := (S.ports (shape τ)).map (ren emb)
  have bd_le : ∀ e, bd e ≤ m' := by rintro (_ | _ | _); exacts [hmm, hmm, le_rfl]
  have hX (τ τ' e) : e ∈ X τ → e ∈ X τ' → τ = τ' := by rintro ⟨j, -, rfl⟩ ⟨j', -, ⟨⟩⟩; rfl
  have hl (τ τ') : ∀ d ∈ l τ', d.1 ∉ X τ := List.forall_mem_map.2 (by rintro ⟨_ | _, _⟩ - ⟨j, -, ⟨⟩⟩)
  have g (τ) : PlaneDrawingGadget bd (X τ) (l τ) (N τ) (k τ) :=
    (nonempty_planeDrawingGadget (by rintro i j ⟨⟩; rfl) bd_le (fun _ => rfl) (hN τ).2 0 (l τ) (List.length_map _) (hl τ τ)).some
  have legs (τ i) : (.inl i, false) ∉ l τ := fun h => by
    obtain ⟨⟨_ | _, _⟩, h, ⟨⟩⟩ := List.mem_map.1 h; exact S.legs _ _ h
  let S' : Box ℕ := ⟨E, Vertex g, vertexPorts g, fun t i h => (mem_vertexPorts g h).elim (legs _ _) (by rintro ⟨j, -, ⟨⟩⟩)⟩
  have paired (ls) (G : Multiset Tag) : Paired (outerVertex ls ::ₘ G.map l) ↔ G.map shape ∈ S.diagrams ls := by
    refine Iff.trans ?_ (balanced_map_iff (f := emb) (Function.injective_id.sumMap Sum.inl_injective))
    rw [← allPorts_map, Multiset.map_cons, Multiset.map_map, Multiset.map_map,
      show (outerVertex ls).map (ren emb) = outerVertex ls by simp [outerVertex, ren, emb, Function.comp_def]]
    rfl
  have dia (ls) (R : Multiset (Vertex g)) : R ∈ S'.diagrams ls ↔ ∃ G, G.map shape ∈ S.diagrams ls ∧ blow g G = R := by
    change Paired (outerVertex ls ::ₘ R.map (vertexPorts g)) ↔ _
    simp only [← paired, paired_iff, allPorts_cons, ← balanced_blow g]
    refine ⟨fun h => ?_, fun ⟨G, h, e⟩ => e ▸ h⟩
    obtain ⟨G, rfl⟩ := exists_blow g hX hl (fun τ d hd => by
      obtain ⟨i, -, rfl⟩ := mem_outerVertex.1 hd; rintro ⟨j, -, ⟨⟩⟩) h
    exact ⟨G, h, rfl⟩
  have card (G : Multiset Tag) : (blow g G).card ≤ (G.map k).sum := by
    rw [blow, Multiset.card_bind]
    exact Multiset.sum_map_le_sum_map _ _ fun τ _ => by simpa using (g τ).lt
  have good : S'.Good (List.range b) (K * M) := fun R hR => by
    obtain ⟨G, hG, rfl⟩ := (dia _ R).1 hR
    obtain ⟨h1, h2⟩ := hS _ hG
    constructor
    · refine (card G).trans ((Multiset.sum_le_card_nsmul _ K (Multiset.forall_mem_map_iff.2 fun τ _ => (hN τ).1)).trans ?_)
      rw [Multiset.card_map] at h1 ⊢
      rw [smul_eq_mul, mul_comm]; gcongr
    · let back : ℕ ⊕ E → ℕ ⊕ S.Edge := Sum.elim .inl (Sum.elim .inr fun _ => .inl 0)
      have e (τ) : (l τ).map (ren back) = S.ports (shape τ) := by
        rw [List.map_map]; exact List.map_id'' (by rintro ⟨_ | _, _⟩ <;> rfl) _
      have := isDisc_blow g hX hl (ls := List.range b) ((nodup_of_good hS hG).of_map _) 0 (by simp)
      simp only [add_zero] at this
      exact this (isDisc_of_map back (ls := List.range b) (by simp [outerVertex, ren, back, Function.comp_def])
        ((paired _ _).2 hG) (fun i => by simp [mem_allPorts, legs])
        (by simpa only [Multiset.map_map, Function.comp_def, e] using h2))
  have tight : S'.Tight id b := fun ls R hR => by obtain ⟨G, hG, -⟩ := (dia _ R).1 hR; exact hT ls _ hG
  let T (t : Vertex g) := (g t.1).table t.2
  let c (t : Vertex g) := if t.2 = 0 then count t.1 else 0
  have cov := covers_fill S' bd T
  refine ⟨fill S' bd T, fun t => c t.1, cov.good good, cov.tight tight, ?_, fun t => ⟨?_, ?_⟩, fun x R hR => ?_, fun x => ?_⟩
  · refine Fintype.card_sigma.trans_le ((sum_le_card_nsmul _ _ (m' ^ 3) fun t _ => ?_).trans (Nat.mul_le_mul_right _ ?_))
    · exact (Fintype.card_coe _).trans_le ((card_filter_le _ _).trans ((card_words_le bd_le).trans
        (Nat.pow_le_pow_right (by omega) ((g t.1).deg t.2))))
    · exact (Fintype.card_sigma (α := fun τ => Fin ((g τ).n + 1))).trans_le
        (sum_le_card_nsmul _ _ K fun τ _ => by simpa using (g τ).lt.trans_le (hN τ).1)
  · exact List.length_zipWith.trans_le ((min_le_left _ _).trans ((g t.1.1).deg t.1.2))
  · exact (ite_eq_or_eq ..).symm.imp id fun h => ⟨_, h⟩
  · obtain ⟨G, hG, e⟩ := (dia _ _).1 (cov.mem hR)
    refine ⟨G, legWords_fst b x ▸ hG, ?_, (Multiset.card_map _ R).symm.trans_le (e ▸ card G)⟩
    have := sum_blow_vertices g c G
    rw [e] at this
    exact (congrArg _ (Multiset.map_map ..).symm).trans (this.trans (congrArg _ (Multiset.map_congr rfl
      fun τ _ => (Fintype.sum_eq_single 0 fun j hj => ite_eq_right hj).trans (ite_eq_left rfl))))
  · refine (total_fill S' bd T good (fun t => mono (c t)) x).trans ?_
    rw [contraction_eq S (f := (.inl : S.Edge → E)) Sum.inl_injective bd (by rintro (_ | _) <;> rfl) hS]
    have e (s) : ∑ ys ∈ words bd ((S.ports s).map (ren (Sum.map id .inl))),
        (∑ τ, if shape τ = s then N τ ys • mono (count τ) else 0) •
          mon (lab ((S.ports s).map (ren (Sum.map id .inl))) ys) =
        ∑ τ, if shape τ = s then mono (count τ) • arr bd (l τ) (N τ) else 0 := by
      simp only [sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun τ _ => ?_
      split_ifs with h
      · subst h; rw [arr, smul_sum]; exact sum_congr rfl fun ys _ => by rw [smul_assoc, smul_comm]
      · simp
    simp only [e]
    symm
    rw [sum_congr rfl fun G hG => by
      rw [← sum_fib (A := Arr ((ℕ × ℕ) ⊕ E × ℕ)) shape (fun τ => mono (count τ) • arr bd (l τ) (N τ))
        (nodup_of_good hS ((Set.Finite.mem_toFinset _).1 hG)), sum_mul, map_sum], sum_sigma']
    have mem (p : Σ _ : Multiset S.Tile, Multiset Tag) : p ∈ (finite_of_good hS).toFinset.sigma (fib shape) ↔
        p.2.map shape ∈ S.diagrams (List.range b) ∧ p.2.map shape = p.1 := by
      rw [mem_sigma, Set.Finite.mem_toFinset, mem_fib]; exact and_congr_left fun h => h ▸ Iff.rfl
    refine sum_bij (fun p _ => blow g p.2)
      (fun p hp => (Set.Finite.mem_toFinset _).2 ((dia _ _).2 ⟨_, ((mem p).1 hp).1, rfl⟩)) (fun p hp q hq e => ?_)
      (fun R hR => ?_) fun p hp => ?_
    · have e := blow_injective g e
      exact Sigma.ext (by rw [← ((mem p).1 hp).2, ← ((mem q).1 hq).2, e]) (heq_of_eq e)
    · obtain ⟨G, hG, e⟩ := (dia _ R).1 ((Set.Finite.mem_toFinset _).1 hR)
      exact ⟨⟨G.map shape, G⟩, (mem _).2 ⟨hG, rfl⟩, e⟩
    · exact (close_blow g hX hl ((nodup_of_good hS ((mem p).1 hp).1).of_map _) count fun τ => mon_mem fun d hd => by
        obtain ⟨i, -, rfl⟩ := mem_outerVertex.1 hd; rintro ⟨j, -, ⟨⟩⟩).symm

end GaussianFoundations.Seed.Draw
end
end

-- PlanarCrossing/Packing/State.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack

structure Setup (K : ℕ) where
  S : GaloisData
  h : ℕ
  n : ℕ
  V : ℕ
  fits : S.Fits h n K V
  h_ge : 16 ≤ h
  n_ge : 16 ≤ n
  n_le : n ≤ h
  V_pos : 0 < V
  V_le : V ≤ h ^ K
  V_le' : V ≤ 2 ^ h

namespace Setup

variable {K : ℕ} (P : Setup K)

def W : ℕ := P.h ^ K + P.h ^ 4 + 1

def T : ℕ := P.V * (P.h ^ K + 1) + 4

def load (cn ci : ℕ → ℕ → ℕ) (u : ℕ) (g : ℕ → ℕ) : ℕ :=
  enc (P.h ^ 3) P.h fun j => cn u j + ∑ p ∈ range P.V, opt (ci · j) (g (6 + p))

def gains (u : ℕ) (g : ℕ → ℕ) : ℕ := g 2 + P.load P.S.node.plus P.S.item.plus u g

def losses (u : ℕ) (g : ℕ → ℕ) : ℕ := g 3 + P.load P.S.node.minus P.S.item.minus u g

def diff (a b j : ℕ) : ℕ := fld (P.h ^ 3) a j - fld (P.h ^ 3) b j

def Final (a b : ℕ) : Prop := (∀ j < P.h, fld (P.h ^ 3) b j ≤ fld (P.h ^ 3) a j) ∧ P.diff a b 0 ≤ 2 ^ P.h * P.T

def next (u : ℕ) (g : ℕ → ℕ) (c : ℕ) : ℕ :=
  if u % 2 ^ P.h + 1 = 2 ^ P.h then
    if c = 4 then P.diff (P.gains u g) (P.losses u g) 0 else if c = 5 then P.diff (P.gains u g) (P.losses u g) 1 else 0
  else if c = 0 then g 0 + ∑ p ∈ range P.V, size P.S (g (6 + p))
  else if c = 1 then max (g 1) ((range P.V).sup fun p => rank P.S (g (6 + p)))
  else if c = 2 then P.gains u g else if c = 3 then P.losses u g else if c = 4 then g 4 - P.T else 0

def IsOrderedState (u : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ j < P.V, g (6 + j) ≠ 0 → P.S.valid (g (6 + j) - 1) ∧
    g 0 + ∑ p ∈ range j, size P.S (g (6 + p)) = u % 2 ^ P.h * P.V + j ∧
    max (g 1) ((range j).sup fun p => rank P.S (g (6 + p))) ≤ P.S.key (g (6 + j) - 1)

variable (x f : ℕ → ℕ)

def raw (cn ci : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  ∑ k ∈ range i, cn (input P.h x k) j + ∑ p ∈ range (i * P.V), opt (ci · j) (f p)

def up (i : ℕ) : ℕ := enc (P.h ^ 3) P.h (P.raw x f P.S.node.plus P.S.item.plus i)

def down (i : ℕ) : ℕ := enc (P.h ^ 3) P.h (P.raw x f P.S.node.minus P.S.item.minus i)

def state (i c : ℕ) : ℕ :=
  if c = 0 then ∑ p ∈ range (i * P.V), size P.S (f p)
  else if c = 1 then (range (i * P.V)).sup fun p => rank P.S (f p)
  else if c = 2 then P.up x f i else if c = 3 then P.down x f i
  else if c = 4 then P.diff (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h)) 0 - i * P.T
  else if i = 0 then P.diff (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h)) 1 else 0

variable {P x f} {i c : ℕ} {g : ℕ → ℕ} {G : ℕ → ℕ → ℕ}

lemma input_mod (hi : i < 2 ^ P.h) : input P.h x i % 2 ^ P.h = i := by
  rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow (by omega) _)), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi]

lemma input_lt (P : Setup K) (x i) : input P.h x i < 2 ^ P.h ^ 3 := Nat.mod_lt _ (by positivity)

lemma sup_range_add (g : ℕ → ℕ) (a b : ℕ) :
    (range (a + b)).sup g = max ((range a).sup g) ((range b).sup fun p => g (a + p)) := by
  rw [range_add, sup_union, sup_map]; rfl

lemma enc_raw_add_load (cn ci) (hg : ∀ j < P.V, g (6 + j) = f (i * P.V + j)) :
    enc (P.h ^ 3) P.h (P.raw x f cn ci i) + P.load cn ci (input P.h x i) g =
      enc (P.h ^ 3) P.h (P.raw x f cn ci (i + 1)) := by
  rw [load, encode_add]
  congr 1; ext j
  rw [raw, raw, sum_range_succ, Nat.succ_mul, sum_range_add,
    sum_congr rfl fun p hp => congrArg (opt (ci · j)) (hg p (mem_range.1 hp))]
  ring

lemma gains_eq (hg : ∀ j < P.V, g (6 + j) = f (i * P.V + j)) (hs : ∀ c < 4, g c = P.state x f i c) :
    P.gains (input P.h x i) g = P.up x f (i + 1) ∧ P.losses (input P.h x i) g = P.down x f (i + 1) := by
  rw [gains, losses, hs 2 (by omega), hs 3 (by omega)]
  exact ⟨enc_raw_add_load _ _ hg, enc_raw_add_load _ _ hg⟩

lemma prefix_eq (hg : ∀ j < P.V, g (6 + j) = f (i * P.V + j)) (hs : ∀ c < 4, g c = P.state x f i c) {j : ℕ}
    (hj : j ≤ P.V) : g 0 + ∑ p ∈ range j, size P.S (g (6 + p)) = ∑ p ∈ range (i * P.V + j), size P.S (f p) ∧
    max (g 1) ((range j).sup fun p => rank P.S (g (6 + p))) = (range (i * P.V + j)).sup fun p => rank P.S (f p) := by
  rw [sum_range_add, sup_range_add, hs 0 (by omega), hs 1 (by omega)]
  exact ⟨congrArg _ (sum_congr rfl fun p hp => by rw [hg p ((mem_range.1 hp).trans_le hj)]),
    congrArg _ (sup_congr rfl fun p hp => by rw [hg p ((mem_range.1 hp).trans_le hj)])⟩

lemma state_zero (hc : c < 4) : P.state x f 0 c = 0 := by
  interval_cases c <;> simp [state, up, down, raw, enc]

lemma next_eq (hi : i < 2 ^ P.h) (hc : c < 6) (hg : ∀ j < P.V, g (6 + j) = f (i * P.V + j))
    (hs : ∀ c < 4, g c = P.state x f i c) (h4 : c = 4 → i + 1 < 2 ^ P.h → g 4 = P.state x f i 4) :
    P.next (input P.h x i) g c = P.state x f ((i + 1) % 2 ^ P.h) c := by
  rw [next, input_mod hi, (gains_eq hg hs).1, (gains_eq hg hs).2, (prefix_eq hg hs le_rfl).1,
    (prefix_eq hg hs le_rfl).2]
  by_cases h : i + 1 = 2 ^ P.h
  · rw [h, Nat.mod_self]
    by_cases h : c < 4
    · rw [state_zero h]; grind
    · interval_cases c <;> first | omega | simp [state]
  · have h' : i + 1 < 2 ^ P.h := by omega
    rw [ite_eq_right h, Nat.mod_eq_of_lt h']
    by_cases e : c = 4
    · simp [e, h4 e h', state, Nat.succ_mul, Nat.sub_sub]
    · simp [e, state, Nat.succ_mul]

lemma cycle_iff (hG : ∀ i < 2 ^ P.h, ∀ j < P.V, G i (6 + j) = f (i * P.V + j)) :
    (∀ i < 2 ^ P.h, ∀ c < 6, G ((i + 1) % 2 ^ P.h) c = P.next (input P.h x i) (G i) c) ↔
      ∀ i < 2 ^ P.h, ∀ c < 6, G i c = P.state x f i c := by
  have hJ : 0 < 2 ^ P.h := by positivity
  constructor
  · intro H
    obtain ⟨l, hl⟩ : ∃ l, l + 1 = 2 ^ P.h := ⟨2 ^ P.h - 1, by omega⟩
    have hl' : l < 2 ^ P.h := by omega
    have low : ∀ i < 2 ^ P.h, ∀ c < 4, G i c = P.state x f i c := by
      intro i
      induction i with
      | zero =>
        intro _ c hc
        have := H l hl' c (by omega)
        rw [next, input_mod hl', hl, Nat.mod_self] at this
        rw [this, state_zero hc, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
      | succ i ih =>
        intro hi c hc
        have hi' : i < 2 ^ P.h := by omega
        have := (H i hi' c (by omega)).trans (next_eq hi' (by omega) (hG i hi') (ih hi') (by omega))
        rwa [Nat.mod_eq_of_lt hi] at this
    intro i
    induction i with
    | zero =>
      intro _ c hc
      have := (H l hl' c hc).trans (next_eq hl' hc (hG l hl') (low l hl') (by omega))
      rwa [hl, Nat.mod_self] at this
    | succ i ih =>
      intro hi c hc
      have hi' : i < 2 ^ P.h := by omega
      have := (H i hi' c hc).trans (next_eq hi' hc (hG i hi') (low i hi') fun _ _ => ih hi' 4 (by omega))
      rwa [Nat.mod_eq_of_lt hi] at this
  · intro H i hi c hc
    rw [H _ (Nat.mod_lt _ hJ) c hc,
      next_eq hi hc (hG i hi) (fun c hc => H i hi c (by omega)) fun _ _ => H i hi 4 (by omega)]

lemma place_lt {j : ℕ} (hi : i < 2 ^ P.h) (hj : j < P.V) : i * P.V + j < 2 ^ P.h * P.V := by nlinarith

lemma isOrderedState_iff (hG : ∀ i < 2 ^ P.h, ∀ j < P.V, G i (6 + j) = f (i * P.V + j))
    (hs : ∀ i < 2 ^ P.h, ∀ c < 6, G i c = P.state x f i c) :
    (∀ i < 2 ^ P.h, P.IsOrderedState (input P.h x i) (G i)) ↔ Packed P.S (2 ^ P.h * P.V) f := by
  have key (Q : ℕ → Prop) : (∀ o < 2 ^ P.h * P.V, Q o) ↔ ∀ i < 2 ^ P.h, ∀ j < P.V, Q (i * P.V + j) :=
    ⟨fun h i hi j hj => h _ (place_lt hi hj), fun h o ho =>
      Nat.div_add_mod' o P.V ▸ h _ ((Nat.div_lt_iff_lt_mul P.V_pos).2 ho) _ (Nat.mod_lt _ P.V_pos)⟩
  rw [Packed, key]
  refine forall₄_congr fun i hi j hj => ?_
  have := prefix_eq (hG i hi) (fun c hc => hs i hi c (by omega)) hj.le
  rw [this.1, this.2, hG i hi j hj, input_mod hi]

lemma final_iff (hG : ∀ i < 2 ^ P.h, ∀ j < P.V, G i (6 + j) = f (i * P.V + j))
    (hs : ∀ i < 2 ^ P.h, ∀ c < 6, G i c = P.state x f i c) :
    (∀ i < 2 ^ P.h, input P.h x i % 2 ^ P.h + 1 = 2 ^ P.h →
      P.Final (P.gains (input P.h x i) (G i)) (P.losses (input P.h x i) (G i))) ↔
    P.Final (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h)) := by
  trans ∀ i < 2 ^ P.h, i + 1 = 2 ^ P.h → P.Final (P.up x f (i + 1)) (P.down x f (i + 1))
  · refine forall₂_congr fun i hi => ?_
    have := gains_eq (hG i hi) fun c hc => hs i hi c (by omega)
    rw [this.1, this.2, input_mod hi]
  obtain ⟨l, hl⟩ : ∃ l, l + 1 = 2 ^ P.h := ⟨2 ^ P.h - 1, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  exact ⟨fun h => hl ▸ h l (by omega) hl, fun h i _ e => e ▸ h⟩

end Setup

end GaussianFoundations.Seed.Pack
end
end

-- PlanarCrossing/Packing/Bounds.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack.Setup

variable {K : ℕ} {P : Setup K} {x f : ℕ → ℕ} {i j c : ℕ}

lemma raw_lt_two_pow (H : Packed P.S (2 ^ P.h * P.V) f) {cn ci : ℕ → ℕ → ℕ} (hn : ∀ u < 2 ^ P.h ^ 3, cn u j < 2 ^ P.h ^ 2)
    (hc : ∀ a, P.S.valid a → ci a j < 2 ^ P.h ^ 2) (hi : i ≤ 2 ^ P.h) : P.raw x f cn ci i j < 2 ^ P.h ^ 3 := by
  have h1 := sum_le_card_nsmul (range i) (fun k => cn (input P.h x k) j) _ fun k _ => (hn _ (input_lt P x k)).le
  have h2 := sum_le_card_nsmul (range (i * P.V)) (fun p => opt (ci · j) (f p)) (2 ^ P.h ^ 2) fun p hp => by
    unfold opt; split_ifs with fp
    · positivity
    · exact (hc _ (H p ((mem_range.1 hp).trans_le (Nat.mul_le_mul_right _ hi)) fp).1).le
  simp only [card_range, smul_eq_mul] at h1 h2
  have := P.V_le'
  have := P.h_ge
  calc _ ≤ i * 1 * 2 ^ P.h ^ 2 + i * P.V * 2 ^ P.h ^ 2 := by rw [mul_one]; exact add_le_add h1 h2
    _ ≤ 2 ^ P.h * 2 ^ P.h * 2 ^ P.h ^ 2 + 2 ^ P.h * 2 ^ P.h * 2 ^ P.h ^ 2 := by gcongr; exact Nat.one_le_two_pow
    _ = 2 ^ (P.h ^ 2 + 2 * P.h + 1) := by ring
    _ < _ := Nat.pow_lt_pow_right one_lt_two (by nlinarith [Nat.mul_le_mul_right (P.h ^ 2) this])

lemma plus_lt (H : Packed P.S (2 ^ P.h * P.V) f) (hi : i ≤ 2 ^ P.h) :
    ∀ j < P.h, P.raw x f P.S.node.plus P.S.item.plus i j < 2 ^ P.h ^ 3 := fun j hj =>
  raw_lt_two_pow H (fun u hu => (P.fits.node.count_lt u hu j hj).1) (fun a ha => (P.fits.item.count_lt a ha j hj).1) hi

lemma minus_lt (H : Packed P.S (2 ^ P.h * P.V) f) (hi : i ≤ 2 ^ P.h) :
    ∀ j < P.h, P.raw x f P.S.node.minus P.S.item.minus i j < 2 ^ P.h ^ 3 := fun j hj =>
  raw_lt_two_pow H (fun u hu => (P.fits.node.count_lt u hu j hj).2) (fun a ha => (P.fits.item.count_lt a ha j hj).2) hi

lemma tally_eq (H : Packed P.S (2 ^ P.h * P.V) f) (hj : j < P.h) : P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f) j =
    fld (P.h ^ 3) (P.up x f (2 ^ P.h)) j - fld (P.h ^ 3) (P.down x f (2 ^ P.h)) j := by
  rw [up, down, fld_encode (plus_lt H le_rfl) hj, fld_encode (minus_lt H le_rfl) hj, raw, raw, ← H.sum_items_eq_sum_range,
    ← H.sum_items_eq_sum_range]
  simp [GaloisData.systemCounterSum, Report.count, hj]
  ring

lemma diff_eq (H : Packed P.S (2 ^ P.h * P.V) f) (hj : j < P.h)
    (h0 : 0 ≤ P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f)) : P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f) j =
    P.diff (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h)) j := by
  have : (0 : ℤ) ≤ P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f) j := h0 j
  rw [tally_eq H hj] at this ⊢
  rw [diff]; omega

lemma final_iff_tally (H : Packed P.S (2 ^ P.h * P.V) f) : P.Final (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h)) ↔
    0 ≤ P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f) ∧
      P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f) 0 ≤ (2 ^ P.h * P.T : ℕ) := by
  refine (and_congr_left' ?_).trans (and_congr_right fun h0 => ?_)
  · refine forall_congr' fun j => ?_
    by_cases hj : j < P.h
    · simp [tally_eq H hj, hj]
    · simp [GaloisData.systemCounterSum, Report.count, hj]
  · rw [diff_eq H (by linarith [P.h_ge]) h0, Nat.cast_le]

lemma size_le (H : Packed P.S (2 ^ P.h * P.V) f) {p : ℕ} (hp : p < 2 ^ P.h * P.V) : size P.S (f p) ≤ 2 * 2 ^ P.h := by
  unfold size opt; split_ifs with fp
  · positivity
  · have := P.fits.item.deg_le _ (H p hp fp).1
    have := P.V_le'; have := P.V_pos
    beta_reduce; omega

lemma state_le (H : Packed P.S (2 ^ P.h * P.V) f) (hi : i ≤ 2 ^ P.h) : P.state x f i c ≤ 2 ^ P.h ^ 4 := by
  have hh := P.h_ge
  have hV := P.V_le'
  have lt {p} (hp : p ∈ range (i * P.V)) := (mem_range.1 hp).trans_le (Nat.mul_le_mul_right _ hi)
  have d (a b j) : P.diff a b j ≤ 2 ^ P.h ^ 4 := (Nat.sub_le _ _).trans ((fld_lt _ _ _).le.trans
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (by omega))))
  unfold state
  split_ifs
  · refine (sum_le_card_nsmul _ _ _ fun p hp => size_le H (lt hp)).trans ?_
    rw [card_range, smul_eq_mul]
    calc _ ≤ 2 ^ P.h * 2 ^ P.h * (2 * 2 ^ P.h) := by gcongr
      _ = 2 ^ (3 * P.h + 1) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith [Nat.pow_le_pow_left hh 3])
  · refine Finset.sup_le fun p hp => ?_
    unfold rank opt; split_ifs with fp
    · positivity
    · exact (P.fits.valid_lt _ (H p (lt hp) fp).1).2
  · exact (encoding_lt_two_pow (plus_lt H hi)).le
  · exact (encoding_lt_two_pow (minus_lt H hi)).le
  · exact (Nat.sub_le _ _).trans (d _ _ _)
  · exact d _ _ _
  · positivity

lemma prod_state (H : Packed P.S (2 ^ P.h * P.V) f) (hF : P.Final (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h))) :
    ∏ i ∈ range (2 ^ P.h), (-1 : ℝ) ^ P.state x f i 5 * 2⁻¹ ^ min P.T (P.state x f i 4) =
      weight (P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f)) := by
  have key (e J : ℕ) : ∑ i ∈ range J, min P.T (e - i * P.T) = min (J * P.T) e := by
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih, Nat.succ_mul]; omega
  have h0 := ((final_iff_tally H).1 hF).1
  have := P.h_ge
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, weight, ite_eq_left h0, diff_eq H (by omega) h0,
    diff_eq H (by omega) h0]
  simp [state, key, hF.2]

end GaussianFoundations.Seed.Pack.Setup
end
end

-- PlanarCrossing/Packing/Words.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack

def emit (R : Report) (σ : Bool) (a p : ℕ) : ℕ := if p < R.deg a ∧ R.side a p = σ then R.word a p + 1 else 0

def spread (R : Report) (V : ℕ) (σ : Bool) (f : ℕ → ℕ) (p : ℕ) : ℕ :=
  ∑ j ∈ range V, if f j ≠ 0 ∧ j ≤ p then emit R σ (f j - 1) (p - j) else 0

def slot (S : GaloisData) (h V : ℕ) (σ : Bool) (i : ℕ) (s : ℕ → ℕ) (u : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < 6 then 2 * (j + 6 * (i + 2 ^ h * s j)) + 1
  else 2 * if j - 6 < V then emit S.node σ u (j - 6) else spread S.item V σ f (j - 6 - V)

def bag (n : ℕ) (g : ℕ → ℕ) : Multiset ℕ := ∑ j ∈ range n, {g j}

variable {R : Report} {σ : Bool} {a M V w h : ℕ} {f : ℕ → ℕ} {S : GaloisData}

lemma count_bag (n z : ℕ) (g : ℕ → ℕ) : (bag n g).count z = ∑ j ∈ range n, if z = g j then 1 else 0 := by
  simp only [bag, Multiset.count_sum', Multiset.count_singleton]

lemma mem_bag {n z : ℕ} {g : ℕ → ℕ} : z ∈ bag n g ↔ ∃ j < n, z = g j := by simp [bag, Multiset.mem_sum]

lemma map_bag (n : ℕ) (g φ : ℕ → ℕ) : (bag n g).map φ = bag n fun j => φ (g j) :=
  map_sum (Multiset.mapAddMonoidHom φ) _ _

lemma card_bag (n : ℕ) (g : ℕ → ℕ) : (bag n g).card = n := by simp [bag]

def numPorts (R : Report) (w : ℕ) (σ : Bool) (a : ℕ) : ℕ := (R.ports a : Multiset (Port ℕ)).count (w, σ)

lemma count_emit (hM : R.deg a ≤ M) : (bag M (emit R σ a)).count (w + 1) = numPorts R w σ a := by
  have : (R.ports a : Multiset (Port ℕ)) = (range (R.deg a)).val.map fun j => (R.word a j, R.side a j) := rfl
  rw [numPorts, this, Multiset.count_map, count_bag, ← card_filter, ← filter_val, card_val]
  congr 1; ext p
  simp only [mem_filter, mem_range, emit, Prod.mk.injEq]
  grind

lemma count_spread (hd : ∀ j < V, f j ≠ 0 → j + R.deg (f j - 1) ≤ M)
    (hf : ∀ j < V, ∀ k < j, f j ≠ 0 → f k ≠ 0 → k + R.deg (f k - 1) ≤ j) :
    (bag M (spread R V σ f)).count (w + 1) = ∑ j ∈ range V, opt (numPorts R w σ) (f j) := by
  let g j p := if f j ≠ 0 ∧ j ≤ p then emit R σ (f j - 1) (p - j) else 0
  have key (p) : (if w + 1 = spread R V σ f p then 1 else 0) = ∑ j ∈ range V, if w + 1 = g j p then 1 else 0 := by
    change (if w + 1 = ∑ j ∈ range V, g j p then 1 else 0) = _
    by_cases h : ∃ j ∈ range V, g j p ≠ 0
    · obtain ⟨j, hj, h⟩ := h
      have : ∀ k ∈ range V, k ≠ j → g k p = 0 := fun k hk ne => by
        have := hf j (mem_range.1 hj) k
        have := hf k (mem_range.1 hk) j
        simp only [g, emit] at h ⊢
        grind
      rw [sum_eq_single_of_mem j hj this, sum_eq_single_of_mem j hj fun k hk ne => by simp [this k hk ne]]
    · push Not at h
      rw [sum_eq_zero h, sum_eq_zero fun j hj => by simp [h j hj]]; simp
  simp only [count_bag, key]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  by_cases fj : f j = 0
  · simp [g, opt, fj]
  have := hd j (mem_range.1 hj) fj
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ M by omega)
  rw [opt, ite_eq_right fj, ← count_emit (M := M) (by omega), count_bag, sum_range_add, sum_eq_zero, zero_add]
  · exact sum_congr rfl fun p _ => by simp [g, fj]
  · intro p hp; simp [g, (mem_range.1 hp).not_ge]

lemma bag_slot (i u : ℕ) (s : ℕ → ℕ) : bag (6 + (V + M)) (slot S h V σ i s u f) =
    (bag 6 fun j => j + 6 * (i + 2 ^ h * s j)).map (2 * · + 1) +
      (bag V (emit S.node σ u) + bag M (spread S.item V σ f)).map (2 * ·) := by
  rw [Multiset.map_add, map_bag, map_bag, map_bag, bag, sum_range_add, sum_range_add]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_) <;> refine sum_congr rfl fun j hj => ?_ <;> simp [slot, mem_range.1 hj]

lemma odd_even_iff (A B A' B' : Multiset ℕ) :
    A.map (2 * · + 1) + B.map (2 * ·) = A'.map (2 * · + 1) + B'.map (2 * ·) ↔ A = A' ∧ B = B' := by
  refine ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have key (A B : Multiset ℕ) (z : ℕ) : (A.map (2 * · + 1) + B.map (2 * ·)).count (2 * z) = B.count z := by
    rw [Multiset.count_add, Multiset.count_map_eq_count' (2 * ·) _ (fun _ _ => by simp), Multiset.count_eq_zero.2,
      zero_add]
    simp only [Multiset.mem_map]; omega
  obtain rfl : B = B' := Multiset.ext.2 fun z => by rw [← key A, e, key]
  exact ⟨Multiset.map_injective (fun _ _ => by simp) (add_right_cancel e), rfl⟩

lemma ext_succ {A B : Multiset ℕ} (hc : A.card = B.card) : A = B ↔ ∀ w, A.count (w + 1) = B.count (w + 1) := by
  refine ⟨by rintro rfl; simp, fun h => ?_⟩
  rcases le_total (A.count 0) (B.count 0) with h0 | h0
  · exact Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun | 0 => h0 | w + 1 => (h w).le) hc.ge
  · exact (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun | 0 => h0 | w + 1 => (h w).ge) hc.le).symm

lemma chain_iff {J : ℕ} (s s' : ℕ → ℕ → ℕ) :
    ∑ i ∈ range J, bag 6 (fun j => j + 6 * ((i + 1) % J + J * s' i j)) =
      ∑ i ∈ range J, bag 6 (fun j => j + 6 * (i + J * s i j)) ↔ ∀ i < J, ∀ c < 6, s ((i + 1) % J) c = s' i c := by
  constructor
  · intro e i hi c hc
    have : c + 6 * ((i + 1) % J + J * s' i c) ∈ ∑ i ∈ range J, bag 6 (fun j => j + 6 * (i + J * s i j)) :=
      e ▸ Multiset.mem_sum.2 ⟨i, mem_range.2 hi, mem_bag.2 ⟨c, hc, rfl⟩⟩
    obtain ⟨k, hk, h⟩ := Multiset.mem_sum.1 this
    obtain ⟨d, hd, h⟩ := mem_bag.1 h
    obtain rfl : c = d := by omega
    have h : (i + 1) % J + J * s' i c = k + J * s k c := by omega
    have hk : (i + 1) % J = k := by simpa [Nat.mod_eq_of_lt (mem_range.1 hk)] using congrArg (· % J) h
    rw [hk] at h ⊢
    exact Nat.eq_of_mul_eq_mul_left (n := J) (by omega) (by omega)
  · intro h
    let F i := bag 6 fun j => j + 6 * (i + J * s i j)
    trans ∑ i ∈ range J, F ((i + 1) % J)
    · exact sum_congr rfl fun i hi => sum_congr rfl fun c hc => by simp only [h i (mem_range.1 hi) c (mem_range.1 hc)]
    cases J with
    | zero => rfl
    | succ J =>
      rw [sum_range_succ, sum_range_succ' _ J, Nat.mod_self]
      exact congrArg (· + F 0) (sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (by simpa using hi)])

lemma delivered_iff (s s' f : ℕ → ℕ → ℕ) (u : ℕ → ℕ) (hu : ∀ i, S.node.deg (u i) ≤ V)
    (hd : ∀ i < 2 ^ h, ∀ j < V, f i j ≠ 0 → j + S.item.deg (f i j - 1) ≤ M)
    (hf : ∀ i < 2 ^ h, ∀ j < V, ∀ k < j, f i j ≠ 0 → f i k ≠ 0 → k + S.item.deg (f i k - 1) ≤ j) :
    ∑ i ∈ range (2 ^ h), bag (6 + (V + M)) (slot S h V true ((i + 1) % 2 ^ h) (s' i) (u i) (f i)) =
      ∑ i ∈ range (2 ^ h), bag (6 + (V + M)) (slot S h V false i (s i) (u i) (f i)) ↔
    (∀ i < 2 ^ h, ∀ c < 6, s ((i + 1) % 2 ^ h) c = s' i c) ∧ ∀ w,
      ∑ i ∈ range (2 ^ h), (numPorts S.node w true (u i) + ∑ j ∈ range V, opt (numPorts S.item w true) (f i j)) =
      ∑ i ∈ range (2 ^ h), (numPorts S.node w false (u i) + ∑ j ∈ range V, opt (numPorts S.item w false) (f i j)) := by
  have m (φ : ℕ → ℕ) (F : ℕ → Multiset ℕ) : ∑ i ∈ range (2 ^ h), (F i).map φ = (∑ i ∈ range (2 ^ h), F i).map φ :=
    (map_sum (Multiset.mapAddMonoidHom φ) _ _).symm
  have c (σ w) : (∑ i ∈ range (2 ^ h), (bag V (emit S.node σ (u i)) + bag M (spread S.item V σ (f i)))).count (w + 1) =
      ∑ i ∈ range (2 ^ h), (numPorts S.node w σ (u i) + ∑ j ∈ range V, opt (numPorts S.item w σ) (f i j)) := by
    rw [Multiset.count_sum']
    refine sum_congr rfl fun i hi => ?_
    rw [Multiset.count_add, count_emit (hu i), count_spread (hd i (mem_range.1 hi)) (hf i (mem_range.1 hi))]
  simp only [bag_slot]
  rw [sum_add_distrib, sum_add_distrib, m, m, m, m, odd_even_iff, chain_iff, ext_succ (by simp [card_bag])]
  simp only [c]

lemma paired_iff (G : Net ℕ) : Paired G ↔ ∀ w, (allPorts G).count (w, true) = (allPorts G).count (w, false) := by
  have (d : Port ℕ) : ((allPorts G).map mate).count d = (allPorts G).count (mate d) := by
    simpa using Multiset.count_map_eq_count' mate (allPorts G) mate_injective (mate d)
  simp only [Paired, Multiset.ext, this]
  exact ⟨fun h w => h (w, false), fun h => fun | (w, false) => h w | (w, true) => (h w).symm⟩

lemma count_allPorts (s : Finset ℕ) (F : ℕ → List (Port ℕ)) (d : Port ℕ) :
    (allPorts (s.val.map F)).count d = ∑ a ∈ s, (F a : Multiset (Port ℕ)).count d := by
  rw [allPorts, Multiset.count_bind, Multiset.map_map]; rfl

end GaussianFoundations.Seed.Pack
end
end

-- PlanarCrossing/Packing/RoutingMachine.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack.Setup

variable {K : ℕ} (P : Setup K)

def sent (u : ℕ) (g : ℕ → ℕ) : ℕ → ℕ :=
  slot P.S P.h P.V true ((u % 2 ^ P.h + 1) % 2 ^ P.h) (P.next u g) u fun j => g (6 + j)

def got (u : ℕ) (g : ℕ → ℕ) : ℕ → ℕ := slot P.S P.h P.V false (u % 2 ^ P.h) g u fun j => g (6 + j)

def Ok (u : ℕ) (g : ℕ → ℕ) : Prop :=
  P.IsOrderedState u g ∧ (u % 2 ^ P.h + 1 = 2 ^ P.h → P.Final (P.gains u g) (P.losses u g)) ∧
    ∀ c < 6, g c ≤ 2 ^ P.h ^ 4 ∧ P.next u g c ≤ 2 ^ P.h ^ 4

def routingSystem : Post where
  len := P.W * (6 + P.V)
  sign a := fld P.W a 5
  share a := min P.T (fld P.W a 4)
  ok u a := P.Ok u (fld P.W a)
  send u a j := P.sent u (fld P.W a) j % 2 ^ P.h ^ 6
  recv u a j := P.got u (fld P.W a) j % 2 ^ P.h ^ 6

def Accepts (x : ℕ → ℕ) (G : ℕ → ℕ → ℕ) : Prop :=
  (∀ i < 2 ^ P.h, P.Ok (input P.h x i) (G i)) ∧
    ∑ i ∈ range (2 ^ P.h), bag (P.V * P.h) (fun j => P.sent (input P.h x i) (G i) j % 2 ^ P.h ^ 6) =
    ∑ i ∈ range (2 ^ P.h), bag (P.V * P.h) (fun j => P.got (input P.h x i) (G i) j % 2 ^ P.h ^ 6)

def CounterWithinBound (x : ℕ → ℕ) (R : Finset ℕ) : Prop := P.S.systemCounterSum P.h x R 0 ≤ (2 ^ P.h * P.T : ℕ)

variable {P} {x f : ℕ → ℕ} {G : ℕ → ℕ → ℕ}

lemma slot_mod {σ i u} {s : ℕ → ℕ} (hi : i < 2 ^ P.h) (hu : u < 2 ^ P.h ^ 3) (hs : ∀ c < 6, s c ≤ 2 ^ P.h ^ 4)
    (hf : ∀ j < P.V, f j ≠ 0 → P.S.valid (f j - 1)) :
    (fun j => slot P.S P.h P.V σ i s u f j % 2 ^ P.h ^ 6) = slot P.S P.h P.V σ i s u f := by
  ext j
  have hh := P.h_ge
  have hV := P.V_le'
  have h1 : 1 ≤ 2 ^ P.h := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ P.h ^ 4 := Nat.one_le_two_pow
  refine Nat.mod_eq_of_lt (lt_of_le_of_lt (b := 64 * (2 ^ P.h * 2 ^ P.h ^ 4)) ?_ ?_)
  · unfold slot; split_ifs with h
    · nlinarith [hs j h]
    · have : emit P.S.node σ u (j - 6) ≤ 2 ^ P.h ^ 4 := by
        unfold emit; split_ifs with h
        · exact P.fits.node.word_lt u hu _ h.1
        · omega
      nlinarith
    · have : spread P.S.item P.V σ f (j - 6 - P.V) ≤ (range P.V).card • 2 ^ P.h ^ 4 := by
        refine sum_le_card_nsmul _ _ _ fun k hk => ?_
        unfold emit; split_ifs with h h'
        · exact P.fits.item.word_lt _ (hf k (mem_range.1 hk) h.1) _ h'.1
        all_goals omega
      rw [card_range, smul_eq_mul] at this
      nlinarith
  · calc _ = 2 ^ (P.h ^ 4 + P.h + 6) := by ring
      _ < _ := Nat.pow_lt_pow_right one_lt_two (by
        nlinarith [Nat.mul_le_mul_left (P.h ^ 4) (Nat.pow_le_pow_left hh 2), Nat.le_self_pow (n := 4) (by omega) P.h])

lemma paired_iff_places (H : Packed P.S (2 ^ P.h * P.V) f)
    (hG : ∀ i < 2 ^ P.h, ∀ j < P.V, G i (6 + j) = f (i * P.V + j)) :
    Paired (((Multiset.range (2 ^ P.h)).map fun i => P.S.node.ports (input P.h x i)) +
      (items (2 ^ P.h * P.V) f).val.map P.S.item.ports) ↔ ∀ w,
    ∑ i ∈ range (2 ^ P.h), (numPorts P.S.node w true (input P.h x i) +
      ∑ j ∈ range P.V, opt (numPorts P.S.item w true) (G i (6 + j))) =
    ∑ i ∈ range (2 ^ P.h), (numPorts P.S.node w false (input P.h x i) +
      ∑ j ∈ range P.V, opt (numPorts P.S.item w false) (G i (6 + j))) := by
  have blocks (φ : ℕ → ℕ) (J) : ∑ o ∈ range (J * P.V), φ o = ∑ i ∈ range J, ∑ j ∈ range P.V, φ (i * P.V + j) := by
    induction J with
    | zero => simp
    | succ J ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
  rw [paired_iff]
  refine forall_congr' fun w => Eq.congr ?_ ?_ <;>
  · rw [allPorts_add, Multiset.count_add, ← range_val, count_allPorts, count_allPorts, H.sum_items_eq_sum_range, blocks,
      sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [hG i (mem_range.1 hi) j (mem_range.1 hj)]; rfl)

lemma accepts_iff (hG : ∀ i < 2 ^ P.h, ∀ j < P.V, G i (6 + j) = f (i * P.V + j)) : P.Accepts x G ↔
    (∀ i < 2 ^ P.h, ∀ c < 6, G i c = P.state x f i c) ∧ Packed P.S (2 ^ P.h * P.V) f ∧
      items (2 ^ P.h * P.V) f ∈ P.S.runs P.h x ∧ P.CounterWithinBound x (items (2 ^ P.h * P.V) f) := by
  have hJ : 0 < 2 ^ P.h := by positivity
  obtain ⟨M, hM, e⟩ : ∃ M, 2 * P.V ≤ M ∧ P.V * P.h = 6 + (P.V + M) := by
    have := Nat.mul_le_mul_left P.V P.h_ge
    have := P.V_pos
    exact ⟨P.V * P.h - 6 - P.V, by omega, by omega⟩
  have key (ok : ∀ i < 2 ^ P.h, P.Ok (input P.h x i) (G i)) :=
    delivered_iff (S := P.S) (h := P.h) (V := P.V) (M := M) G (fun i => P.next (input P.h x i) (G i))
      (fun i j => G i (6 + j)) (input P.h x) (fun i => P.fits.node.deg_le _ (input_lt P x i))
      (fun i hi j hj fj => by have := P.fits.item.deg_le _ ((ok i hi).1 j hj fj).1; omega)
      (fun i hi j hj k hk fj fk => by
        have h1 := ((ok i hi).1 j hj fj).2.1
        have h2 := ((ok i hi).1 k (by omega) fk).2.1
        have := sum_le_sum_of_subset (f := fun p => size P.S (G i (6 + p))) (range_mono (show k + 1 ≤ j from hk))
        have h3 : size P.S (G i (6 + k)) = P.S.item.deg (G i (6 + k) - 1) + 1 := ite_eq_right fk
        rw [sum_range_succ] at this
        omega)
  have mods (ok : ∀ i < 2 ^ P.h, P.Ok (input P.h x i) (G i)) :
      ∑ i ∈ range (2 ^ P.h), bag (P.V * P.h) (fun j => P.sent (input P.h x i) (G i) j % 2 ^ P.h ^ 6) =
      ∑ i ∈ range (2 ^ P.h), bag (P.V * P.h) (fun j => P.got (input P.h x i) (G i) j % 2 ^ P.h ^ 6) ↔ _ :=
    Iff.trans (by
      refine Eq.congr (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_) <;> rw [mem_range] at hi
      · rw [sent, input_mod hi, e, slot_mod (Nat.mod_lt _ hJ) (input_lt P x i) (fun c hc => ((ok i hi).2.2 c hc).2)
          fun j hj fj => ((ok i hi).1 j hj fj).1]
      · rw [got, input_mod hi, e, slot_mod hi (input_lt P x i) (fun c hc => ((ok i hi).2.2 c hc).1)
          fun j hj fj => ((ok i hi).1 j hj fj).1]) (key ok)
  constructor
  · rintro ⟨ok, h⟩
    obtain ⟨hs, hp⟩ := (mods ok).1 h
    replace hs := (cycle_iff hG).1 hs
    have H := (isOrderedState_iff hG hs).1 fun i hi => (ok i hi).1
    have hF := (final_iff_tally H).1 ((final_iff hG hs).1 fun i hi => (ok i hi).2.1)
    exact ⟨hs, H, ⟨fun a => H.valid, hF.1, (paired_iff_places H hG).2 hp⟩, hF.2⟩
  · rintro ⟨hs, H, hR, hT⟩
    have hc := (cycle_iff hG).2 hs
    have ok : ∀ i < 2 ^ P.h, P.Ok (input P.h x i) (G i) := fun i hi =>
      ⟨(isOrderedState_iff hG hs).2 H i hi, (final_iff hG hs).2 ((final_iff_tally H).2 ⟨hR.2.1, hT⟩) i hi, fun c h => by
        rw [← hc i hi c h, hs i hi c h, hs _ (Nat.mod_lt _ hJ) c h]
        exact ⟨state_le H hi.le, state_le H (Nat.mod_lt _ hJ).le⟩⟩
    exact ⟨ok, (mods ok).2 ⟨hc, (paired_iff_places H hG).1 hR.2.2⟩⟩

end GaussianFoundations.Seed.Pack.Setup
end
end

-- PlanarCrossing/Packing/Value.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack.Setup

variable {K : ℕ} {P : Setup K} {x : ℕ → ℕ} {R : Finset ℕ}

lemma place_le (hR : R ∈ P.S.runs P.h x) (o : ℕ) : place P.S R o ≤ 2 ^ P.h ^ K := by
  by_cases fo : place P.S R o = 0
  · simp [fo]
  · have := (P.fits.valid_lt _ (hR.1 _ (place_spec fo).1)).1; omega

lemma runs_finite (P : Setup K) (x) : (P.S.runs P.h x).Finite :=
  (range (2 ^ P.h ^ K)).powerset.finite_toSet.subset fun _ hR =>
    mem_powerset.2 fun a ha => mem_range.2 (P.fits.valid_lt a (hR.1 a ha)).1

lemma eq_of_place (hx : P.S.Small P.h P.V x) {R'} (hR : R ∈ P.S.runs P.h x) (hR' : R' ∈ P.S.runs P.h x)
    (h : ∀ o < 2 ^ P.h * P.V, place P.S R o = place P.S R' o) : R = R' := by
  rw [← items_place_eq (hx R hR).1 (hx R hR).2, ← items_place_eq (hx R' hR').1 (hx R' hR').2]
  ext a
  simp only [mem_items_iff]
  exact exists_congr fun o => and_congr_right fun ho => by rw [h o ho]

lemma card_runs (hx : P.S.Small P.h P.V x) :
    (P.runs_finite x).toFinset.card ≤ 2 ^ ((P.h ^ K + 1) * (2 ^ P.h * P.V)) := by
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin (2 ^ P.h * P.V) => range (2 ^ (P.h ^ K + 1)))
    (fun R o => place P.S R o) (fun R hR => ?_) fun R hR R' hR' e => ?_).trans (by simp [pow_mul])
  · exact Fintype.mem_piFinset.2 fun o => mem_range.2 ((place_le (x := x) (by simpa using hR) o).trans_lt
      (Nat.pow_lt_pow_right one_lt_two (by omega)))
  · exact eq_of_place hx (by simpa using hR) (by simpa using hR') fun o ho => congrFun e ⟨o, ho⟩

def canon (P : Setup K) (x : ℕ → ℕ) (R : Finset ℕ) (i c : ℕ) : ℕ :=
  if c < 6 then P.state x (place P.S R) i c else place P.S R (i * P.V + (c - 6))

lemma canon_lt (hx : P.S.Small P.h P.V x) (hR : R ∈ P.S.runs P.h x) {i} (hi : i < 2 ^ P.h) :
    ∀ c < 6 + P.V, P.canon x R i c < 2 ^ P.W := by
  intro c _
  unfold canon W; split_ifs
  · exact (state_le (packed_place (hx R hR).1 hR.1) hi.le).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
  · exact (place_le hR _).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))

lemma value_routingSystem (hx : P.S.Small P.h P.V x) : P.routingSystem.value P.h (P.V * P.h) x =
    ∑ R ∈ (P.runs_finite x).toFinset with P.CounterWithinBound x R, weight (P.S.systemCounterSum P.h x R) := by
  let G (a : Fin (2 ^ P.h) → Fin (2 ^ P.routingSystem.len)) (i : ℕ) : ℕ → ℕ :=
    fld P.W (if h : i < 2 ^ P.h then a ⟨i, h⟩ else 0)
  have hG (a) (i : Fin (2 ^ P.h)) : G a i = fld P.W (a i) := by simp [G]
  have run {R} (hR : R ∈ (P.runs_finite x).toFinset.filter (P.CounterWithinBound x)) : R ∈ P.S.runs P.h x := by
    simpa using (mem_filter.1 hR).1
  let code (R) (hR : R ∈ P.S.runs P.h x) (i : Fin (2 ^ P.h)) : Fin (2 ^ P.routingSystem.len) :=
    ⟨enc P.W (6 + P.V) (P.canon x R i), encoding_lt_two_pow (canon_lt hx hR i.2)⟩
  have hcode (R hR) {i} (hi : i < 2 ^ P.h) {c} (hc : c < 6 + P.V) : G (code R hR) i c = P.canon x R i c := by
    rw [hG _ ⟨i, hi⟩]; exact fld_encode (canon_lt hx hR hi) hc
  have high (R hR) : ∀ i < 2 ^ P.h, ∀ j < P.V, G (code R hR) i (6 + j) = place P.S R (i * P.V + j) :=
    fun i hi j hj => by rw [hcode R hR hi (by omega)]; simp [canon]
  have low (R hR) : ∀ i < 2 ^ P.h, ∀ c < 6, G (code R hR) i c = P.state x (place P.S R) i c :=
    fun i hi c hc => by rw [hcode R hR hi (by omega)]; simp [canon, hc]
  trans ∑ a with P.Accepts x (G a), ∏ i, P.routingSystem.wt (a i)
  · rw [sum_filter]
    refine sum_congr rfl fun a _ => if_congr ?_ rfl rfl
    rw [Accepts, sum_range, sum_range]
    refine and_congr (Fin.forall_iff.trans (forall₂_congr fun i hi => ?_)) (by simp only [hG]; rfl)
    rw [hG a ⟨i, hi⟩]; exact decide_eq_true_iff
  symm
  refine sum_bij (fun R hR => code R (run hR)) (fun R hR => ?_) (fun R hR R' hR' e => ?_) (fun a ha => ?_) fun R hR => ?_
  · have s := hx R (run hR)
    rw [mem_filter, accepts_iff (high R (run hR)), items_place_eq s.1 s.2]
    exact ⟨mem_univ _, low R (run hR), packed_place s.1 (run hR).1, run hR, (mem_filter.1 hR).2⟩
  · refine eq_of_place hx (run hR) (run hR') fun o ho => ?_
    have hi := (Nat.div_lt_iff_lt_mul P.V_pos).2 ho
    have hj := Nat.mod_lt o P.V_pos
    rw [← Nat.div_add_mod' o P.V, ← high R (run hR) _ hi _ hj, ← high R' (run hR') _ hi _ hj]
    exact congrArg (G · _ _) e
  · let f o := if o < 2 ^ P.h * P.V then G a (o / P.V) (6 + o % P.V) else 0
    have hf : ∀ i < 2 ^ P.h, ∀ j < P.V, G a i (6 + j) = f (i * P.V + j) := fun i hi j hj => by
      simp only [f, place_lt hi hj, ite_true]
      rw [Nat.mul_add_mod_of_lt hj, add_comm (i * P.V), Nat.add_mul_div_right _ _ P.V_pos, Nat.div_eq_of_lt hj,
        zero_add]
    obtain ⟨hs, H, hR, hT⟩ := (accepts_iff hf).1 (mem_filter.1 ha).2
    refine ⟨_, mem_filter.2 ⟨by simpa using hR, hT⟩, funext fun i => Fin.ext (encode_fld (a i).2 fun c hc => ?_)⟩
    rw [← hG, canon, H.place_items_eq fun o ho => by_contra fun h => ho (ite_eq_right h)]
    split_ifs with h
    · exact hs i i.2 c h
    · rw [← hf i i.2 _ (by omega)]; congr 1; omega
  · have s := hx R (run hR)
    have H := packed_place (N := 2 ^ P.h * P.V) s.1 (run hR).1
    have e := items_place_eq s.1 s.2
    have := prod_state (x := x) H ((final_iff_tally H).2 (by rw [e]; exact ⟨(run hR).2.1, (mem_filter.1 hR).2⟩))
    rw [e, prod_range] at this
    refine this.symm.trans (prod_congr rfl fun i _ => ?_)
    rw [← low R (run hR) i i.2 5 (by omega), ← low R (run hR) i i.2 4 (by omega), hG]; rfl

theorem agree_routingSystem (hx : P.S.Small P.h P.V x) :
    Agree (1 / 10) (P.routingSystem.value P.h (P.V * P.h) x) (P.S.value P.h x) := by
  refine ⟨0, ?_⟩
  rw [value_routingSystem hx, GaloisData.value, finsum_mem_eq_finite_toFinset_sum _ (P.runs_finite x),
    ← sum_filter_add_sum_filter_not (P.runs_finite x).toFinset (P.CounterWithinBound x), Int.cast_zero, sub_zero,
    sub_add_cancel_left, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ (2 ^ P.h * P.T))⁻¹ fun R hR => ?_).trans ?_)
  · have := (not_le.1 (mem_filter.1 hR).2).le
    unfold weight; split_ifs
    · rw [abs_mul, abs_neg_one_zpow, one_mul, abs_of_pos (by positivity), ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ one_le_two (neg_le_neg this)
    · simp
  · rw [nsmul_eq_mul, mul_inv_le_iff₀ (by positivity)]
    refine (Nat.cast_le.2 ((card_filter_le _ _).trans (card_runs hx))).trans ?_
    have : (2 : ℝ) ^ ((P.h ^ K + 1) * (2 ^ P.h * P.V) + 4) ≤ 2 ^ (2 ^ P.h * P.T) :=
      pow_le_pow_right₀ one_le_two (by unfold T; nlinarith [Nat.one_le_two_pow (n := P.h)])
    rw [pow_add] at this
    push_cast
    linarith [show (0 : ℝ) < 2 ^ ((P.h ^ K + 1) * (2 ^ P.h * P.V)) by positivity]

end GaussianFoundations.Seed.Pack.Setup
end
end

-- PlanarCrossing/UniversalSystem/LookupChain.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Universal

variable {W W' α : Type}

def flux (f : W → ℤ) (v : List (Port W)) : ℤ := (v.map fun d => if d.2 then f d.1 else -f d.1).sum

@[simp] lemma flux_nil (f : W → ℤ) : flux f [] = 0 := rfl

@[simp] lemma flux_cons (f : W → ℤ) (d v) : flux f (d :: v) = (if d.2 then f d.1 else -f d.1) + flux f v := rfl

@[simp] lemma flux_zero_eq_zero (v : List (Port W)) : flux (fun _ => 0) v = 0 := by simp [flux]

lemma flux_map_eq_flux_comp (f : W' → ℤ) (g : W → W') (v : List (Port W)) :
    flux f (v.map (Prod.map g id)) = flux (fun e => f (g e)) v := by rw [flux, List.map_map]; rfl

lemma paired_iff_sum_flux_eq_zero {G : Net W} : Paired G ↔ ∀ f, (G.map (flux f)).sum = 0 := by
  have e (f : W → ℤ) : (G.map (flux f)).sum = ((allPorts G).map fun d => if d.2 then f d.1 else -f d.1).sum := by
    rw [allPorts, Multiset.map_bind, Multiset.sum_bind]; rfl
  simp only [e]
  refine ⟨fun hG f => ?_, fun H => Surface.paired_iff.2 fun ⟨e, s⟩ => ?_⟩
  · let g : Port W → ℤ := fun d => if d.2 then f d.1 else 0
    have : (fun d : Port W => if d.2 then f d.1 else -f d.1) = fun d => g d - (g ∘ mate) d := by
      ext ⟨e, s⟩; cases s <;> simp [g]
    rw [this, Multiset.sum_map_sub, ← Multiset.map_map, hG, sub_self]
  · have k (A : Multiset (Port W)) : (A.map fun d => if d.2 then (if e = d.1 then (1 : ℤ) else 0) else
        -if e = d.1 then 1 else 0).sum = A.count (e, true) - A.count (e, false) := by
      induction A using Multiset.induction with
      | empty => simp
      | cons d A ih => obtain ⟨e', _ | _⟩ := d <;> simp [ih, Multiset.count_cons] <;> ring
    have := (k _).symm.trans (H fun e' => if e = e' then 1 else 0)
    cases s <;> simp only [mate_mk, Bool.not_false, Bool.not_true] <;> omega

def prev (X : Finset (ℕ × ℕ)) (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (u, n) ∈ X then n + 1 else prev X u n

lemma prev_le (X u n) : prev X u n ≤ n := by induction n <;> grind [prev]

lemma telescope {X : Finset (ℕ × ℕ)} {T : Finset ℕ} {J : ℕ} (hX : ∀ e ∈ X, e.1 ∈ T ∧ e.2 ≤ J)
    (hJ : ∀ u ∈ T, (u, J) ∈ X) (g : ℕ → ℕ → ℤ) :
    ∑ e ∈ X, (g e.1 (e.2 + 1) - g e.1 (prev X e.1 e.2)) = ∑ u ∈ T, (g u (J + 1) - g u 0) := by
  have key (u n) : ∑ i ∈ range n, (if (u, i) ∈ X then g u (i + 1) - g u (prev X u i) else 0) =
      g u (prev X u n) - g u 0 := by
    induction n with
    | zero => simp [prev]
    | succ n ih => rw [sum_range_succ, ih, prev]; split_ifs <;> ring
  have : X = (T ×ˢ range (J + 1)).filter (· ∈ X) := by
    ext e; simpa [Nat.lt_succ_iff] using hX e
  rw [sum_congr this fun _ _ => rfl, sum_filter, sum_product]
  exact sum_congr rfl fun u hu => by rw [key, prev, ite_eq_left (hJ u hu)]

lemma chain_unique {R : Finset α} {T : Finset ℕ} {J : ℕ} (U P I : α → ℕ) (hR : ∀ a ∈ R, P a ≤ I a)
    (H : ∀ g : ℕ → ℕ → ℤ, ∑ a ∈ R, (g (U a) (I a + 1) - g (U a) (P a)) = ∑ u ∈ T, (g u (J + 1) - g u 0)) :
    (∀ a ∈ R, U a ∈ T ∧ P a = prev (R.image fun a => (U a, I a)) (U a) (I a)) ∧
      ∀ u ∈ T, ∃ a ∈ R, U a = u ∧ J ≤ I a := by
  have key (u n) : #{a ∈ R | U a = u ∧ P a ≤ n ∧ n ≤ I a} = if u ∈ T ∧ n ≤ J then 1 else 0 := by
    rw [card_filter]; zify
    convert H fun v m => if v = u ∧ n < m then 1 else 0 using 1
    · exact sum_congr rfl fun a ha => by have := hR a ha; split_ifs <;> omega
    · simp [ite_and, Nat.lt_succ_iff]
  have ex {u n} (hu : u ∈ T) (hn : n ≤ J) : ∃ a ∈ R, U a = u ∧ P a ≤ n ∧ n ≤ I a := by
    rw [← filter_nonempty_iff, ← card_pos, key]; simp [hu, hn]
  have mem {a} (ha : a ∈ R) : U a ∈ T ∧ I a ≤ J := by
    by_contra e
    exact filter_eq_empty_iff.1 (card_eq_zero.1 ((key (U a) (I a)).trans (ite_eq_right e))) ha ⟨rfl, hR a ha, le_rfl⟩
  have uniq {a b} (n) (ha : a ∈ R) (hb : b ∈ R) (e : U b = U a) (a1 : P a ≤ n) (a2 : n ≤ I a) (b1 : P b ≤ n)
      (b2 : n ≤ I b) : a = b :=
    card_le_one.1 ((key (U a) n).le.trans (by split_ifs <;> omega)) a (mem_filter.2 ⟨ha, rfl, a1, a2⟩) b
      (mem_filter.2 ⟨hb, e, b1, b2⟩)
  refine ⟨fun a ha => ⟨(mem ha).1, ?_⟩, fun u hu => ?_⟩
  · suffices ∀ n, P a ≤ n → n ≤ I a → P a = prev (R.image fun a => (U a, I a)) (U a) n from this _ (hR a ha) le_rfl
    intro n
    induction n with
    | zero => simp +contextual [prev]
    | succ n ih =>
      intro h1 h2
      simp only [prev, mem_image, Prod.mk.injEq]
      split_ifs with e
      · obtain ⟨b, hb, e, rfl⟩ := e
        by_contra
        obtain rfl := uniq (I b) ha hb e (by omega) (by omega) (hR b hb) le_rfl
        omega
      · obtain ⟨b, hb, e', b1, b2⟩ := ex (n := n) (mem ha).1 (by have := (mem ha).2; omega)
        have : I b ≠ n := fun h => e ⟨b, hb, e', h⟩
        obtain rfl := uniq (n + 1) ha hb e' h1 h2 (by omega) (by omega)
        exact ih b1 b2
  · obtain ⟨a, ha, e, -, h⟩ := ex hu le_rfl
    exact ⟨a, ha, e, h⟩

end GaussianFoundations.Seed.Universal
end
end

-- PlanarCrossing/UniversalSystem directory
section
open Finset

noncomputable section

namespace GaussianFoundations.Seed.Universal

variable (h : ℕ)

def field (u c j : ℕ) : ℕ := u / 2 ^ (h + 3 * h * (8 * j + c)) % 2 ^ (3 * h)

def nodeOf (a : ℕ) : ℕ := a % 2 ^ (3 * h)
def prevOf (a : ℕ) : ℕ := a / 2 ^ (3 * h) % 2 ^ (3 * h)
def rowOf (a : ℕ) : ℕ := a / 2 ^ (3 * h) / 2 ^ (3 * h)
def item (u p i : ℕ) : ℕ := i + 2 ^ (3 * h) * (p + 2 ^ (3 * h) * u)

def link (u n : ℕ) : ℕ := 2 * (n + 2 ^ (3 * h) * u)

def shift (i c : ℕ) : ℕ := (i + c) % 2 ^ h + 2 ^ h * (c / 2 ^ h)

def tileDeg (u i : ℕ) : ℕ := if i < 2 ^ h then min 3 (field h u 0 1) else 0

def inputWord (u k : ℕ) : ℕ := u % 2 ^ h + 2 ^ h * (3 * (2 * k + u / 2 ^ k % 2))

def system : GaloisData where
  valid a := rowOf h a < 2 ^ h ^ 3 ∧ prevOf h a ≤ nodeOf h a ∧
    (nodeOf h a = 2 ^ h ∨ nodeOf h a < 2 ^ h ∧ field h (rowOf h a) 0 0 = 1)
  key a := a
  item :=
    { deg a := tileDeg h (rowOf h a) (nodeOf h a) + 2
      word a j := if j = 0 then link h (rowOf h a) (prevOf h a) else if j = 1 then link h (rowOf h a) (nodeOf h a + 1)
        else 2 * shift h (nodeOf h a) (field h (rowOf h a) 1 (j - 2)) + 1
      side a j := j = 1 ∨ 2 ≤ j ∧ field h (rowOf h a) 2 (j - 2) = 1
      plus a j := if nodeOf h a < 2 ^ h then field h (rowOf h a) 3 j else 0
      minus a j := if nodeOf h a < 2 ^ h then field h (rowOf h a) 4 j else 0 }
  node :=
    { deg _ := h ^ 3 + 2
      word u j := if j = 0 then link h u (2 ^ h + 1) else if j = 1 then link h u 0 else 2 * inputWord h u (j - 2) + 1
      side _ j := j = 1
      plus u j := field h u 5 j
      minus u j := field h u 6 j }

def tilePorts (u i : ℕ) : List (Port ℕ) :=
  (List.range (tileDeg h u i)).map fun j => (shift h i (field h u 1 j), field h u 2 j = 1)

def nodePorts (u : ℕ) : List (Port ℕ) := (List.range (h ^ 3)).map fun k => (inputWord h u k, false)

def counters (u c : ℕ) : Counter := fun j => if j < h then field h u c j - field h u (c + 1) j else 0

def table (x : ℕ → ℕ) : Finset ℕ := (range (2 ^ h)).image (input h x)

lemma system_item_ports (a) : (system h).item.ports a =
    (link h (rowOf h a) (prevOf h a), false) :: (link h (rowOf h a) (nodeOf h a + 1), true) ::
      (tilePorts h (rowOf h a) (nodeOf h a)).map (Prod.map (2 * · + 1) id) := by
  simp [Report.ports, system, tilePorts, List.range_succ_eq_map]

lemma node_ports (u) : (system h).node.ports u =
    (link h u (2 ^ h + 1), false) :: (link h u 0, true) :: (nodePorts h u).map (Prod.map (2 * · + 1) id) := by
  simp [Report.ports, system, nodePorts, List.range_succ_eq_map]

lemma system_item_count (a) : (system h).item.count h a = if nodeOf h a < 2 ^ h then counters h (rowOf h a) 3 else 0 := by
  ext j; split_ifs with e <;> simp [Report.count, system, counters, e]

lemma item_rowOf_prevOf_nodeOf (a) : item h (rowOf h a) (prevOf h a) (nodeOf h a) = a := by
  simp only [item, rowOf, prevOf, nodeOf, Nat.mod_add_div]

variable {h} {x : ℕ → ℕ}

lemma valid_iff {a} : (system h).valid a ↔ rowOf h a < 2 ^ h ^ 3 ∧ prevOf h a ≤ nodeOf h a ∧
    (nodeOf h a = 2 ^ h ∨ nodeOf h a < 2 ^ h ∧ field h (rowOf h a) 0 0 = 1) := decide_eq_true_iff

lemma room (hh : 1 ≤ h) : 2 ^ h + 1 < 2 ^ (3 * h) := by
  have : 2 ^ (h + 2) ≤ 2 ^ (3 * h) := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at this
  have := Nat.two_pow_pos h
  omega

lemma cons_mod {a q : ℕ} (b) (ha : a < q) : (a + q * b) % q = a := by simp [Nat.mod_eq_of_lt ha]

lemma cons_div {a q : ℕ} (b) (ha : a < q) : (a + q * b) / q = b := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]

lemma rowOf_prevOf_nodeOf_item (hh : 1 ≤ h) (u) {p i} (hp : p ≤ i) (hi : i ≤ 2 ^ h) :
    rowOf h (item h u p i) = u ∧ prevOf h (item h u p i) = p ∧ nodeOf h (item h u p i) = i := by
  have a : i < 2 ^ (3 * h) := by have := room hh; omega
  simp only [rowOf, prevOf, nodeOf, item, cons_mod _ a, cons_div _ a, cons_mod _ (hp.trans_lt a),
    cons_div _ (hp.trans_lt a), and_self]

lemma input_mod {i} (hi : i < 2 ^ h) : input h x i % 2 ^ h = i := by
  rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow three_ne_zero h)), cons_mod _ hi]

lemma sum_table {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ u ∈ table h x, f u = ∑ i ∈ range (2 ^ h), f (input h x i) :=
  sum_image fun i hi j hj e => by rw [← input_mod (x := x) (mem_range.1 hi), e, input_mod (mem_range.1 hj)]

lemma paired_split (hh : 1 ≤ h) {R : Finset ℕ} (hR : ∀ a ∈ R, (system h).valid a) :
    Paired (((Multiset.range (2 ^ h)).map fun i => (system h).node.ports (input h x i)) +
      R.val.map (system h).item.ports) ↔
    (∀ g : ℕ → ℕ → ℤ, ∑ a ∈ R, (g (rowOf h a) (nodeOf h a + 1) - g (rowOf h a) (prevOf h a)) =
      ∑ u ∈ table h x, (g u (2 ^ h + 1) - g u 0)) ∧
    ∀ f, ∑ i ∈ range (2 ^ h), flux f (nodePorts h (input h x i)) +
      ∑ a ∈ R, flux f (tilePorts h (rowOf h a) (nodeOf h a)) = 0 := by
  simp only [paired_iff_sum_flux_eq_zero, Multiset.map_add, Multiset.sum_add, Multiset.map_map, ← range_val, sum_map_val,
    Function.comp_apply, system_item_ports, node_ports, flux_cons, flux_map_eq_flux_comp, sum_table, sum_add_distrib, sum_sub_distrib,
    Bool.false_eq_true, ite_true, ite_false, sum_neg_distrib]
  refine ⟨fun H => ⟨fun g => ?_, fun f => ?_⟩, fun ⟨H, H'⟩ f => ?_⟩
  · obtain ⟨f, f0, f1⟩ : ∃ f : ℕ → ℤ, (∀ z, f (2 * z + 1) = 0) ∧ ∀ u, ∀ n ≤ 2 ^ h + 1, f (link h u n) = g u n := by
      refine ⟨fun z => if z % 2 = 0 then g (z / 2 / 2 ^ (3 * h)) (z / 2 % 2 ^ (3 * h)) else 0, by simp, fun u n hn => ?_⟩
      have := hn.trans_lt (room hh)
      simp only [link, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos, ite_true, cons_mod _ this, cons_div _ this]
    have a := H f
    have b := sum_congr rfl fun a ha => f1 (rowOf h a) (prevOf h a) (by have := valid_iff.1 (hR a ha); omega)
    have c := sum_congr rfl fun a ha => f1 (rowOf h a) (nodeOf h a + 1) (by have := valid_iff.1 (hR a ha); omega)
    simp only [f0, flux_zero_eq_zero, sum_const_zero, f1 _ _ le_rfl, f1 _ _ (Nat.zero_le _)] at a
    linarith
  · simpa [link, Nat.mul_add_div] using H fun z => if z % 2 = 0 then 0 else f (z / 2)
  · linarith [H fun u n => f (link h u n), H' fun z => f (2 * z + 1)]

end GaussianFoundations.Seed.Universal
end
end

-- PlanarCrossing/UniversalSystem/Runs.lean
section
open Finset

noncomputable section

namespace GaussianFoundations.Seed.Universal

structure Uses (h : ℕ) (x : ℕ → ℕ) (A : Type) where
  pos : 1 ≤ h
  e : A ↪ ℕ × ℕ
  range : ∀ p, (∃ t, e t = p) ↔ p.1 ∈ table h x ∧ p.2 < 2 ^ h ∧ field h p.1 0 0 = 1

namespace Uses

variable {h : ℕ} {x : ℕ → ℕ} {A M : Type} [AddCommMonoid M] (U : Uses h x A) (X : Finset A)

def ends : Finset (ℕ × ℕ) := X.map U.e ∪ (table h x).image (·, 2 ^ h)

def run : Finset ℕ := (U.ends X).image fun p => item h p.1 (prev (U.ends X) p.1 p.2) p.2

def Fit : Prop := ∀ f, ∑ i ∈ Finset.range (2 ^ h), flux f (nodePorts h (input h x i)) +
  ∑ t ∈ X, flux f (tilePorts h (U.e t).1 (U.e t).2) = 0

lemma spec (t) : (U.e t).1 ∈ table h x ∧ (U.e t).2 < 2 ^ h ∧ field h (U.e t).1 0 0 = 1 := (U.range _).1 ⟨t, rfl⟩

variable {U X} in
lemma ends_spec {p} (hp : p ∈ U.ends X) : p.1 ∈ table h x ∧ (p.2 = 2 ^ h ∨ p.2 < 2 ^ h ∧ field h p.1 0 0 = 1) := by
  simp only [ends, mem_union, mem_map, mem_image] at hp
  obtain ⟨t, -, rfl⟩ | ⟨u, hu, rfl⟩ := hp
  exacts [(U.spec t).imp_right .inr, ⟨hu, .inl rfl⟩]

variable {U X} in
lemma ends_le {p} (hp : p ∈ U.ends X) : p.2 ≤ 2 ^ h := by have := (ends_spec hp).2; omega

lemma image_run : (U.run X).image (fun a => (rowOf h a, nodeOf h a)) = U.ends X := by
  rw [run, image_image, image_congr (g := id), image_id]
  intro p hp
  simp [rowOf_prevOf_nodeOf_item U.pos _ (prev_le _ _ _) (ends_le hp)]

lemma sum_run (F : ℕ → ℕ → ℕ → M) : ∑ a ∈ U.run X, F (rowOf h a) (prevOf h a) (nodeOf h a) =
    ∑ p ∈ U.ends X, F p.1 (prev (U.ends X) p.1 p.2) p.2 := by
  have k {p} (hp : p ∈ U.ends X) := rowOf_prevOf_nodeOf_item U.pos p.1 (prev_le (U.ends X) p.1 _) (ends_le hp)
  rw [run, sum_image]
  · exact sum_congr rfl fun p hp => by simp only [k hp]
  · intro p hp q hq e
    simpa only [k hp, k hq] using congrArg (fun a => (rowOf h a, nodeOf h a)) e

lemma sum_run' (F : ℕ → ℕ → M) (hF : ∀ u, F u (2 ^ h) = 0) :
    ∑ a ∈ U.run X, F (rowOf h a) (nodeOf h a) = ∑ t ∈ X, F (U.e t).1 (U.e t).2 := by
  rw [U.sum_run X fun u _ i => F u i, ends, ← sum_subset subset_union_left, sum_map]
  intro p hp hn
  obtain ⟨u, -, rfl⟩ := mem_image.1 ((mem_union.1 hp).resolve_left hn)
  exact hF u

lemma run_injective : Function.Injective U.run := by
  have k (X t) : U.e t ∈ U.ends X ↔ t ∈ X := by
    simp only [ends, mem_union, mem_map', mem_image, or_iff_left_iff_imp]
    rintro ⟨u, -, e⟩
    exact ((U.spec t).2.1.ne' (congrArg Prod.snd e)).elim
  intro X Y e
  ext t
  rw [← k, ← image_run, e, image_run, k]

lemma run_valid : ∀ a ∈ U.run X, (system h).valid a := by
  refine forall_mem_image.2 fun p hp => ?_
  simp only [valid_iff, rowOf_prevOf_nodeOf_item U.pos _ (prev_le _ _ _) (ends_le hp)]
  obtain ⟨i, -, e⟩ := mem_image.1 (ends_spec hp).1
  exact ⟨e ▸ Nat.mod_lt _ (by positivity), prev_le _ _ _, (ends_spec hp).2⟩

lemma tally_run : (system h).systemCounterSum h x (U.run X) =
    ∑ i ∈ Finset.range (2 ^ h), counters h (input h x i) 5 + ∑ t ∈ X, counters h (U.e t).1 3 := by
  simp only [GaloisData.systemCounterSum, system_item_count]
  rw [U.sum_run' X (fun u i => if i < 2 ^ h then counters h u 3 else 0) (by simp)]
  simp only [(U.spec _).2.1, ite_true]; rfl

lemma card_run : #(U.run X) ≤ #X + 2 ^ h :=
  card_image_le.trans <| (card_union_le _ _).trans <| add_le_add (card_map _).le (card_image_le.trans (card_image_le.trans (card_range _).le))

lemma run_mem : U.run X ∈ (system h).runs h x ↔ 0 ≤ (system h).systemCounterSum h x (U.run X) ∧ U.Fit X := by
  refine (and_iff_right (U.run_valid X)).trans (and_congr_right' ?_)
  rw [paired_split U.pos (U.run_valid X), and_iff_right]
  · refine forall_congr' fun f => ?_
    rw [U.sum_run' X (fun u i => flux f (tilePorts h u i)) (by simp [tilePorts, tileDeg])]
  · intro g
    rw [U.sum_run X fun u p i => g u (i + 1) - g u p]
    exact telescope (fun p hp => ⟨(ends_spec hp).1, ends_le hp⟩) (fun u hu => mem_union_right _ (mem_image_of_mem _ hu)) g

lemma exists_run {R} (hR : R ∈ (system h).runs h x) : ∃ X, U.run X = R := by
  have hv (a ha) := valid_iff.1 (hR.1 a ha)
  obtain ⟨h1, h2⟩ := chain_unique (rowOf h) (prevOf h) (nodeOf h) (fun a ha => (hv a ha).2.1)
    ((paired_split U.pos hR.1).1 hR.2.2).1
  obtain ⟨X, e⟩ : ∃ X, U.ends X = R.image fun a => (rowOf h a, nodeOf h a) := by
    refine ⟨(R.image fun a => (rowOf h a, nodeOf h a)).preimage U.e U.e.injective.injOn, ext fun p => ?_⟩
    simp only [ends, mem_union, mem_map, mem_preimage, mem_image]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ht
      · obtain ⟨a, ha, rfl, _⟩ := h2 u hu
        exact ⟨a, ha, congrArg _ (by have := hv a ha; omega)⟩
    · rintro ⟨a, ha, rfl⟩
      rcases (hv a ha).2.2 with e | e
      · exact .inr ⟨_, (h1 a ha).1, by rw [e]⟩
      · obtain ⟨t, ht⟩ := (U.range (rowOf h a, nodeOf h a)).2 ⟨(h1 a ha).1, e⟩
        exact .inl ⟨t, ⟨a, ha, ht.symm⟩, ht⟩
  refine ⟨X, ?_⟩
  rw [run, e, image_image, image_congr (g := id), image_id]
  intro a ha
  simp only [Function.comp_apply, ← (h1 a ha).2, item_rowOf_prevOf_nodeOf, id]

theorem value_eq : (system h).value h x = ∑ᶠ X ∈ {X | U.Fit X}, weight ((system h).systemCounterSum h x (U.run X)) := by
  rw [← finsum_mem_image (f := fun R => weight ((system h).systemCounterSum h x R)) U.run_injective.injOn]
  refine finsum_mem_inter_support_eq' _ _ _ fun R hR => ⟨fun H => ?_, ?_⟩
  · obtain ⟨X, rfl⟩ := U.exists_run H
    exact ⟨X, ((U.run_mem X).1 H).2, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact (U.run_mem X).2 ⟨by_contra fun e => hR (by simp only [weight, ite_eq_right e]), hX⟩

end GaussianFoundations.Seed.Universal.Uses
end
end

-- PlanarCrossing/Surface/Fillings.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.Surface

variable {P : CountedTileSet} {h w b : ℕ} {x : ℕ → ℕ} {R : Multiset (P.Placed h w)}

lemma mem_diagrams {D : Multiset P.Tile} {z} : D ∈ P.diagrams (legWords b z) ↔
    (∀ k y, (allPorts (D.map P.ports)).count (.inl (k, y), true) = if k < b ∧ (z k).toNat = y then 1 else 0) ∧
      ∀ e, (allPorts (D.map P.ports)).count (.inr e, true) = (allPorts (D.map P.ports)).count (.inr e, false) := by
  refine (paired_rim_cons_counts _ (box_legs _ _)).trans ?_
  simp only [Prod.forall, count_legWords]

lemma leg_mem {D : Multiset P.Tile} {z} (hD : D ∈ P.diagrams (legWords b z)) {k y s} :
    (.inl (k, y), s) ∈ allPorts (D.map P.ports) ↔ s = true ∧ k < b ∧ (z k).toNat = y := by
  cases s
  · simp only [box_legs]; simp
  · rw [← Multiset.count_pos, (mem_diagrams.1 hD).1]; split_ifs with e <;> simp [e]

lemma toNat_inj {a b : Bool} (e : a.toNat = b.toNat) : a = b := by revert a b; decide

lemma exists_bits (hT : P.Tight Prod.fst b) {D : Multiset P.Tile} {β : ℕ}
    (h0 : ∀ y, (allPorts (D.map P.ports)).count (.inl (0, y), true) = if β = y then 1 else 0)
    (h2 : ∀ k y, (.inl (k, y), true) ∈ allPorts (D.map P.ports) → y < 2)
    (he : ∀ e, (allPorts (D.map P.ports)).count (.inr e, true) = (allPorts (D.map P.ports)).count (.inr e, false)) :
    ∃ z, D ∈ P.diagrams (legWords b z) := by
  obtain ⟨ls, hls⟩ : ∃ ls : List (ℕ × ℕ), ∀ l,
      (allPorts (D.map P.ports)).count (.inl l, true) = (ls : Multiset (ℕ × ℕ)).count l := by
    generalize allPorts (D.map P.ports) = A
    induction A using Multiset.induction with
    | empty => exact ⟨[], by simp⟩
    | cons d A ih =>
      obtain ⟨ls, ih⟩ := ih
      by_cases e : ∃ l, (.inl l, true) = d
      · obtain ⟨l, rfl⟩ := e
        refine ⟨l :: ls, fun l' => ?_⟩
        rw [← Multiset.cons_coe, Multiset.count_cons, Multiset.count_cons, ih]; simp
      · exact ⟨ls, fun l => by rw [Multiset.count_cons_of_ne fun h => e ⟨l, h⟩, ih]⟩
  have hm (l) : l ∈ ls ↔ (.inl l, true) ∈ allPorts (D.map P.ports) := by
    rw [← Multiset.count_pos, hls, Multiset.count_pos]; rfl
  have hp := hT ls D ((paired_rim_cons_counts _ (box_legs _ _)).2 ⟨hls, he⟩) <| by
    have e := (hls (0, β)).symm.trans (h0 β)
    rw [ite_eq_left rfl, Multiset.count_eq_card_filter_eq] at e
    rw [← Multiset.coe_count, ← Multiset.map_coe, Multiset.count_map, ← e]
    refine congrArg _ (Multiset.filter_congr ?_)
    rintro ⟨k, y⟩ hl
    refine ⟨?_, congrArg Prod.fst⟩
    rintro (rfl : 0 = k)
    have := Multiset.count_pos.2 ((hm _).1 hl)
    rw [h0] at this; split_ifs at this with e
    exacts [by rw [e], by omega]
  have hi := List.inj_on_of_nodup_map (hp.nodup_iff.2 List.nodup_range)
  refine ⟨fun k => (k, 1) ∈ ls, (paired_rim_cons_counts _ (box_legs _ _)).2 ⟨fun l => (hls l).trans (congrArg _ ?_), he⟩⟩
  rw [legWords, ← Multiset.coe_eq_coe.2 (hp.map _), List.map_map, List.map_congr_left (g := id), List.map_id]
  rintro ⟨k, y⟩ hl
  have := h2 k y ((hm _).1 hl)
  interval_cases y
  · simpa using fun h => by simpa using hi hl h rfl
  · simpa using hl

lemma count_inputLegs (i : Fin (2 ^ h)) {k} (hk : k < h ^ 3) (y) :
    (inputLegs h x : Multiset (ℕ × ℕ × ℕ)).count (i.1, k, y) =
      if ((input h x i).testBit k).toNat = y then 1 else 0 := by
  rw [Multiset.count_eq_of_nodup (Multiset.coe_nodup.2 (nodup_inputLegs h x))]
  simp only [Multiset.mem_coe, mem_inputLegs, i.2, hk, true_and]

lemma exists_setting (hh : 1 ≤ h) (hT : P.Tight Prod.fst (numLegs h w)) (hR : R ∈ P.surfaces h w x) :
    ∃ y, (y, part R) ∈ P.fillings h w x := by
  obtain ⟨h1, h2⟩ := (paired_rim_cons_counts _ (whole_legs R)).1 hR
  have hin (i : Fin (2 ^ h)) {k} (hk : k < h ^ 3) (y) :
      (near R i).count (.inl (k, y), true) = if ((input h x i).testBit k).toNat = y then 1 else 0 := by
    rw [← count_gp R i (.input k y hk), gp_input_leg hk, h1, count_inputLegs i hk]
  have (i : Fin (2 ^ h)) : ∃ z, part R i ∈ P.diagrams (legWords (numLegs h w) z) := by
    refine exists_bits hT (hin i (by positivity)) (fun k y hd => ?_) fun e => ?_
    · obtain ⟨t, -, -, hd⟩ := mem_near.1 hd
      exact (t.2.2 _ _ _ hd).2
    · rw [← count_gp R i (.inner _ _), ← count_gp R i (.inner _ _)]; exact h2 _
  choose z hz using this
  refine ⟨fun i r p => z i (pos h w r p), fun i => ?_⟩
  convert hz i using 2
  refine List.map_congr_left fun k hk => congrArg _ ?_
  rw [List.mem_range] at hk
  have hc : 0 < (near R i).count (.inl (k, (z i k).toNat), true) :=
    Multiset.count_pos.2 ((leg_mem (hz i)).2 ⟨rfl, hk, rfl⟩)
  obtain hk | ⟨r, hr, p, hp, rfl | rfl⟩ := place_cases hk
  · rw [hin i hk] at hc; rw [nodeBits_input hk]; split_ifs at hc <;> omega
  · rw [nodeBits_pos_eq_setting hr hp]
  · rw [← count_gp R i (.other _ _ _ hr hp), gp_other_node hp, ← h2, ← gp_same_node hp _ _ true,
      count_gp R _ (.own _ _ _ hr hp), Multiset.count_pos, leg_mem (hz _)] at hc
    rw [nodeBits_other hr hp]; exact hc.2.2

lemma mem_surfaces {y} (hy : (y, part R) ∈ P.fillings h w x) : R ∈ P.surfaces h w x := by
  have h1 (i) := (mem_diagrams.1 (hy i)).1
  have h2 (i) := (mem_diagrams.1 (hy i)).2
  dsimp only at h1 h2
  have hin (i : Fin (2 ^ h)) {k} (hk : k < h ^ 3) (β) :
      (whole R).count (.inl (i, k, β), true) = (inputLegs h x : Multiset (ℕ × ℕ × ℕ)).count (i.1, k, β) := by
    rw [← gp_input_leg (w := w) hk _ _ true, count_gp R i (.input _ _ hk), h1, count_inputLegs i hk, nodeBits_input hk]
    simp only [lt_numLegs hk, true_and]
  have hrib (i : Fin (2 ^ h)) {r p} (hr : r < h) (hp : p < w) (β) :
      (whole R).count (.inr (.inl (neighbour i r, pos h w r p, β)), true) =
      (whole R).count (.inr (.inl (neighbour i r, pos h w r p, β)), false) := by
    rw [← gp_same_node hp _ _ true, ← gp_other_node hp _ _ true, count_gp R _ (.own _ _ _ hr hp),
      count_gp R _ (.other _ _ _ hr hp), h1, h1, nodeBits_pos_eq_setting hr hp, nodeBits_other hr hp]
    simp (disch := omega) only [pos_lt, true_and]
  refine paired_of_mem fun d hd => ?_
  rw [allPorts_cons, Multiset.mem_add] at hd
  rcases hd with hd | hd
  · obtain ⟨⟨i, k, β⟩, hl, rfl⟩ := List.mem_map.1 hd
    obtain ⟨hi, hk, -⟩ := mem_inputLegs.1 (List.mem_reverse.1 hl)
    simp only [mate_mk, Bool.not_false, count_true_allPorts_rim_cons, count_false_allPorts_rim_cons _ (whole_legs R)]
    exact hin ⟨i, hi⟩ hk β
  obtain ⟨i, d, ok, rfl⟩ := mem_whole hd
  rcases ok with ⟨e, s⟩ | ⟨k, β, hk⟩ | ⟨r, p, β, hr, hp⟩ | ⟨r, p, β, hr, hp⟩ <;>
  simp (disch := assumption) only [gp_inr_eq, gp_input_leg, gp_same_node, gp_other_node, mate_mk, Bool.not_false, Bool.not_true,
    count_true_allPorts_rim_cons, count_inr_allPorts_rim_cons, count_false_allPorts_rim_cons _ (whole_legs R)]
  · refine (count_gp R i (.inner e (!s))).trans (.trans ?_ (count_gp R i (.inner e s)).symm)
    cases s; exacts [h2 i e, (h2 i e).symm]
  · exact (hin i hk β).symm
  · obtain ⟨j, rfl⟩ := (neighbour_bijective r).2 i
    exact (hrib j hr hp β).symm
  · exact hrib i hr hp β

lemma count_part (R : Multiset (P.Placed h w)) (t : P.Placed h w) : (part R t.1).count t.2.1 = R.count t := by
  rw [part, Multiset.count_map, Multiset.filter_filter, Multiset.count_eq_card_filter_eq]
  refine congrArg _ (Multiset.filter_congr fun s _ => ⟨fun e => Prod.ext e.2.symm (Subtype.ext e.1), ?_⟩)
  rintro rfl; exact ⟨rfl, rfl⟩

lemma part_injective : Function.Injective (part (P := P) (h := h) (w := w)) := fun R R' e =>
  Multiset.ext.2 fun t => by rw [← count_part, e, count_part]

lemma exists_part {y D} (hD : (y, D) ∈ P.fillings h w x) : ∃ R : Multiset (P.Placed h w), part R = D := by
  refine ⟨∑ t : P.Placed h w, (D t.1).count t.2.1 • {t}, funext fun i => Multiset.ext.2 fun t => ?_⟩
  by_cases ht : ∀ k y s, (.inl (k, y), s) ∈ P.ports t → k < numLegs h w ∧ y < 2
  · obtain ⟨u, rfl, rfl⟩ : ∃ u : P.Placed h w, u.1 = i ∧ u.2.1 = t := ⟨(i, ⟨t, ht⟩), rfl, rfl⟩
    simp [count_part, Multiset.count_sum', Multiset.count_singleton]
  · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem] <;> refine fun hm => ht ?_
    · intro k β s hd
      obtain ⟨-, hk, rfl⟩ := (leg_mem (hD i)).1 (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ hm, hd⟩)
      exact ⟨hk, Bool.toNat_lt _⟩
    · obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 hm
      exact u.2.2

lemma setting_unique {y y' D} (hD : (y, D) ∈ P.fillings h w x) (hD' : (y', D) ∈ P.fillings h w x) : y = y' := by
  funext i r p
  have := ((leg_mem (hD i)).1 ((leg_mem (hD' i)).2 ⟨rfl, pos_lt r.2 (by omega : p.1 < 2 * w), rfl⟩)).2.2
  rw [nodeBits_pos_eq_setting r.2 p.2, nodeBits_pos_eq_setting r.2 p.2] at this
  exact toNat_inj this

lemma sum_tally (R : Multiset (P.Placed h w)) : ∑ i, P.diagramCounter (part R i) = P.frameTotalCount R := by
  simp only [CountedTileSet.diagramCounter, CountedTileSet.frameTotalCount, Finset.sum_add_distrib, sum_part R fun _ => P.count, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

theorem value_eq (hh : 1 ≤ h) (hT : P.Tight Prod.fst (numLegs h w)) :
    P.value h w x = ∑ᶠ R ∈ P.surfaces h w x, weight (P.frameTotalCount R) := by
  choose! y hy using fun R => exists_setting (x := x) (R := R) hh hT
  refine (finsum_mem_eq_of_bijOn (fun R => (y R, part R)) ⟨hy, ?_, ?_⟩ fun R _ => by rw [sum_tally]).symm
  · exact fun R _ R' _ e => part_injective (congrArg Prod.snd e)
  · rintro ⟨y', D⟩ hD
    obtain ⟨R, rfl⟩ := exists_part hD
    exact ⟨R, mem_surfaces hD, Prod.ext (setting_unique (hy R (mem_surfaces hD)) hD) rfl⟩

end GaussianFoundations.Seed.Surface
end
end

-- Laurent/OperatorCorrespondence/Operators.lean
section
noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub
open Galois (SubField turn)
variable {L L' : Lin}

variable (L) in
def operators : Subring (AddMonoid.End L.M) :=
  { carrier := {f | ∃ Γ : L.Sub (Unit ⊕ Unit), ∀ v w, Γ.Rel v w ↔ f ∘ v = w}
    zero_mem' := ⟨relOfMat 0, by simp [funext_iff]⟩
    one_mem' := ⟨relOfMat 1, by simp⟩
    neg_mem' := fun {f} ⟨Γ, h⟩ => ⟨(relOfMat (-1)).relComp Γ, fun v w => by simp [h]; rfl⟩
    mul_mem' := fun ⟨Γ, h⟩ ⟨Δ, k⟩ => ⟨Γ.relComp Δ, by simp [h, k, Function.comp_assoc]⟩, add_mem' := fun {f g} ⟨Γ, h⟩ ⟨Δ, k⟩ =>
      ⟨(Γ.comap (Mat.fst.prod 1) ⊓ Δ.comap (.pair (Mat.fst.comp .fst) (Mat.snd.comp .fst - .snd)) : L.Sub (_ ⊕ Unit)).map .fst, fun v w => by
        simp only [Lin.Sub.Rel] at h k
        rw [Lin.Sub.Rel, mem_map_fst]; simp [Lin.Sub.Rel, h, k, eq_sub_iff_add_eq']; rfl⟩ }

def Op (L : Lin) : Type := operators L

namespace Op

instance instRing : Ring (Op L) := inferInstanceAs (Ring (operators L))
instance : FunLike (Op L) L.M L.M := ⟨fun x => x.1, fun _ _ h => Subtype.ext (DFunLike.coe_injective h)⟩

def graph (x : Op L) : L.Sub (Unit ⊕ Unit) := x.2.choose

@[simp] theorem rel_graph {x : Op L} {v w} : x.graph.Rel v w ↔ x (v ()) = w () :=
  (x.2.choose_spec v w).trans (funext_iff.trans Unique.forall_iff)

def range (x : Op L) : L.Sub Unit := x.graph.map .snd

instance [Ranked L] : Norm (Op L) := ⟨fun x => rk x.range⟩

theorem exists_graph {Γ : L.Sub (Unit ⊕ Unit)} : (∃ x : Op L, x.graph = Γ) ↔ Γ.map .fst = ⊤ ∧ Γ.comap .inr = ⊥ := by
  simp only [← relImage_bot, SetLike.ext_iff (q := (⊤ : L.Sub Unit)), SetLike.ext_iff (q := (⊥ : L.Sub Unit)), mem_map_fst, mem_relImage,
    mem_bot, mem_top, exists_eq_left, iff_true]
  refine ⟨?_, fun ⟨t, s⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fun v => ⟨x ∘ v, by simp⟩, fun v => by simp [show x 0 = 0 from map_zero x.1, funext_iff, Unique.forall_iff, eq_comm]⟩
  choose f r using t
  have e v w : Γ.Rel v w ↔ f v = w := ⟨fun h => sub_eq_zero.1 ((s _).1 (by simpa using (r v).sub h)), fun h => h ▸ r v⟩
  let x : operators L := ⟨AddMonoidHom.mk' (fun a => f (fun _ => a) ()) fun _ _ => congrFun ((e _ _).1 ((r _).add (r _))) (), Γ, e⟩
  exact ⟨x, rel_ext fun v w => (x.2.choose_spec v w).trans (e v w).symm⟩

def map (φ : Hom L L') (x : Op L) : Op L' := Exists.choose <| (exists_graph (Γ := φ x.graph)).2 <| by
  simp [-Hom.map_map, -Hom.map_comap, ← φ.map_map, ← φ.map_comap, exists_graph.1 ⟨x, rfl⟩]

@[simp] theorem graph_map (φ : Hom L L') (x : Op L) : (x.map φ).graph = φ x.graph := Exists.choose_spec (p := fun y : Op L' => y.graph = _) _

instance [Sited L] : SMul (Equiv.Perm Site) (Op L) := ⟨fun g => map (perm g).toHom⟩

end Op

structure HasProducts [Sited L] (F : SubField L) : Prop where
  packings : F.HasPackings
  swaps (g : Equiv.Perm Site) (R : Set Site) {ι : ℕ → Type} [∀ n, Finite (ι n)] (X : ∀ n, L.Sub (ι n)) :
    R.Countable → (∀ s ∈ R, g s = s) → (∀ n, F (X n)) →
      ∃ Θ : L.Sub (Unit ⊕ Unit), F Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ n, turn Θ (X n) = perm g (X n)

class Products (L : Lin) [Sited L] : Prop where
  out : HasProducts (⊤ : SubField L)

end GaussianFoundations.Laurent
end
end

