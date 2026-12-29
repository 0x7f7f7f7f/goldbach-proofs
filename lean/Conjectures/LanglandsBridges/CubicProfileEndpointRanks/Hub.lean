import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Profile
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Words

section
/- A star of contractions is a comb in the dual bracket expression.
   The leaves are listed in chronological order, with the surviving vertex first. -/
namespace EPR.OS

variable {K : Type} {r : ℕ}

def hub (a : I r) (L : List (I r)) : List (G r) := L.map fun i => (a,i)

def view [Zero K] (f : List (G r) → K) : List (I r) → K
  | [] => 0
  | a :: L => f (hub a L)

theorem hub_nil (a : I r) : hub a [] = [] := rfl

theorem hub_cons (a b : I r) (L : List (I r)) : hub a (b :: L) = (a,b) :: hub a L := rfl

theorem hub_append (a : I r) (L M : List (I r)) :
    hub a (L ++ M) = hub a L ++ hub a M := List.map_append

theorem hub_map (σ : I r → I r) (a : I r) (L : List (I r)) :
    hub (σ a) (L.map σ) = (hub a L).map (Prod.map σ σ) := by
  unfold hub
  rw [List.map_map, List.map_map]
  rfl

theorem view_cons [Zero K] (f : List (G r) → K) (a : I r) (L : List (I r)) :
    view f (a :: L) = f (hub a L) := rfl

end EPR.OS
end

section
/- A transposition of neighboring leaves gives a single edge evaluation.
   In the interior the disjoint preceding contractions contribute their
   exterior sign.  For the last two letters there are two equal terms. -/
noncomputable section
namespace EPR.OS

variable {K : Type} [Field K] {r n : ℕ} {f : List (G r) → K}

theorem after {p : G r} (hf : f ∈ edge n) :
    (fun H => f (p :: H)) ∈ edge (n - 1) := by
  rw [← edgeOn_univ] at hf
  exact edgeOn_le_edge _ _ (edgeOn_cons hf p)

theorem after_prefix (hf : f ∈ edge n) (P : List (G r)) :
    (fun H => f (P ++ H)) ∈ edge (n - P.length) := by
  induction P generalizing f n with
  | nil => simpa using hf
  | cons p P ih =>
    have ht := ih (after (p := p) hf)
    simpa only [List.length_cons, Nat.sub_sub, Nat.add_comm 1 P.length, List.cons_append] using ht

theorem slide {a i j : I r} {L : List (I r)} (ha : a ≠ i) (hb : a ≠ j)
    (hi : i ∉ L) (hj : j ∉ L) (hf : f ∈ edge n) (H : List (G r)) :
    f (hub a L ++ (i,j) :: H) = (-1 : K) ^ L.length * f ((i,j) :: (hub a L ++ H)) := by
  induction L generalizing n f with
  | nil => simp [hub_nil]
  | cons b L ih =>
    have hbi : b ≠ i := fun h => hi (List.mem_cons.mpr (.inl h.symm))
    have hbj : b ≠ j := fun h => hj (List.mem_cons.mpr (.inl h.symm))
    have eq := ih (fun h => hi (List.mem_cons_of_mem _ h)) (fun h => hj (List.mem_cons_of_mem _ h))
      (after (p := (a,b)) hf)
    simp only [hub_cons, List.cons_append, List.length_cons, pow_succ]
    exact eq.trans (by rw [edge_sep hf ha hb hbi hbj]; ring)

theorem pair_view {i j : I r} {P Q : List (I r)} (hij : i ≠ j)
    (hip : i ∉ P) (hjp : j ∉ P) (hiq : i ∉ Q) (hjq : j ∉ Q) :
    ∃ (s : K) (H : List (G r)), ∀ {f : List (G r) → K}, f ∈ edge n →
      view f (P ++ j :: i :: Q) + view f (P ++ i :: j :: Q) = s * f ((i,j) :: H) := by
  cases P with
  | nil =>
    refine ⟨2, hub i Q, ?_⟩
    intro f hf
    have hmap : Q.map (Equiv.swap i j) = Q := by
      conv_rhs => rw [← List.map_id Q]
      apply List.map_congr_left
      intro v hv
      exact Equiv.swap_apply_of_ne_of_ne
        (fun e => hiq (e ▸ hv)) (fun e => hjq (e ▸ hv))
    have he := edge_swap_first hf i j (hub i Q)
    rw [← hub_map, hmap, Equiv.swap_apply_left] at he
    simp only [List.nil_append, view_cons, hub_cons, he, two_mul]
  | cons a L =>
    refine ⟨-((-1 : K) ^ L.length), hub a L ++ (a,i) :: hub a Q, ?_⟩
    intro f hf
    have hai : a ≠ i := fun e => hip (List.mem_cons.mpr (.inl e.symm))
    have haj : a ≠ j := fun e => hjp (List.mem_cons.mpr (.inl e.symm))
    have hi : i ∉ L := fun h => hip (List.mem_cons_of_mem _ h)
    have hj : j ∉ L := fun h => hjp (List.mem_cons_of_mem _ h)
    have he := edge_fork (after_prefix hf (hub a L)) hai haj hij (hub a Q)
    simp only [List.cons_append, view_cons, hub_append, hub_cons]
    rw [he, slide hai haj hi hj hf]
    ring

theorem pair_view_rev {i j : I r} {L M : List (I r)} (hij : i ≠ j)
    (hil : i ∉ L) (hjl : j ∉ L) (him : i ∉ M) (hjm : j ∉ M) :
    ∃ (s : K) (H : List (G r)), ∀ {f : List (G r) → K}, f ∈ edge n →
      view f (L ++ i :: j :: M).reverse + view f (L ++ j :: i :: M).reverse =
        s * f ((i,j) :: H) := by
  obtain ⟨s,H,he⟩ := pair_view (K := K) (n := n) (P := M.reverse) (Q := L.reverse) hij
    (by simpa using him) (by simpa using hjm) (by simpa using hil) (by simpa using hjl)
  refine ⟨s,H,?_⟩
  intro f hf
  simpa only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
    List.nil_append] using he hf

theorem apart {i j : I r} {L M : List (I r)} (ht : (L ++ i :: j :: M).Nodup) :
    i ≠ j ∧ i ∉ L ∧ j ∉ L ∧ i ∉ M ∧ j ∉ M := by
  obtain ⟨_,hr,hd⟩ := List.nodup_append.mp ht
  obtain ⟨hi,hj,_⟩ := (show i ∉ j :: M ∧ j ∉ M ∧ M.Nodup by
    simpa only [List.nodup_cons] using hr)
  exact ⟨fun e => hi (List.mem_cons.mpr (.inl e)),
    fun h => hd i h i (by simp) rfl, fun h => hd j h j (by simp) rfl,
    fun h => hi (List.mem_cons_of_mem _ h), hj⟩

theorem map_update₂ {A : Type} (c : I r → A) {i j : I r} (x y : A)
    {L : List (I r)} (hi : i ∉ L) (hj : j ∉ L) :
    L.map (Function.update (Function.update c i x) j y) = L.map c := by
  apply List.map_congr_left
  intro a ha
  have hai : a ≠ i := fun e => hi (e ▸ ha)
  have haj : a ≠ j := fun e => hj (e ▸ ha)
  rw [Function.update_of_ne haj, Function.update_of_ne hai]

end EPR.OS
end
end

section
/- Reading the ordered letters of a hub.  The surviving vertex carries
   the last letter.  Every ordering of the same vertices gives the same
   reading once its labels are transported by that ordering. -/
noncomputable section
open scoped Classical
namespace EPR.OS

variable {K : Type} [Field K] {r : ℕ}

theorem hub_zero {S : Finset (I r)} {f : List (G r) → K}
    (hf : f ∈ edgeOn S (S.card - 1)) (a : I r) (ha : a ∈ S)
    (h : ∀ L, (a :: L).Nodup → (a :: L).length = S.card →
      (∀ x ∈ L, x ∈ S) → f (hub a L) = 0) : f = 0 := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases hs : 2 ≤ S.card
    · refine edgeOn_first_zero hs hf a ha ?_
      intro v hva H
      rw [← edge_swap_first (edgeOn_le_edge _ _ hf) v a H]
      by_cases hv : v ∈ S
      · have ht : (fun H => f ((a,v)::H)) ∈ edgeOn (S.erase v) ((S.erase v).card - 1) := by
          rw [Finset.card_erase_of_mem hv]
          exact edgeOn_cons hf (a,v)
        have eq := ih (S.erase v) (Finset.erase_ssubset hv) ht
          (Finset.mem_erase.mpr ⟨hva.symm, ha⟩)
        apply congrFun (eq ?_)
        intro L hn hl hm
        have hvl : v ∉ L := fun hv' => (Finset.mem_erase.mp (hm v hv')).1 rfl
        apply h (v :: L)
        · simpa only [List.nodup_cons, List.mem_cons, not_or, hva.symm, hvl, not_false_eq_true,
            true_and] using hn
        · rw [Finset.card_erase_of_mem hv] at hl
          simp only [List.length_cons] at hl ⊢
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hv
          · exact (Finset.mem_erase.mp (hm x hx)).2
      · exact edgeOn_first_vanish hf (a,v) (fun hv' => hv hv'.2.2) _
    · have hp : 0 < S.card := Finset.card_pos.mpr ⟨a,ha⟩
      funext H
      cases H with
      | nil =>
        exact h [] (by simp) (by simp only [List.length_nil, List.length_cons]; omega) (by simp)
      | cons p H =>
        apply edgeOn_first_vanish hf p _ H
        exact fun hh => hh.1 (Finset.card_le_one.mp (by omega) _ hh.2.1 _ hh.2.2)

def slot {A : Type} (l : List A) (hl : l.length = r) (i : I r) : A :=
  l.get (Fin.cast hl.symm i)

theorem slot_range {A : Type} (l : List A) (hl : l.length = r) :
    (List.finRange r).map (slot l hl) = l := by
  subst r
  exact List.map_get_finRange l

theorem slot_color {A : Type} (l : List (I r)) (hl : l.length = r) (c : I r → A)
    (he : (l.map c).length = r) : slot (l.map c) he = c ∘ slot l hl := by
  funext i
  simp only [slot, List.get_eq_getElem, List.getElem_map, Fin.val_cast, Function.comp_apply]

def alpha (X : Y K r) (l : List U) : K :=
  if hl : l.length = r then
    view (X (w₁ ∘ slot l hl)) (List.finRange r).reverse
  else 0

theorem alpha_vanish (X : Y K r) {l : List U} (hl : l.length ≠ r) :
    alpha X l = 0 := dite_eq_right hl

theorem alpha_add (X Y : EPR.Y K r) (l : List U) :
    alpha (X + Y) l = alpha X l + alpha Y l := by
  unfold alpha
  split
  · cases (List.finRange r).reverse <;> simp [view]
  · simp

theorem alpha_smul (c : K) (X : EPR.Y K r) (l : List U) :
    alpha (c • X) l = c • alpha X l := by
  unfold alpha
  split
  · cases (List.finRange r).reverse <;> simp [view]
  · simp

theorem view_perm {X : Y K r} (hX : mixed (ones r) X) (c : I r → W)
    (σ : Equiv.Perm (I r)) (t : List (I r)) :
    view (X c) (t.map σ) = view (X (c ∘ σ)) t := by
  cases t with
  | nil => rfl
  | cons a L =>
    have he : (c ∘ σ) ∘ σ.symm = c := funext fun i => by simp
    have eq := hX.2.1.2 σ rfl (c ∘ σ) (hub a L)
    rw [he, ← hub_map] at eq
    exact eq

theorem alpha_read_rev {X : Y K r} (hX : mixed (ones r) X) (c : I r → U)
    (L : List (I r)) (ht : L.Nodup) (hl : L.length = r) :
    alpha X (L.map c) = view (X (w₁ ∘ c)) L.reverse := by
  have hi : Function.Injective (slot L hl) := by
    intro i j e
    exact Fin.ext (congrArg (@Fin.val L.length) (ht.get_inj_iff.mp e))
  let σ : Equiv.Perm (I r) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  have hs : (List.finRange r).reverse.map σ = L.reverse := by
    rw [List.map_reverse, show (List.finRange r).map σ = L from slot_range L hl]
  rw [alpha, dite_eq_left (show (L.map c).length = r by simpa using hl), slot_color L hl c,
    ← hs, view_perm hX]
  rfl

theorem alpha_read {X : Y K r} (hX : mixed (ones r) X) (c : I r → U)
    (t : List (I r)) (ht : t.Nodup) (hl : t.length = r) :
    alpha X (t.reverse.map c) = view (X (w₁ ∘ c)) t := by
  rw [alpha_read_rev hX c t.reverse (by simpa using ht) (by simpa using hl), List.reverse_reverse]

theorem one_color {a : W} (ha : g a = 1) : w₁ (idx a) = a := by
  rcases W_cases a with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | rfl <;> simp_all

theorem alpha_zero {X : Y K r} (hr : 2 ≤ r) (hX : mixed (ones r) X)
    (h : ∀ l, alpha X l = 0) : X = 0 := by
  funext c
  by_cases hc : g ∘ c = ones r
  · have he : w₁ ∘ (idx ∘ c) = c := funext fun i => one_color (congrFun hc i)
    have hcu : (Finset.univ : Finset (I r)).card = r := Finset.card_fin _
    let a : I r := ⟨0, by omega⟩
    refine hub_zero (S := Finset.univ) (by rw [edgeOn_univ, hcu]; exact hX.2.1.1 c)
      a (Finset.mem_univ _) ?_
    intro L hn hl _
    rw [hcu] at hl
    have eq := alpha_read hX (idx ∘ c) (a :: L) hn hl
    rw [he, h] at eq
    exact eq.symm
  · exact (congrFun hX.1 c).symm.trans (cut_vanishes _ _ _ hc)

theorem mem_mixedSpace (X : Y K r) : X ∈ mixedSpace K (ones r) ↔ mixed (ones r) X := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  unfold mixedSpace at h
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero =>
    refine ⟨?_, ⟨fun _ => Submodule.zero_mem _, fun _ _ _ _ => rfl⟩, fun _ _ _ _ => raw_zero _⟩
    funext c
    simp [cut]
  | add X Y _ _ hx hy =>
    refine ⟨?_, ⟨fun c => Submodule.add_mem _ (hx.2.1.1 c) (hy.2.1.1 c), ?_⟩,
      fun p hp c H => raw_add (hx.2.2 p hp c H) (hy.2.2 p hp c H)⟩
    · funext c
      have ex := congrFun hx.1 c
      have ey := congrFun hy.1 c
      by_cases hc : g ∘ c = ones r
      · exact cut_applies _ _ _ hc
      · rw [cut_vanishes _ _ _ hc] at ex ey ⊢
        rw [Pi.add_apply, ← ex, ← ey, add_zero]
    · intro σ hs c H
      simp only [Pi.add_apply, hx.2.1.2 σ hs c H, hy.2.1.2 σ hs c H]
  | smul a X _ hx =>
    refine ⟨?_, ⟨fun c => Submodule.smul_mem _ _ (hx.2.1.1 c), ?_⟩,
      fun p hp c H => raw_smul a (hx.2.2 p hp c H)⟩
    · funext c
      have ex := congrFun hx.1 c
      by_cases hc : g ∘ c = ones r
      · exact cut_applies _ _ _ hc
      · rw [cut_vanishes _ _ _ hc] at ex ⊢
        rw [Pi.smul_apply, ← ex, smul_zero]
    · intro σ hs c H
      simp only [Pi.smul_apply, hx.2.1.2 σ hs c H]

end EPR.OS
end
end

section
/- Paths are directed only to specify the order of the exterior factors.
   Contracting neighboring vertices retains the first endpoint of the
   contraction, for both orientations of the corresponding path edge. -/
noncomputable section
namespace EPR.OS
open EdgeOps

variable {K : Type} [Field K] {r : ℕ} {a b : I r} {L M : List (I r)}

def chain (t : List (I r)) : List (G r) := t.zip t.tail

theorem chain_length (t : List (I r)) : (chain t).length = t.length - 1 := by
  simp only [chain, List.length_zip, List.length_tail, Nat.min_eq_right (Nat.sub_le _ _)]

theorem chain_map (t : List (I r)) (σ : I r → I r) :
    chain (t.map σ) = (chain t).map (Prod.map σ σ) := by
  rw [chain, ← List.map_tail, List.zip_map]; rfl

theorem chain_cons (a b : I r) (t : List (I r)) :
    chain (a :: b :: t) = (a,b) :: chain (b :: t) := rfl

theorem chain_glue (L : List (I r)) (a : I r) (M : List (I r)) :
    chain (L ++ a :: M) = chain (L ++ [a]) ++ chain (a :: M) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    cases L with
    | nil => rfl
    | cons j L =>
      simp only [List.cons_append, chain_cons] at ih ⊢
      rw [ih]

theorem chain_cut (L : List (I r)) (a b : I r) (M : List (I r)) :
    chain (L ++ a :: b :: M) = chain (L ++ [a]) ++ (a,b) :: chain (b :: M) := by
  rw [chain_glue, chain_cons]

theorem chain_neighbor (he : (a,b) ∈ chain L) : ∃ x y, L = x ++ a :: b :: y := by
  induction L with
  | nil => simp [chain] at he
  | cons i L ih =>
    cases L with
    | nil => simp [chain] at he
    | cons j L =>
      rw [chain_cons] at he
      rcases List.mem_cons.mp he with h | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨[],L,rfl⟩
      · obtain ⟨x,y,hx⟩ := ih h
        exact ⟨i::x,y,congrArg (List.cons i) hx⟩

theorem chain_absent (hab : a ∉ L ∨ b ∉ L) : (a,b) ∉ chain L := by
  intro h
  obtain ⟨x,y,rfl⟩ := chain_neighbor h
  simp at hab

theorem wt_absent (ha : a ∉ L ∨ b ∉ L) (e : G r) (he : e ∈ chain L) :
    (wt (a,b) e : K) = 0 := by
  unfold wt
  apply ite_eq_right
  rintro ⟨_,rfl|rfl⟩
  · exact chain_absent ha he
  · exact chain_absent ha.symm he

theorem del_unique {w u : List (G r)} {p e : G r} (f : List (G r) → K)
    (hw : ∀ z ∈ w, (wt p z : K) = 0) (hu : ∀ z ∈ u, (wt p z : K) = 0)
    (he : (wt p e : K) = 1) :
    del (wt p) f (w ++ e :: u) = (-1 : K) ^ w.length * f (w ++ u) := by
  induction w generalizing f with
  | nil =>
    have hz : del (wt p) (fun t => f (e :: t)) u = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hu _ (List.get_mem _ _), mul_zero, zero_mul]
    simp only [List.nil_append, del_cons, he, one_mul, hz, sub_zero, List.length_nil, pow_zero]
  | cons z w ih =>
    have hw' : ∀ v ∈ w, (wt p v : K) = 0 := fun v hv => hw v (List.mem_cons_of_mem _ hv)
    rw [List.cons_append, del_cons, hw _ (List.mem_cons_self ..), ih _ hw',
      List.cons_append, List.length_cons, pow_succ]
    ring

theorem rho_fixed (a : I r) (hb : b ∉ L) : L.map (rho (a,b)) = L := by
  conv_rhs => rw [← List.map_id L]
  apply List.map_congr_left
  intro i hi
  have hib : i ≠ b := fun h => hb (h ▸ hi)
  exact ite_eq_right hib

theorem chain_contract (hab : a ≠ b) (hLa : a ∉ L) (hLb : b ∉ L) (hMa : a ∉ M) (hMb : b ∉ M)
    {u v : I r} (hor : (u = a ∧ v = b) ∨ (u = b ∧ v = a)) (H : List (G r)) :
    eval (K := K) (chain (L ++ u :: v :: M)) ((a,b) :: H) =
      (-1 : K) ^ L.length * eval (chain (L ++ a :: M)) H := by
  have hw : a ∉ L ++ [u] ∨ b ∉ L ++ [u] := by
    rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hLa, hLb, hab, hab.symm]
  have ht : a ∉ v :: M ∨ b ∉ v :: M := by
    rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hMa, hMb, hab, hab.symm]
  have he : (wt (a,b) (u,v) : K) = 1 := by
    rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [wt, hab]
  have hu : rho (a,b) u = a := by
    rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [rho]
  have hv : rho (a,b) v = a := by
    rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [rho]
  rw [chain_cut, eval_cons, drop_del, del_unique _ (wt_absent hw) (wt_absent ht) he]
  simp only [chain_length, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.add_sub_cancel, Function.comp_apply, List.map_append,
    lab, ← chain_map, List.map_cons, List.map_nil, rho_fixed a hLb, rho_fixed a hMb, hu, hv]
  rw [← chain_glue]
  rfl

theorem chain_support (t : List (I r)) (H : List (G r))
    (hn : eval (K := K) (chain t) ((a,b) :: H) ≠ 0) :
    ∃ x y, t = x ++ a :: b :: y ∨ t = x ++ b :: a :: y := by
  by_contra h
  apply hn
  rw [eval_cons]
  apply Finset.sum_eq_zero
  intro j _
  apply ite_eq_right
  rintro ⟨_,he|he⟩
  · obtain ⟨x,y,heq⟩ := chain_neighbor (he ▸ List.get_mem (chain t) j :
        (a,b) ∈ chain t)
    exact h ⟨x,y,Or.inl heq⟩
  · change (chain t).get j = (b,a) at he
    obtain ⟨x,y,heq⟩ := chain_neighbor (he ▸ List.get_mem (chain t) j :
        (b,a) ∈ chain t)
    exact h ⟨x,y,Or.inr heq⟩

end EPR.OS
end
end

section
/- Vertex orders, and the two orders giving a specified adjacent
   contraction.  The proofs use nodup, not an ordering of the vertices. -/
noncomputable section
namespace EPR.OS
variable {r : ℕ} {S : Finset (I r)} {a b : I r} {L M t : List (I r)}

def orders (S : Finset (I r)) : Finset (List (I r)) := S.toList.permutations.toFinset

theorem mem_orders : t ∈ orders S ↔ t.Nodup ∧ ∀ v, v ∈ t ↔ v ∈ S := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro hp
    exact ⟨hp.nodup_iff.mpr (Finset.nodup_toList _),
      fun v => hp.mem_iff.trans Finset.mem_toList⟩
  · rintro ⟨hn,he⟩
    exact (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr
      (fun v => (he v).trans Finset.mem_toList.symm)

theorem order_length (ht : t ∈ orders S) : t.length = S.card := by
  rw [orders, List.mem_toFinset, List.mem_permutations] at ht
  exact ht.length_eq.trans (Finset.length_toList _)

theorem order_erase (b : I r) (ht : t ∈ orders S) : t.erase b ∈ orders (S.erase b) := by
  obtain ⟨hn,he⟩ := mem_orders.mp ht
  refine mem_orders.mpr ⟨hn.erase _, ?_⟩
  intro v
  rw [hn.mem_erase_iff, Finset.mem_erase, he]

theorem order_split (ha : a ∈ S) (ht : t ∈ orders S) : ∃ L M, t = L ++ a :: M :=
  List.mem_iff_append.mp (((mem_orders.mp ht).2 a).mpr ha)

theorem order_one (a : I r) : orders {a} = {[a]} := by
  ext t
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨L,M,rfl⟩ := order_split (Finset.mem_singleton_self a) h
    have hl := order_length h
    simp only [List.length_append, List.length_cons, Finset.card_singleton] at hl
    have hL : L = [] := List.length_eq_zero_iff.mp (by omega)
    have hM : M = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hL, hM]; rfl
  · rintro rfl
    simp [mem_orders]

theorem whole_order (ht : t.Nodup) (hl : t.length = r) : t ∈ orders Finset.univ := by
  have he : t.toFinset = Finset.univ := Finset.eq_univ_of_card t.toFinset
    (by rw [List.toFinset_card_of_nodup ht, Fintype.card_fin, hl])
  exact mem_orders.mpr ⟨ht, fun v => by rw [← he, List.mem_toFinset]⟩

theorem order_avoid (ht : L ++ a :: M ∈ orders (S.erase b)) :
    a ≠ b ∧ a ∉ L ∧ b ∉ L ∧ a ∉ M ∧ b ∉ M := by
  obtain ⟨hn,he⟩ := mem_orders.mp ht
  have hb : b ∉ L ++ a :: M := fun h => Finset.notMem_erase b S ((he _).mp h)
  have hb' : b ∉ L ∧ b ≠ a ∧ b ∉ M := by simpa using hb
  obtain ⟨_,hm,hd⟩ := List.nodup_append.mp hn
  exact ⟨hb'.2.1.symm, fun h => hd a h a (List.mem_cons_self ..) rfl, hb'.1,
    (List.nodup_cons.mp hm).1, hb'.2.2⟩

theorem order_fill (hb : b ∈ S) (ht : L ++ a :: M ∈ orders (S.erase b)) :
    L ++ a :: b :: M ∈ orders S ∧ L ++ b :: a :: M ∈ orders S := by
  obtain ⟨hab,_,hbl,_,hbm⟩ := order_avoid ht
  obtain ⟨hn,he⟩ := mem_orders.mp ht
  obtain ⟨hnl,hnm,hd⟩ := List.nodup_append.mp hn
  have hnd : (L ++ a :: b :: M).Nodup := by
    refine List.nodup_append.mpr ⟨hnl, ?_, ?_⟩
    · obtain ⟨ha,hm⟩ := List.nodup_cons.mp hnm
      simp [hab, ha, hbm, hm]
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hd x hx _ (List.mem_cons_self ..)
      rcases List.mem_cons.mp hy with rfl|hy
      · exact fun h => hbl (h ▸ hx)
      exact hd x hx y (List.mem_cons_of_mem _ hy)
  have hem : ∀ v, v ∈ L ++ a :: b :: M ↔ v ∈ S := by
    intro v
    by_cases hv : v = b
    · subst v; simp [hb]
    · simpa [hv] using he v
  have hp := List.Perm.append_left L (List.Perm.swap b a M)
  exact ⟨mem_orders.mpr ⟨hnd,hem⟩,
    mem_orders.mpr ⟨hp.nodup_iff.mp hnd, fun v => hp.mem_iff.symm.trans (hem v)⟩⟩

theorem order_unfill (hab : a ≠ b) (hb : b ∉ L) :
    (L ++ a :: b :: M).erase b = L ++ a :: M ∧
    (L ++ b :: a :: M).erase b = L ++ a :: M := by
  simp [List.erase_append_right _ hb, hab]

theorem order_unique {x y : List (I r)} (hL : a ∉ L) (hx : a ∉ x)
    (e : x ++ a :: y = L ++ a :: M) : x = L ∧ y = M := by
  have he := congrArg (List.idxOf a) e
  rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_notMem hL,
    List.idxOf_cons_self, List.idxOf_cons_self, Nat.add_zero, Nat.add_zero] at he
  have hh := List.append_inj e he
  exact ⟨hh.1,(List.cons.inj hh.2).2⟩

theorem order_recover (hn : t.Nodup) (hL : a ∉ L) (ht : t.erase b = L ++ a :: M)
    {x y : List (I r)} (hs : t = x ++ a :: b :: y ∨ t = x ++ b :: a :: y) :
    t = L ++ a :: b :: M ∨ t = L ++ b :: a :: M := by
  rcases hs with rfl | rfl
  · obtain ⟨hab,hax,hbx,_⟩ := apart hn
    rw [(order_unfill hab hbx).1] at ht
    obtain ⟨rfl,rfl⟩ := order_unique hL hax ht
    exact Or.inl rfl
  · obtain ⟨hba,hbx,hax,_⟩ := apart hn
    rw [(order_unfill hba.symm hbx).2] at ht
    obtain ⟨rfl,rfl⟩ := order_unique hL hax ht
    exact Or.inr rfl

end EPR.OS
end
end

section
/- Every adjacent pair in a reading sees the same 27-dimensional system
   as the first contracted edge, including the factor 1/10 in the data. -/
noncomputable section
namespace EPR.OS
variable {K : Type} [Field K] {r : ℕ}

theorem pair_slots (l m : List U) (h : l.length + (m.length + 1 + 1) = r) :
    ∃ (L M : List (I r)) (i j : I r) (c : I r → U), (L ++ i :: j :: M).Nodup ∧
      (L ++ i :: j :: M).length = r ∧ L.map c = l ∧ M.map c = m := by
  let V := List.finRange r
  have hv : V.length = r := List.length_finRange
  let L := V.take l.length
  have hL : L.length = l.length := by
    rw [show L = V.take l.length from rfl, List.length_take, hv, Nat.min_eq_left (by omega)]
  have hd : (V.drop l.length).length = m.length + 1 + 1 := by
    rw [List.length_drop, hv]; omega
  have he : ∃ i j M, V.drop l.length = i :: j :: M := by
    cases e : V.drop l.length with
    | nil => rw [e] at hd; simp at hd
    | cons i T =>
      cases T with
      | nil => rw [e] at hd; simp at hd
      | cons j M => exact ⟨i,j,M,rfl⟩
  obtain ⟨i,j,M,hM⟩ := he
  have heq : L ++ i :: j :: M = V := by
    rw [← hM]; exact List.take_append_drop _ _
  let z := l ++ (0 : U) :: 0 :: m
  have hz : z.length = r := by simpa only [z, List.length_append, List.length_cons] using h
  let c := slot z hz
  have hm : L.map c ++ c i :: c j :: M.map c = z := by
    rw [← List.map_cons, ← List.map_cons, ← List.map_append, heq]
    exact slot_range _ _
  have hx := List.append_inj hm ((List.length_map (f := c)).trans hL)
  exact ⟨L,M,i,j,c,by rw [heq]; exact List.nodup_finRange _,
    heq ▸ hv, hx.1, (List.cons.inj (List.cons.inj hx.2).2).2⟩

theorem color_update {A B : Type} (f : A → B) (c : I r → A) (i j : I r) (x y : A) :
    f ∘ Function.update (Function.update c i x) j y =
      Function.update (Function.update (f ∘ c) i (f x)) j (f y) := by
  funext a
  by_cases ha : a = j
  · subst a; simp
  by_cases hb : a = i
  · subst a; simp [ha]
  simp [ha, hb]

theorem alpha_relation {X : Y K r} (hX : mixed (ones r) X) (l m : List U) :
    ∃ p : U → K, ∀ x y,
      alpha X (l ++ x :: y :: m) + alpha X (l ++ y :: x :: m) =
        ∑ t, (C x y t : K) * p t := by
  by_cases h : l.length + (m.length + 1 + 1) = r
  · obtain ⟨L,M,i,j,c,hn,hl,heL,heM⟩ := pair_slots l m h
    obtain ⟨hij,hil,hjl,him,hjm⟩ := apart hn
    obtain ⟨s,H,hv⟩ := pair_view_rev (n := r - 1) (K := K) hij hil hjl him hjm
    obtain ⟨v,w,A,_,_,hw⟩ := hX.2.2 (i,j) hij (w₁ ∘ c) H
    refine ⟨fun t => s * w t / 10, ?_⟩
    intro x y
    let d := Function.update (Function.update c i x) j y
    have hi : d i = x := by simp [d, hij]
    have hj : d j = y := by simp [d]
    have hL : L.map d = l := (map_update₂ c x y hil hjl).trans heL
    have hM : M.map d = m := (map_update₂ c x y him hjm).trans heM
    have hperm : (L ++ i :: j :: M).Perm (L ++ j :: i :: M) :=
      List.Perm.append_left L (List.Perm.swap j i M)
    have ha := alpha_read_rev hX d _ hn hl
    have hb := alpha_read_rev hX d _ (hperm.nodup_iff.mp hn) (hperm.length_eq.symm.trans hl)
    simp only [List.map_append, List.map_cons, hi, hj, hL, hM] at ha hb
    rw [ha, hb, hv (hX.2.1.1 (w₁ ∘ d))]
    have hc : w₁ ∘ d = Function.update (Function.update (w₁ ∘ c) i (w₁ x)) j (w₁ y) :=
      color_update w₁ c i j x y
    have hp := (hw (w₁ x) (w₁ y) ⟨g_w₁ _, g_w₁ _⟩).trans (pack_11 v w A x y)
    dsimp only at hp
    rw [hc, hp, b, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [C₁₂ t x y, C₂₃ x t y]
    ring
  · refine ⟨0,?_⟩
    intro x y
    rw [alpha_vanish _ (by simpa only [List.length_append, List.length_cons] using h),
      alpha_vanish _ (by simpa only [List.length_append, List.length_cons] using h)]
    simp

end EPR.OS
end
end

section
/- Group paths by the order remaining after one contraction.  The only
   nonzero terms in a group come from the two adjacent insertions. -/
noncomputable section
namespace EPR.OS
open EdgeOps
variable {K : Type} [Field K] {r : ℕ} {S : Finset (I r)} {a b : I r} {L M : List (I r)}

def paths (S : Finset (I r)) (q : List (I r) → K) (H : List (G r)) : K :=
  ∑ t ∈ orders S, q t * eval (chain t) H

def part (S : Finset (I r)) (q : List (I r) → K) (a b : I r) (H : List (G r))
    (s : List (I r)) : K :=
  ∑ t ∈ orders S with t.erase b = s, q t * eval (chain t) ((a,b) :: H)

theorem paths_parts (S : Finset (I r)) (q : List (I r) → K) (a b : I r) (H : List (G r)) :
    paths S q ((a,b) :: H) = ∑ t ∈ orders (S.erase b), part S q a b H t :=
  (Finset.sum_fiberwise_of_maps_to (g := fun t : List (I r) => t.erase b)
    (s := orders S) (t := orders (S.erase b)) (fun _ ht => order_erase b ht) _).symm

theorem part_adj (hb : b ∈ S) (ht : L ++ a :: M ∈ orders (S.erase b))
    (q : List (I r) → K) (H : List (G r)) :
    part S q a b H (L ++ a :: M) =
      ((-1 : K) ^ L.length * (q (L ++ a :: b :: M) + q (L ++ b :: a :: M))) *
        eval (chain (L ++ a :: M)) H := by
  obtain ⟨hab,hLa,hLb,hMa,hMb⟩ := order_avoid ht
  obtain ⟨hf,hg⟩ := order_fill hb ht
  obtain ⟨he,hd⟩ := order_unfill (M := M) hab hLb
  have hp : L ++ a :: b :: M ≠ L ++ b :: a :: M :=
    fun h => hab (List.cons.inj (List.append_cancel_left h)).1
  have hs : {L ++ a :: b :: M, L ++ b :: a :: M} ⊆
      (orders S).filter (fun t => t.erase b = L ++ a :: M) := by
    intro t h
    rcases Finset.mem_insert.mp h with rfl|hh
    · exact Finset.mem_filter.mpr ⟨hf,he⟩
    · rw [Finset.mem_singleton.mp hh]
      exact Finset.mem_filter.mpr ⟨hg,hd⟩
  unfold part
  rw [← Finset.sum_subset hs, Finset.sum_pair hp,
    chain_contract hab hLa hLb hMa hMb (Or.inl ⟨rfl,rfl⟩),
    chain_contract hab hLa hLb hMa hMb (Or.inr ⟨rfl,rfl⟩)]
  · ring
  · intro t ht' h
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp ht'
    apply mul_eq_zero_of_right
    by_contra hn
    obtain ⟨x,y,hxy⟩ := chain_support t H hn
    apply h
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact order_recover (mem_orders.mp hm).1 hLa hh hxy

theorem paths_contract (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (q q' : List (I r) → K) (H : List (G r))
    (hq : ∀ L M, L ++ a :: M ∈ orders (S.erase b) →
      q' (L ++ a :: M) = (-1 : K) ^ L.length * (q (L ++ a :: b :: M) + q (L ++ b :: a :: M))) :
    paths S q ((a,b) :: H) = paths (S.erase b) q' H := by
  rw [paths_parts]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨L,M,rfl⟩ := order_split (Finset.mem_erase.mpr ⟨hab,ha⟩) ht
  rw [part_adj hb ht, hq L M ht]

theorem paths_mem (q : List (I r) → K) :
    paths Finset.univ q ∈ edge (r - 1) := by
  have he : paths Finset.univ q = ∑ t ∈ orders Finset.univ, q t • eval (chain t) := by
    funext H
    simp [paths, Finset.sum_apply]
  rw [he]
  apply Submodule.sum_mem
  intro t ht
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨chain t, by rw [chain_length, order_length ht, Finset.card_fin], rfl⟩)

theorem paths_perm (σ : Equiv.Perm (I r)) (q q' : List (I r) → K)
    (h : ∀ t, q' (t.map σ) = q t) (H : List (G r)) :
    paths Finset.univ q' (H.map (Prod.map σ σ)) = paths Finset.univ q H := by
  have hm (τ : Equiv.Perm (I r)) (t : List (I r)) (ht : t ∈ orders Finset.univ) :
      t.map τ ∈ orders Finset.univ := by
    apply whole_order ((mem_orders.mp ht).1.map τ.injective)
    rw [List.length_map, order_length ht, Finset.card_fin]
  symm
  refine Finset.sum_bij' (fun t _ => t.map σ) (fun t _ => t.map σ.symm) (hm σ) (hm σ.symm)
    (fun t _ => by simp) (fun t _ => by simp) ?_
  intro t _
  rw [h, chain_map]
  exact congrArg (q t * ·) (congrFun (eval_perm σ H) (chain t)).symm

end EPR.OS
end
end

section
/- The accumulated vertex a carries a right-nested commutator of length
   s+1.  Passing that block along a path requires the sign (-1)^(s·pos).
   One more contraction both updates the commutator and increments s. -/
noncomputable section
namespace EPR.OS

variable {K D : Type} [Field K] [Ring D] [Algebra K D] {r : ℕ}
variable (φ : D →ₗ[K] K)

def step (s : ℕ) (u v : D) := v * u - (-1 : D) ^ (s+1) * (u * v)

def weighted (f : I r → D) (a : I r) (s : ℕ) (t : List (I r)) : K :=
  (-1 : K) ^ (s * t.idxOf a) * φ ((t.reverse.map f).prod)

theorem step_weight (s n : ℕ) (u v x y : D) :
    (-1 : K) ^ ((s+1) * n) * φ (y * (step s u v * x)) =
      (-1 : K) ^ n * (((-1 : K) ^ (s * n) * φ (y * (v * (u * x)))) +
        ((-1 : K) ^ (s * (n+1)) * φ (y * (u * (v * x))))) := by
  have h : (-1 : D) ^ s * (u * v) = (-1 : K) ^ s • (u * v) := by
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  rw [step, pow_succ (-1 : D), mul_neg_one, neg_mul, sub_neg_eq_add, h, add_mul (v * u),
    smul_mul_assoc, mul_add y, mul_smul_comm, map_add, map_smul, smul_eq_mul,
    mul_assoc v u x, mul_assoc u v x, Nat.add_mul, Nat.one_mul, pow_add, Nat.mul_add,
    Nat.mul_one, pow_add]
  ring

theorem map_update₁ {A : Type} (f : I r → A) {a : I r} (v : A) {L : List (I r)}
    (h : a ∉ L) : L.map (Function.update f a v) = L.map f := by
  apply List.map_congr_left
  intro i hi
  exact Function.update_of_ne (show i ≠ a from fun e => h (e ▸ hi)) _ _

theorem weighted_pair (f : I r → D) (a b : I r) (s : ℕ)
    {L M : List (I r)} (hab : a ≠ b) (hLa : a ∉ L) (hMa : a ∉ M) :
    weighted φ (Function.update f a (step s (f a) (f b))) a (s+1) (L ++ a :: M) =
      (-1 : K) ^ L.length *
        (weighted φ f a s (L ++ a :: b :: M) + weighted φ f a s (L ++ b :: a :: M)) := by
  simp only [weighted, List.idxOf_append_of_notMem hLa, List.idxOf_cons_self,
    List.idxOf_cons_ne _ hab.symm, Nat.add_zero, List.map_reverse, List.map_append, List.map_cons,
    map_update₁ _ _ hLa, map_update₁ _ _ hMa, Function.update_self, List.reverse_append,
    List.reverse_cons, List.prod_append, List.prod_cons, List.map_nil, List.prod_nil, mul_one, mul_assoc]
  exact step_weight φ s _ _ _ _ _

theorem weighted_contract {S : Finset (I r)} (f : I r → D) {a b : I r} (s : ℕ)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (H : List (G r)) :
    paths S (weighted φ f a s) ((a,b)::H) =
      paths (S.erase b) (weighted φ (Function.update f a (step s (f a) (f b))) a (s+1)) H := by
  refine paths_contract ha hb hab _ _ _ ?_
  intro L M ht
  obtain ⟨_,hLa,_,hMa,_⟩ := order_avoid ht
  exact weighted_pair φ _ _ _ _ hab hLa hMa

theorem weighted_hub (X : U → D) (c : I r → U) {S : Finset (I r)} (a : I r)
    (L : List (I r)) (ht : a :: L ∈ orders S) (f : I r → D) (u : U) (P : List U)
    (ha : f a = comb X (u :: P)) (hf : ∀ i ∈ L, f i = X (c i)) :
    paths S (weighted φ f a P.length) (hub a L) =
      φ (comb X (L.reverse.map c ++ u :: P)) := by
  induction L generalizing S f u P with
  | nil =>
    have hs : S = {a} := by
      ext i
      rw [← (mem_orders.mp ht).2, Finset.mem_singleton, List.mem_singleton]
    rw [hs, paths, order_one, Finset.sum_singleton, weighted, List.idxOf_cons_self,
      Nat.mul_zero, pow_zero, one_mul]
    have he : eval (K := K) (chain [a]) (hub a []) = 1 := by simp [eval, chain, hub]
    rw [he, mul_one]
    simp [ha]
  | cons b L ih =>
    have ho := mem_orders.mp ht
    have hab : a ≠ b := fun e => (List.nodup_cons.mp ho.1).1 (List.mem_cons.mpr (.inl e))
    have haS := (ho.2 a).mp (List.mem_cons_self ..)
    have hbS := (ho.2 b).mp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have ht' : a :: L ∈ orders (S.erase b) := by
      simpa [hab] using order_erase b ht
    rw [hub_cons, weighted_contract φ f _ haS hbS hab]
    let f' := Function.update f a (step P.length (f a) (f b))
    have ha' : f' a = comb X (c b :: u :: P) := by
      rw [show f' a = step P.length (f a) (f b) from Function.update_self ..,
        ha, hf b (List.mem_cons_self ..), comb]
      rfl
    have hf' : ∀ i ∈ L, f' i = X (c i) := by
      intro i hi
      have hia : i ≠ a := fun e =>
        (List.nodup_cons.mp ho.1).1 (List.mem_cons_of_mem _ (e ▸ hi))
      exact (Function.update_of_ne hia _ _).trans (hf i (List.mem_cons_of_mem _ hi))
    simpa only [List.length_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append] using ih ht' f' (c b) (u :: P) ha' hf'

theorem paths_hub (X : U → D) (c : I r → U) (a : I r) (L : List (I r))
    (ht : a :: L ∈ orders Finset.univ) :
    paths Finset.univ (fun t => φ (word X (t.reverse.map c))) (hub a L) =
      φ (comb X ((a :: L).reverse.map c)) := by
  have he : (fun t : List (I r) => φ (word X (t.reverse.map c))) =
      weighted φ (X ∘ c) a 0 := by
    funext t
    simp only [word, List.map_map, weighted, Nat.zero_mul, pow_zero, one_mul]
  rw [he]
  simpa only [List.length_nil, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using
    weighted_hub φ X c a L ht (X ∘ c) (c a) [] (by rw [comb]; rfl) (fun _ _ => rfl)

end EPR.OS
end
end

section
/- The quadratic relation holds in any surrounding word.  Summing the
   two adjacent insertions for each contracted path therefore yields a
   raw (1,1) block, and summing the blocks preserves that condition. -/
noncomputable section
open scoped Classical
namespace EPR.OS
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {r : ℕ}

def quad (η : List U → K) : Prop :=
  ∀ l m : List U, ∃ p : U → K, ∀ x y, η (l ++ x :: y :: m) + η (l ++ y :: x :: m) =
    ∑ t, (C x y t : K) * p t

theorem word_quad {X : U → D} (hX : Letters K X) (φ : D →ₗ[K] K) :
    quad (fun l => φ (word X l)) := by
  obtain ⟨p,hp⟩ := hX
  intro l m
  refine ⟨fun t => φ (word X l * (p t * word X m)), ?_⟩
  intro x y
  simp only [word_append, word_cons]
  rw [← map_add, ← mul_add, ← mul_assoc (X x) (X y), ← mul_assoc (X y) (X x),
    ← add_mul, hp, Finset.sum_mul, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]

def coeff (η : List U → K) (c : I r → W) (t : List (I r)) :=
  η (t.reverse.map (idx ∘ c))

def form (r : ℕ) (η : List U → K) : Y K r :=
  fun c => if g ∘ c = ones r then paths Finset.univ (coeff η c) else 0

theorem form_base (η : List U → K) :
    base (r-1) (fun σ => ones r ∘ σ = ones r) (form r η) := by
  constructor
  · intro c
    unfold form
    split
    · exact paths_mem _
    · exact Submodule.zero_mem _
  · intro σ _ c H
    have he : g ∘ (c ∘ σ.symm) = ones r ↔ g ∘ c = ones r := by
      constructor
      · intro h
        funext i
        simpa only [Function.comp_apply, Equiv.symm_apply_apply, ones] using congrFun h (σ i)
      · intro h
        exact funext fun i => congrFun h (σ.symm i)
    unfold form
    simp only [he]
    split
    · refine paths_perm σ _ _ ?_ _
      intro t
      simp [coeff, ← List.map_reverse, List.map_map, Function.comp_def]
    · rfl

theorem raw_ones [CharZero K] {F : M K} (p : U → K)
    (h : ∀ x y : U, F (w₁ x) (w₁ y) = ∑ t, (C x y t : K) * p t) :
    raw (fun i j => g i = 1 ∧ g j = 1) F := by
  refine ⟨0, (10 : K) • p, 0, 0, by intros; simp, ?_⟩
  intro i j hij
  change F i j = pack 0 ((10 : K) • p) 0 i j
  rw [← one_color hij.1, ← one_color hij.2, h, pack_11, b, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [Pi.smul_apply, smul_eq_mul, C₁₂ t _ _, C₂₃ _ t _]
  ring

theorem part_raw [CharZero K] {η : List U → K} (hη : quad η) (c : I r → W)
    {a b : I r} (hab : a ≠ b) (H : List (G r)) {t : List (I r)}
    (ht : t ∈ orders (Finset.univ.erase b)) :
    raw (fun i j => g i = 1 ∧ g j = 1)
      (fun i j => part Finset.univ (coeff η (recolor c (a,b) i j)) a b H t) := by
  obtain ⟨L,M,rfl⟩ := order_split (Finset.mem_erase.mpr ⟨hab,Finset.mem_univ a⟩) ht
  obtain ⟨_,hLa,hLb,hMa,hMb⟩ := order_avoid ht
  obtain ⟨p,hp⟩ := hη (M.reverse.map (idx ∘ c)) (L.reverse.map (idx ∘ c))
  refine raw_ones (fun z => (-1 : K) ^ L.length * p z * eval (chain (L ++ a :: M)) H) ?_
  intro x y
  let d := recolor c (a,b) (w₁ x) (w₁ y)
  have hL : L.reverse.map (idx ∘ d) = L.reverse.map (idx ∘ c) := by
    unfold d recolor
    rw [color_update]
    exact map_update₂ _ _ _ (by simpa using hLa) (by simpa using hLb)
  have hM : M.reverse.map (idx ∘ d) = M.reverse.map (idx ∘ c) := by
    unfold d recolor
    rw [color_update]
    exact map_update₂ _ _ _ (by simpa using hMa) (by simpa using hMb)
  have ha : (idx ∘ d) a = x := by simp [d, recolor, hab]
  have hb : (idx ∘ d) b = y := by simp [d, recolor]
  change part Finset.univ (coeff η d) a b H (L ++ a :: M) = _
  rw [part_adj (Finset.mem_univ _) ht]
  simp only [coeff, List.reverse_append, List.reverse_cons, List.map_append, List.map_cons,
    hL, hM, ha, hb, List.append_assoc, List.cons_append, List.nil_append]
  rw [add_comm (η _), hp, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem form_test [CharZero K] {η : List U → K} (hη : quad η) :
    test (form r η) (fun _ => raw (fun i j => g i = 1 ∧ g j = 1)) := by
  rintro ⟨a,b⟩ hab c H
  change a ≠ b at hab
  change raw _ (fun i j => form r η (recolor c (a,b) i j) ((a,b) :: H))
  by_cases hc : ∀ v, v ≠ a → v ≠ b → g (c v) = 1
  · let F := fun t : List (I r) => fun i j : W =>
      part Finset.univ (coeff η (recolor c (a,b) i j)) a b H t
    have hs : raw (fun i j => g i = 1 ∧ g j = 1)
        (∑ t ∈ orders (Finset.univ.erase b), F t) :=
      (rawSpace K _).sum_mem (fun _ ht => part_raw hη c hab H ht)
    refine raw_restrict hs (fun _ _ h => h) ?_
    intro i j hij
    have hd : g ∘ recolor c (a,b) i j = ones r := by
      funext v
      change g (recolor c (a,b) i j v) = 1
      by_cases h : v = a
      · subst v; simpa [recolor, hab] using hij.1
      by_cases h' : v = b
      · subst v; simpa [recolor] using hij.2
      rw [recolor_else _ _ _ _ _ h h']
      exact hc v h h'
    simp only [form, ite_eq_left hd, paths_parts, Finset.sum_apply, F]
  · refine raw_restrict (raw_zero (K := K) (fun _ _ => True)) (fun _ _ _ => trivial) ?_
    intro i j _
    have hd : g ∘ recolor c (a,b) i j ≠ ones r := by
      intro h
      apply hc
      intro v ha hb
      have he := congrFun h v
      rw [Function.comp_apply, recolor_else _ _ _ _ _ ha hb] at he
      exact he
    rw [form, ite_eq_right hd]; rfl

theorem form_mixed [CharZero K] {η : List U → K} (hη : quad η) :
    mixed (ones r) (form r η) := by
  refine ⟨?_,form_base η,form_test hη⟩
  funext c
  by_cases hc : g ∘ c = ones r
  · exact cut_applies _ _ _ hc
  · rw [cut_vanishes _ _ _ hc, form, ite_eq_right hc]

end EPR.OS
end
end

section
/- Finite-dimensionality follows from the finite set of label readings.
   A projection onto the span of the combs extends each dual functional
   linearly.  Its path sum recovers the functional on every comb. -/
noncomputable section
namespace EPR.OS
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {r : ℕ}

theorem finite_mixed (K : Type) [Field K] {r : ℕ} (hr : 2 ≤ r) :
    Module.Finite K ↥(mixedSpace K (ones r)) := by
  let F : ↥(mixedSpace K (ones r)) →ₗ[K] ((I r → U) → K) := {
    toFun X c := alpha X.val ((List.finRange r).map c)
    map_add' X Y := funext fun _ => alpha_add X.val Y.val _
    map_smul' c X := funext fun _ => alpha_smul c X.val _ }
  apply Module.Finite.of_injective F
  rw [injective_iff_map_eq_zero]
  intro X h
  apply Subtype.ext
  apply alpha_zero hr ((mem_mixedSpace _).mp X.property)
  intro l
  by_cases hl : l.length = r
  · have he : alpha X.val ((List.finRange r).map (slot l hl)) = 0 := congrFun h (slot l hl)
    rwa [slot_range] at he
  · exact alpha_vanish _ hl

theorem form_read (X : U → D) (φ : D →ₗ[K] K) (hr : 2 ≤ r) (l : List U) (hl : l.length = r) :
    alpha (form r (fun t => φ (word X t))) l = φ (comb X l) := by
  let c := slot l hl
  have hc : g ∘ (w₁ ∘ c) = ones r := funext fun i => g_w₁ (c i)
  have he : idx ∘ (w₁ ∘ c) = c := funext fun i => idx_w₁ (c i)
  have hm : (List.finRange r).reverse ∈ orders Finset.univ :=
    whole_order (List.nodup_reverse.mpr (List.nodup_finRange r)) (by simp)
  have hs : (List.finRange r).reverse.reverse.map c = l := by
    rw [List.reverse_reverse]; exact slot_range _ _
  rw [alpha, dite_eq_left hl, form, ite_eq_left hc]
  change view (paths Finset.univ (coeff _ (w₁ ∘ c))) _ = _
  unfold coeff
  rw [he]
  cases ht : (List.finRange r).reverse with
  | nil =>
    have hn := congrArg List.length ht
    simp at hn
    omega
  | cons a L =>
    rw [ht] at hm hs
    rw [view_cons, paths_hub φ X c a L hm, hs]

theorem form_add (r : ℕ) (η θ : List U → K) :
    form r (fun l => η l + θ l) = form r η + form r θ := by
  funext c H
  by_cases hc : g ∘ c = ones r <;>
    simp [form, hc, paths, coeff, add_mul, Finset.sum_add_distrib]

theorem form_smul (r : ℕ) (a : K) (η : List U → K) :
    form r (fun l => a • η l) = a • form r η := by
  funext c H
  by_cases hc : g ∘ c = ones r <;>
    simp [form, hc, paths, coeff, Finset.mul_sum, mul_assoc]

theorem dims_lower_letters [CharZero K] (X : U → D) (hX : Letters K X) (hr : 2 ≤ r) :
    Module.finrank K ↥(lies K X r) ≤ dims K r := by
  let T := lies K X r
  obtain ⟨π,hπ⟩ := T.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr T.subtype_injective)
  let F : Module.Dual K ↥T →ₗ[K] ↥(mixedSpace K (ones r)) := {
    toFun φ := ⟨form r (fun l => φ (π (word X l))),
      (mem_mixedSpace _).mpr (form_mixed (word_quad hX (φ.comp π)))⟩
    map_add' φ ψ := Subtype.ext (form_add r (fun l => φ (π (word X l))) (fun l => ψ (π (word X l))))
    map_smul' a φ := Subtype.ext (form_smul r a (fun l => φ (π (word X l)))) }
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro φ h
    have he : form r (fun l => (φ.comp π) (word X l)) = 0 := congrArg Subtype.val h
    have hk : T ≤ LinearMap.ker (φ.comp π) := by
      apply Submodule.span_le.mpr
      rintro z ⟨l,hl,rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← form_read X (φ.comp π) hr l hl, he]
      rw [alpha, dite_eq_left hl]
      cases (List.finRange r).reverse <;> rfl
    apply LinearMap.ext
    intro v
    have hz := LinearMap.mem_ker.mp (hk v.property)
    change φ (π (T.subtype v)) = 0 at hz
    rw [show π (T.subtype v) = v from LinearMap.congr_fun hπ v] at hz
    exact hz
  have := finite_mixed K hr
  have hdim := LinearMap.finrank_le_finrank_of_injective hi
  rw [Subspace.dual_finrank_eq] at hdim
  exact hdim

theorem dims_lower [CharZero K] (X : U → D) (hX : Universal K X) (hr : 2 ≤ r) :
    Module.finrank K ↥(lies K X r) ≤ dims K r :=
  dims_lower_letters X hX.1 hr

end EPR.OS
end
end
