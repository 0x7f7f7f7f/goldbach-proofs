import Conjectures.Bsd.PortErStripZeroFree.L030

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- PlanarCrossing/Cut/Relabelling.lean
section
open Classical

namespace GaussianFoundations.Seed.Cut

variable {W W' L L' E E' X : Type}

def relabel (f : W → W') (v : List (Port W)) : List (Port W') := v.map fun d => (f d.1, d.2)

lemma rename_eq (f : E → E') : rename (L := L) f = relabel (Sum.map id f) := rfl

lemma relabel_relabel (f : W → W') (g : W' → X) (v) : relabel g (relabel f v) = relabel (fun w => g (f w)) v := by
  simp [relabel]

lemma relabel_eq_iff {f g : W → W'} {v} : relabel f v = relabel g v ↔ ∀ d ∈ v, f d.1 = g d.1 := by
  simp only [relabel, List.map_inj_left, Prod.mk.injEq, and_true]

lemma relabel_eq_self {f : W → W} {v : List (Port W)} (h : ∀ d ∈ v, f d.1 = d.1) : relabel f v = v :=
  (relabel_eq_iff (g := id).2 h).trans (by simp [relabel])

lemma allPorts_relabel (f : W → W') (G : Net W) :
    allPorts (G.map (relabel f)) = (allPorts G).map fun d => (f d.1, d.2) := by
  simp [allPorts, Multiset.bind_map, Multiset.map_bind, relabel]

lemma relabel_rim_eq_rim_map (a : L → L') (f : E → E') (ls) : relabel (Sum.map a f) (outerVertex ls) = outerVertex (ls.map a) := by
  simp [relabel, outerVertex]

lemma paired_relabel (f : W → W') {G : Net W} (h : Paired G) : Paired (G.map (relabel f)) := by
  rw [Paired, allPorts_relabel]
  conv_rhs => rw [← h]
  simp only [Multiset.map_map]; rfl

lemma paired_rim_map_relabel (a : L → L') (f : E → E') {ls} {G : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ G)) :
    Paired (outerVertex (ls.map a) ::ₘ G.map (relabel (Sum.map a f))) := by
  simpa only [Multiset.map_cons, relabel_rim_eq_rim_map] using paired_relabel (Sum.map a f) h

lemma paired_rename (f : E → E') {ls} {G : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ G)) :
    Paired (outerVertex ls ::ₘ G.map (rename f)) := by
  simpa only [List.map_id, rename_eq] using paired_rim_map_relabel id f h

lemma mem_any {G : Net W} (h : Paired G) {w s} (hd : (w, s) ∈ allPorts G) (s') : (w, s') ∈ allPorts G := by
  have : (w, !s) ∈ allPorts G := h ▸ Multiset.mem_map_of_mem mate hd
  cases s <;> cases s' <;> assumption

lemma inner_any {ls} {G : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ G)) {e s} (hd : (.inr e, s) ∈ allPorts G) (s') :
    (.inr e, s') ∈ allPorts G := by
  simpa [outerVertex] using mem_any h (w := .inr e) (s := s) (by simp [hd]) s'

lemma leg_mem {ls} {G : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ G)) {l} (hl : l ∈ ls) : (.inl l, true) ∈ allPorts G := by
  simpa [outerVertex] using mem_any h (w := .inl l) (s := false) (by simp [outerVertex, hl]) true

lemma exists_factor [Nonempty X] {ls} {G : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ G)) {u : E → E'}
    (hn : (allPorts (G.map (rename u))).Nodup) (g : E → X) : ∃ f, ∀ v ∈ G, rename f (rename u v) = rename g v := by
  rw [rename_eq, allPorts_relabel] at hn
  have inj : Function.Injective fun e : {e // (.inr e, true) ∈ allPorts G} => u e := fun e e' he =>
    Subtype.ext (by simpa using Multiset.inj_on_of_nodup_map hn _ e.2 _ e'.2 (by simpa using he))
  refine ⟨Function.extend (fun e : {e // (.inr e, true) ∈ allPorts G} => u e) (g ·) fun _ => Classical.arbitrary X,
    fun v hv => ?_⟩
  simp only [rename_eq, relabel_relabel, relabel_eq_iff]
  rintro ⟨l | e, s⟩ hd
  · rfl
  · exact congrArg Sum.inr (inj.extend_apply _ _ ⟨e, inner_any h (mem_allPorts.2 ⟨v, hv, hd⟩) _⟩)

lemma rename_id (v : List (Port (L ⊕ E))) : rename id v = v := by simp [rename]

lemma turns_relabel (f : W → W') (φ : Port W' → ZMod 2) (a b v) :
    Turns φ a (relabel f v) b ↔ Turns (fun d => φ (f d.1, d.2)) a v b := by
  induction v generalizing a with
  | nil => rfl
  | cons d v ih => exact and_congr Iff.rfl (ih _)

lemma disc_relabel {ls : List L} {ls' : List L'} {G : Net (L ⊕ E)} (h : IsDisc ls G) (F : L ⊕ E → L' ⊕ E')
    (σ : L' ⊕ E' → L ⊕ E) (hσ : ∀ d ∈ allPorts G, σ (F d.1) = d.1) (hr : relabel F (outerVertex ls) = outerVertex ls')
    (hl : ∀ l, (.inl l, false) ∉ allPorts (G.map (relabel F))) : IsDisc ls' (G.map (relabel F)) := by
  have e : outerVertex ls' ::ₘ G.map (relabel F) = (outerVertex ls ::ₘ G).map (relabel F) := by rw [Multiset.map_cons, hr]
  refine ⟨e ▸ paired_relabel F h.paired, ?_, hl, ⟨?_, fun c hc => ?_⟩, ?_⟩
  · rw [allPorts_relabel]
    refine h.nodup.map_on fun d hd d' hd' he => ?_
    rw [Prod.mk.injEq] at he
    exact Prod.ext (by rw [← hσ d hd, he.1, hσ d' hd']) he.2
  · exact Multiset.forall_mem_map_iff.2 fun v hv => by simpa [relabel] using h.linked.ne v hv
  · simp only [allPorts_relabel, Multiset.forall_mem_map_iff] at hc ⊢
    simp only [relabel, List.forall_mem_map] at hc
    exact h.linked.spread (fun w => c (F w)) hc
  have hσ' : ∀ d ∈ allPorts (outerVertex ls ::ₘ G), σ (F d.1) = d.1 := by
    intro d hd
    rw [allPorts_cons, Multiset.mem_add] at hd
    obtain hd | hd := hd
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd
      exact hσ (.inl l, true) (leg_mem h.paired (List.mem_reverse.1 hl))
    · exact hσ d hd
  have hp := h.paired
  have hq := h.plane
  rw [e]
  generalize outerVertex ls ::ₘ G = K at hσ' hp hq
  intro c hc
  obtain ⟨φ, h1, h2⟩ := hq (fun w => if (w, true) ∈ allPorts K then c (F w) else 0) ⟨fun v hv => by
    refine Eq.trans ?_ (hc.even _ (Multiset.mem_map_of_mem _ hv))
    rw [relabel, List.map_map]
    exact congrArg _ (List.map_congr_left fun d hd => ite_eq_left (mem_any hp (mem_allPorts.2 ⟨v, hv, hd⟩) _)),
    fun d hd => ite_eq_right fun h => hd (mem_any hp h _)⟩
  refine ⟨fun d => φ (σ d.1, d.2), ?_, Multiset.forall_mem_map_iff.2 fun v hv => ?_⟩
  · rw [allPorts_relabel]
    refine Multiset.forall_mem_map_iff.2 fun d hd => ?_
    simpa [hσ' d hd, mem_any hp hd true, mate] using h1 d hd
  · simp only [← turns_relabel, relabel_relabel]
    rw [relabel_eq_self fun d hd => hσ' d (mem_allPorts.2 ⟨v, hv, hd⟩)]
    exact h2 v hv

lemma disc_of_rename {ls : List ℕ} {G : Net (ℕ ⊕ E)} {u : E → E'} (hp : Paired (outerVertex ls ::ₘ G))
    (h : IsDisc ls (G.map (rename u))) : IsDisc ls G := by
  obtain ⟨f, hf⟩ := exists_factor (X := ℕ ⊕ E) hp h.nodup Sum.inr
  have hf : ∀ d ∈ allPorts G, Sum.elim .inl f (Sum.map id u d.1) = d.1 := by
    intro d hd
    obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
    have := hf v hv
    simp only [rename_eq, relabel_relabel, relabel_eq_iff] at this
    have := this d hd
    obtain ⟨l | e, s⟩ := d
    · rfl
    · simpa using this
  have e : (G.map (rename u)).map (relabel (Sum.elim .inl f)) = G := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun v hv => ?_).trans G.map_id
    exact (relabel_relabel ..).trans (relabel_eq_self fun d hd => hf d (mem_allPorts.2 ⟨v, hv, hd⟩))
  rw [← e]
  refine disc_relabel h _ (Sum.map id u) ?_ (by simp [relabel, outerVertex]) fun l hl => h.legs l ?_
  · rw [rename_eq, allPorts_relabel]
    exact Multiset.forall_mem_map_iff.2 fun d hd => congrArg _ (hf d hd)
  · rw [e] at hl
    rw [rename_eq, allPorts_relabel]
    exact Multiset.mem_map.2 ⟨_, hl, rfl⟩

lemma eq_of_mem_of_nodup_allPorts {R : Multiset X} {f : X → List (Port W)} (h : (allPorts (R.map f)).Nodup) {s t d} (hs : s ∈ R)
    (ht : t ∈ R) (h1 : d ∈ f s) (h2 : d ∈ f t) : s = t := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hs
  obtain rfl | ht := Multiset.mem_cons.1 ht
  · rfl
  rw [Multiset.map_cons, allPorts_cons, Multiset.nodup_add] at h
  exact (Multiset.disjoint_left.1 h.2.2 h1 (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ ht, h2⟩)).elim

lemma nodup_of_ports {G : Net W} (h : (allPorts G).Nodup) (hne : ∀ v ∈ G, v ≠ []) : G.Nodup := by
  refine Multiset.nodup_iff_ne_cons_cons.2 ?_
  rintro v G rfl
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil v (hne v (by simp))
  rw [allPorts_cons, Multiset.nodup_add] at h
  exact Multiset.disjoint_left.1 h.2.2 hd (by simp [hd])

lemma paired_loose {p G : Net W} (h : (allPorts p).Nodup) {v : List (Port W)} (hv : (v : Multiset _) = loose p) :
    Paired (p + G) ↔ Paired (v ::ₘ G) := by
  have e : ((allPorts p).filter fun d => mate d ∈ allPorts p).map mate = (allPorts p).filter fun d => mate d ∈ allPorts p := by
    refine (((h.filter _).map mate_injective).ext (h.filter _)).2 fun d => ?_
    conv_lhs => rw [← mate_mate d, Multiset.mem_map_of_injective mate_injective]
    simp only [Multiset.mem_filter, mate_mate, and_comm]
  have e' : allPorts p = ((allPorts p).filter fun d => mate d ∈ allPorts p) + loose p := by
    rw [loose]; convert (Multiset.filter_add_not _ _).symm
  generalize ((allPorts p).filter fun d => mate d ∈ allPorts p) = I at e e'
  simp only [Paired, allPorts_add, allPorts_cons, hv, e', add_assoc, Multiset.map_add, e, add_right_inj]

lemma replace_all {Pr : Net W → Prop} {bd : Net W → List (Port W)} {r : Prop → Prop → Prop} (hr : ∀ a, r a a)
    (ht : ∀ a b c, r a b → r b c → r a c) {H : Multiset (Net W)} (h : ∀ p ∈ H, ∀ G, r (Pr (p + G)) (Pr (bd p ::ₘ G)))
    (G) : r (Pr (G + H.join)) (Pr (G + H.map bd)) := by
  induction H using Multiset.induction generalizing G with
  | empty => exact hr _
  | cons p H ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [Multiset.join_cons, add_left_comm]
    refine ht _ _ _ (h.1 _) ?_
    simpa using ih h.2 (bd p ::ₘ G)

lemma paired_join {bd : Net W → List (Port W)} (hb : ∀ p, (bd p : Multiset _) = loose p) {H : Multiset (Net W)}
    (h : ∀ p ∈ H, (allPorts p).Nodup) (v) : Paired (v ::ₘ H.join) ↔ Paired (v ::ₘ H.map bd) :=
  replace_all (Pr := Paired) (r := Iff) Iff.refl (fun _ _ _ => Iff.trans) (fun p hp _ => paired_loose (h p hp) (hb p)) {v}

lemma glue {ι : Type} (S : ι → W → Prop) (y : ι → W → ℕ) (h : ∀ i j w, S i w → S j w → y i w = y j w) :
    ∃ Y : W → ℕ, ∀ i w, S i w → Y w = y i w :=
  ⟨fun w => if e : ∃ i, S i w then y e.choose w else 0, fun i w hw =>
    (dite_eq_left ⟨i, hw⟩).trans (h _ _ _ (Exists.choose_spec (p := (S · w)) _) hw)⟩

end GaussianFoundations.Seed.Cut
end

-- PlanarCrossing/Cut/UncountedShapes.lean
section
open Classical

namespace GaussianFoundations.Seed.Cut

structure PlaneGluingFamily (b M g Q : ℕ) where
  Λ : Type
  Ps : Finset (Net (ℕ ⊕ Λ))
  bd : Net (ℕ ⊕ Λ) → List (Port (ℕ ⊕ Λ))
  bd_eq : ∀ p, (bd p : Multiset _) = loose p
  card : Ps.card ≤ (M + b + 1) ^ Q
  size : ∀ p ∈ Ps, p ≠ 0 ∧ p.card ≤ Q ∧ bd p ≠ []
  nodup : ∀ p ∈ Ps, (allPorts p).Nodup
  vertex : ∀ p ∈ Ps, ∀ v ∈ p, v ≠ [] ∧ v.length ≤ 3 ∧ ∀ l, (.inl l, false) ∉ v
  sound : ∀ H : Multiset _, (∀ p ∈ H, p ∈ Ps) → Paired (outerVertex (List.range b) ::ₘ H.map bd) →
    H.card ≤ Q * M ∧ IsDisc (List.range b) (H.map bd) ∧ IsDisc (List.range b) H.join ∧
      g * (H.map fun p => (bd p).length).sum ≤ H.join.card + g * b
  tight : ∀ ls (H : Multiset _), (∀ p ∈ H, p ∈ Ps) → Paired (outerVertex ls ::ₘ H.map bd) → ls.count 0 = 1 →
    ls.Perm (List.range b)
  exist : ∀ G : Net (ℕ ⊕ ℕ), IsDisc (List.range b) G → G.card ≤ M → (∀ v ∈ G, v.length ≤ 3) →
    ∃ (H : Multiset _) (u : Λ → ℕ), (∀ p ∈ H, p ∈ Ps) ∧ Paired (outerVertex (List.range b) ::ₘ H.map bd) ∧
      H.join.map (rename u) = G ∧ ∀ (H' : Multiset _) (u' : Λ → ℕ), (∀ p ∈ H', p ∈ Ps) →
        Paired (outerVertex (List.range b) ::ₘ H'.map bd) → H'.join.map (rename u') = G →
        H' = H ∧ ∀ v ∈ H.join, rename u' v = rename u v

lemma card_le_join {α : Type} {H : Multiset (Multiset α)} (h : ∀ p ∈ H, p ≠ 0) : H.card ≤ H.join.card := by
  simpa using Multiset.card_nsmul_le_sum (s := H.map Multiset.card) (a := 1)
    (Multiset.forall_mem_map_iff.2 fun p hp => Multiset.card_pos.2 (h p hp))

theorem exists_planeGluingFamily (names : LabelledPlaneGraphStatement) (division : DivisionClaim) (contract : ContractClaim) (g : ℕ) :
    ∃ Q, ∀ b M, 1 ≤ b → Nonempty (PlaneGluingFamily b M g Q) := by
  obtain ⟨C, names⟩ := names
  obtain ⟨Q, division⟩ := division g
  refine ⟨(C + 2) * Q + C + Q, fun b M hb => ?_⟩
  obtain ⟨Λ₁, N, cardN, degN, soundN, tightN, existN⟩ := names b M hb
  obtain ⟨Λ₂, Ps, cardP, pieceP, existP⟩ := division Λ₁ N fun v hv => (degN v hv).1
  choose bd hbd hcon using contract (Λ₁ × Λ₂)
  have inN {H : Multiset _} (hH : ∀ p ∈ H, p ∈ Ps) : ∀ v ∈ H.join.map (rename Prod.fst), v ∈ N :=
    Multiset.forall_mem_map_iff.2 fun v hv => by
      obtain ⟨p, hp, hv⟩ := Multiset.mem_join.1 hv
      exact (pieceP p (hH p hp)).2.2.2 v hv
  have snd {H : Multiset _} (hH : ∀ p ∈ H, p ∈ Ps) (hp : Paired (outerVertex (List.range b) ::ₘ H.join)) :=
    soundN _ (inN hH) (paired_rename _ hp)
  have disc {H : Multiset _} (hH : ∀ p ∈ H, p ∈ Ps) (hp : Paired (outerVertex (List.range b) ::ₘ H.join)) :=
    disc_of_rename hp (snd hH hp).2
  have disc' {H : Multiset _} (hH : ∀ p ∈ H, p ∈ Ps) (hp : Paired (outerVertex (List.range b) ::ₘ H.join)) :
      IsDisc (List.range b) (H.map bd) := by
    have := replace_all (Pr := IsDisc (List.range b)) (bd := bd) (H := H) (r := fun a b => a → b) (fun _ => id)
      (fun _ _ _ f g => g ∘ f) (fun p hp G => hcon p _ G (by simp; omega) (pieceP p (hH p hp)).1
        (pieceP p (hH p hp)).2.2.1) 0
    simp only [zero_add] at this
    exact this (disc hH hp)
  obtain ⟨Us, hU⟩ : ∃ Us : Finset _, ∀ p, p ∈ Us ↔
      ∃ H : Multiset _, (∀ p ∈ H, p ∈ Ps) ∧ Paired (outerVertex (List.range b) ::ₘ H.join) ∧ p ∈ H :=
    ⟨Ps.filter fun p => ∃ H : Multiset _, (∀ p ∈ H, p ∈ Ps) ∧ Paired (outerVertex (List.range b) ::ₘ H.join) ∧ p ∈ H,
      fun p => Finset.mem_filter.trans (and_iff_right_of_imp fun ⟨_, h, _, hp⟩ => h p hp)⟩
  have sub : Us ⊆ Ps := fun p h => by obtain ⟨_, h, _, hp⟩ := (hU p).1 h; exact h p hp
  have nodup : ∀ p ∈ Us, (allPorts p).Nodup := fun p h => by
    obtain ⟨H, hH, hp, h⟩ := (hU p).1 h
    obtain ⟨H, rfl⟩ := Multiset.exists_cons_of_mem h
    have := (disc hH hp).nodup
    rw [Multiset.join_cons, allPorts_add, Multiset.nodup_add] at this
    exact this.1
  have back {H : Multiset _} (hH : ∀ p ∈ H, p ∈ Us) {v} (hp : Paired (v ::ₘ H.map bd)) :
      (∀ p ∈ H, p ∈ Ps) ∧ Paired (v ::ₘ H.join) :=
    ⟨fun p h => sub (hH p h), (paired_join hbd (fun p h => nodup p (hH p h)) v).2 hp⟩
  refine ⟨⟨Λ₁ × Λ₂, Us, bd, hbd, ?_, fun p h => ?_, nodup, fun p h v hv => ?_, fun H hH hp => ?_,
    fun ls H hH hp => tightN ls _ (inN (back hH hp).1) (paired_rename _ (back hH hp).2), fun G hG hM h3 => ?_⟩⟩
  · have h1 : 1 ≤ (M + b + 1) ^ C := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ 2 ≤ (M + b + 1) ^ 2 := by gcongr; omega
    calc _ ≤ (N.card + 2) ^ Q := (Finset.card_le_card sub).trans cardP
      _ ≤ ((M + b + 1) ^ (C + 2)) ^ Q := by gcongr; rw [pow_add]; nlinarith
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · obtain ⟨h1, h2, -⟩ := pieceP p (sub h)
    obtain ⟨H, hH, hp, h⟩ := (hU p).1 h
    exact ⟨h1, by omega, (disc' hH hp).linked.ne _ (Multiset.mem_map_of_mem _ h)⟩
  · obtain ⟨-, -, h1, h2⟩ := pieceP p (sub h)
    obtain ⟨h2, h3⟩ := degN _ (h2 v hv)
    exact ⟨h1.ne v hv, by simpa [rename] using h2, fun l hl => h3 l (List.mem_map.2 ⟨_, hl, rfl⟩)⟩
  · obtain ⟨hH, hp⟩ := back hH hp
    obtain ⟨h1, h2⟩ := snd hH hp
    obtain ⟨H₀, h3, h4⟩ := existP _ _ h2 (inN hH)
    obtain rfl := (h4 H).1 ⟨hH, rfl, hp⟩
    simp only [Multiset.card_map, ← hbd, Multiset.coe_card, List.length_range] at h1 h3
    exact ⟨(card_le_join fun p h => (pieceP p (hH p h)).1).trans (h1.trans (Nat.mul_le_mul_right _ (by omega))),
      disc' hH hp, disc hH hp, h3⟩
  obtain ⟨f, hf, uniq⟩ := existN ℕ G hG hM h3
  have : Nonempty Λ₁ := ⟨f 0⟩
  have hf := (Multiset.forall_mem_map_iff (p := (· ∈ N))).2 hf
  have hG₁ := (soundN _ hf (paired_rename f hG.paired)).2
  obtain ⟨σ, hσ⟩ := exists_factor hG.paired hG₁.nodup id
  simp only [rename_id] at hσ
  obtain ⟨H, -, h4⟩ := existP _ _ hG₁ hf
  obtain ⟨hH, e, hp⟩ := (h4 H).2 rfl
  have hH' : ∀ p ∈ H, p ∈ Us := fun p h => (hU p).2 ⟨H, hH, hp, h⟩
  have comp : rename (L := ℕ) (σ ∘ Prod.fst (β := Λ₂)) = rename σ ∘ rename Prod.fst := by ext1 v; simp [rename]
  refine ⟨H, σ ∘ Prod.fst, hH', (paired_join hbd (fun p h => nodup p (hH' p h)) _).1 hp, ?_, fun K u hK hq eK => ?_⟩
  · rw [comp, ← Multiset.map_map, e, Multiset.map_map]
    exact (Multiset.map_congr rfl hσ).trans G.map_id
  obtain ⟨hK, hq⟩ := back hK hq
  subst eK
  obtain ⟨f', hf'⟩ := exists_factor hq hG.nodup Prod.fst
  have key : ∀ v ∈ K.join, rename Prod.fst v = rename f (rename u v) := fun v hv => by
    rw [← hf' v hv]
    refine uniq f' (Multiset.forall_mem_map_iff.2 fun v hv => ?_) _ (Multiset.mem_map_of_mem _ hv)
    rw [hf' v hv]
    exact inN hK _ (Multiset.mem_map_of_mem _ hv)
  obtain rfl := (h4 K).1 ⟨hK, by rw [Multiset.map_map]; exact Multiset.map_congr rfl key, hq⟩
  exact ⟨rfl, fun v hv => by rw [comp, Function.comp_apply, key v hv, hσ _ (Multiset.mem_map_of_mem _ hv)]⟩

end GaussianFoundations.Seed.Cut
end

-- PlanarCrossing/Cut/Tilings.lean
section
open Classical Finset

namespace GaussianFoundations.Seed.Cut

variable {α β ι W T : Type}

lemma exists_enum {D : Multiset α} (h : D.Nodup) :
    ∃ (n : ℕ) (e : Fin n → α), Function.Injective e ∧ D = univ.val.map e := by
  induction D using Quotient.inductionOn with | _ l =>
  exact ⟨l.length, l.get, List.nodup_iff_injective_get.1 h, by simp⟩

lemma graph_equiv [Fintype ι] {e : ι → α} (he : Function.Injective e) (Pr : Multiset (α × β) → Prop) :
    Nonempty ({z : ι → β // Pr (univ.val.map fun i => (e i, z i))} ≃
      {K : Multiset (α × β) // K.map Prod.fst = univ.val.map e ∧ Pr K}) := by
  refine ⟨.ofBijective (fun z => ⟨_, by simp, z.2⟩) ⟨fun z z' h => Subtype.ext (funext fun i => ?_), ?_⟩⟩
  · have := congrArg (fun K => (e i, z'.1 i) ∈ K.1) h
    simpa [he.eq_iff] using this
  rintro ⟨K, hK, hP⟩
  have : ∀ i, ∃ b, (e i, b) ∈ K := fun i => by simpa using congrArg (e i ∈ ·) hK
  choose z hz using this
  have : univ.val.map (fun i => (e i, z i)) = K := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (univ.nodup.map (f := fun i => (e i, z i))
      fun i j h => he (Prod.mk.inj h).1)).2
      (Multiset.forall_mem_map_iff.2 fun i _ => hz i)) ?_
    simpa using (congrArg Multiset.card hK).le
  exact ⟨⟨z, this ▸ hP⟩, Subtype.ext this⟩

def lifts (D : Multiset α) (F : α → Set β) : Set (Multiset (α × β)) := {K | K.map Prod.fst = D ∧ ∀ a ∈ K, a.2 ∈ F a.1}

lemma card_lifts {D : Multiset α} (h : D.Nodup) {F : α → Set β} (hF : ∀ a, (F a).Finite) :
    (lifts D F).Finite ∧ (lifts D F).ncard = (D.map fun a => (F a).ncard).prod := by
  obtain ⟨n, e, he, rfl⟩ := exists_enum h
  obtain ⟨E⟩ := graph_equiv he fun K => ∀ a ∈ K, a.2 ∈ F a.1
  have E : lifts (univ.val.map e) F ≃ ∀ i, F (e i) := E.symm.trans
    ((Equiv.subtypeEquivRight (by simp only [Multiset.forall_mem_map_iff]; simp)).trans
      (Equiv.subtypePiEquivPi (p := fun i b => b ∈ F (e i))))
  have := fun a => (hF a).to_subtype
  refine ⟨Set.finite_coe_iff.1 (.of_equiv _ E.symm), ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr E, Nat.card_pi, Multiset.map_map]
  rfl

lemma isPatch_count [Fintype T] {n m Q : ℕ} (e : Fin n → List (Port W)) {B : List (Port W)}
    (hB : (B : Multiset _) = loose (univ.val.map e)) (hn : (allPorts (univ.val.map e)).Nodup)
    (h3 : ∀ i, (e i).length ≤ 3) (Val : Fin n → T → (W → ℕ) → Prop)
    (hV : ∀ i t y y', Val i t y → (Val i t y' ↔ ∀ d ∈ e i, y' d.1 = y d.1)) (hm : Fintype.card T ≤ m) (hQ : 4 * n ≤ Q) :
    IsPatch m Q B.length fun ys =>
      Nat.card {z : Fin n → T // ∃ y : W → ℕ, ys = B.map (fun d => y d.1) ∧ ∀ i, Val i (z i) y} := by
  obtain ⟨c⟩ : Nonempty (T ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa)
  have le : (B : Multiset _) ≤ allPorts (univ.val.map e) := hB ▸ Multiset.filter_le ..
  have out (j : Fin B.length) (i) : mate (B.get j) ∉ e i := fun h => by
    have : B.get j ∈ loose (univ.val.map e) := hB ▸ B.get_mem j
    exact (Multiset.mem_filter.1 this).2 (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ (mem_univ_val i), h⟩)
  let pts : Fin B.length ⊕ Fin n → List (Port W) := Sum.elim (fun j => [mate (B.get j)]) e
  have own {d p p'} : d ∈ pts p → d ∈ pts p' → p = p' := by
    obtain j | i := p <;> obtain j' | i' := p' <;> simp only [pts, Sum.elim_inl, Sum.elim_inr, List.mem_singleton]
    · rintro rfl h
      rw [List.nodup_iff_injective_get.1 (Multiset.nodup_of_le le hn) (mate_injective h)]
    · rintro rfl h; exact (out _ _ h).elim
    · rintro h rfl; exact (out _ _ h).elim
    · intro h h'; rw [eq_of_mem_of_nodup_allPorts hn (mem_univ_val i) (mem_univ_val i') h h']
  let V : Fin B.length ⊕ Fin n → ℕ → (W → ℕ) → Prop :=
    Sum.elim (fun j a y => y (B.get j).1 = a) fun i a y => ∃ t, (c t : ℕ) = a ∧ Val i t y
  have det {p a y} (h : V p a y) (y') : V p a y' ↔ ∀ d ∈ pts p, y' d.1 = y d.1 := by
    obtain j | i := p
    · obtain rfl : _ = a := h
      simp [V, pts]
    · obtain ⟨t, rfl, h⟩ := h
      exact Iff.trans (by simp [V, Fin.val_inj]) (hV i t y y' h)
  refine ⟨n, fun p => insert p ((pts p).toFinset.biUnion fun d => univ.filter fun p' => mate d ∈ pts p'),
    fun p p' a a' => ∃ y, V p a y ∧ V p' a' y, ?_, fun p => ?_, fun p p' => ?_, fun ys hys => ?_⟩
  · have h1 := Multiset.card_le_card le
    have h2 := sum_le_sum (s := univ) fun i _ => h3 i
    simp only [allPorts, Multiset.card_bind, Multiset.map_map, Function.comp_apply, Multiset.coe_card,
      sum_map_val] at h1
    simp at h2; omega
  · have h1 := card_biUnion_le_card_mul (pts p).toFinset (fun d => univ.filter fun p' => mate d ∈ pts p') 1 fun d _ => by
      simp only [card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => own ha hb
    have h2 := List.toFinset_card_le (pts p)
    have h4 : (pts p).length ≤ 3 := by obtain j | i := p <;> simp [pts, h3]
    exact (card_insert_le _ _).trans (by omega)
  · simp only [mem_insert, mem_biUnion, List.mem_toFinset, mem_filter, mem_univ, true_and]
    exact Or.imp Eq.symm fun ⟨d, h, h'⟩ => ⟨_, h', by rwa [mate_mate]⟩
  simp only [mem_insert, mem_biUnion, List.mem_toFinset, mem_filter, mem_univ, true_and]
  refine Nat.card_eq_of_bijective (fun z => ⟨c ∘ z.1, ?_⟩)
    ⟨fun z z' h => Subtype.ext (c.injective.comp_left (congrArg Subtype.val h)), ?_⟩
  · obtain ⟨z, y, rfl, h⟩ := z
    have this (p) : V p (assign (B.map fun d => y d.1) (c ∘ z) p) y := by
      obtain j | i := p
      · simp [V, assign]
      · exact ⟨_, rfl, h i⟩
    exact fun p p' _ => ⟨y, this p, this p'⟩
  rintro ⟨z, hz⟩
  choose y hy _ using fun p => hz p p (.inl rfl)
  obtain ⟨Y, hY⟩ := glue (fun p w => ∃ s, (w, s) ∈ pts p) y <| by
    rintro p p' w ⟨s, h⟩ ⟨s', h'⟩
    obtain rfl | rfl := Bool.eq_or_eq_not s' s
    · rw [own h h']
    obtain ⟨y', h1, h2⟩ := hz p p' (.inr ⟨_, h, h'⟩)
    exact ((det (hy p) _).1 h1 (w, s) h).symm.trans ((det (hy p') _).1 h2 (w, !s) h')
  have all (p) := (det (hy p) Y).2 fun d hd => hY p _ ⟨_, hd⟩
  have this (i) : ∃ t, (c t : ℕ) = z i ∧ Val i t Y := all (.inr i)
  choose t ht hv using this
  refine ⟨⟨t, Y, List.ext_getElem (by simpa using hys.1) fun j h1 h2 => ?_, hv⟩,
    Subtype.ext (funext fun i => Fin.ext (ht i))⟩
  have : Y _ = ys.getD j 0 := all (.inl ⟨j, hys.1 ▸ h1⟩)
  simpa [h1] using this.symm

end GaussianFoundations.Seed.Cut
end

-- PlanarCrossing/Cut/Shapes.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.Cut

variable {Λ T : Type} {b M g Q m : ℕ}

def word (y : ℕ ⊕ Λ → ℕ) (w : ℕ ⊕ Λ) : (ℕ × ℕ) ⊕ ℕ := w.map (·, y w) fun _ => y w

def tag (y : ℕ ⊕ Λ → ℕ) (w : ℕ ⊕ Λ) : (ℕ × ℕ) ⊕ Λ × ℕ := w.map (·, y w) (·, y w)

lemma word_eq_iff {y y' : ℕ ⊕ Λ → ℕ} {w} : word y w = word y' w ↔ y' w = y w := by
  cases w <;> simp [word, eq_comm]

lemma tag_inj {y y' : ℕ ⊕ Λ → ℕ} {w w'} (h : tag y w = tag y' w') : w = w' ∧ y w = y' w' := by
  cases w <;> cases w' <;> simpa [tag] using h

def idx {S : Box ℕ} (d : (S.expand m).Tile) : List ℕ := d.2.1.map Fin.val

lemma expand_ext {S : Box ℕ} {d d' : (S.expand m).Tile} (h : d.1 = d'.1) (h' : idx d = idx d') : d = d' := by
  obtain ⟨s, v⟩ := d
  obtain ⟨s', v'⟩ := d'
  obtain rfl : s = s' := h
  obtain rfl : v = v' := Subtype.ext (List.map_injective_iff.2 Fin.val_injective h')
  rfl

lemma expand_exists {S : Box ℕ} (s : S.Tile) {ys} (h : Below m (S.ports s).length ys) :
    ∃ d : (S.expand m).Tile, d.1 = s ∧ idx d = ys :=
  ⟨⟨s, ys.pmap Fin.mk h.2, by simpa using h.1⟩, rfl, by simp [idx, List.map_pmap]⟩

lemma expand_ports {S : Box ℕ} {d : (S.expand m).Tile} {y : ℕ ⊕ S.Edge → ℕ}
    (h : idx d = (S.ports d.1).map fun d => y d.1) : (S.expand m).ports d = relabel (tag y) (S.ports d.1) := by
  change List.zipWith addIndex _ (idx d) = _
  rw [h, List.zipWith_map_right, List.zipWith_self]
  rfl

lemma expand_diagram {S : Box ℕ} {x D} (h : D ∈ (S.expand m).diagrams (legWords b x)) :
    Paired (outerVertex (List.range b) ::ₘ D.map fun d => S.ports d.1) := by
  have e (d : (S.expand m).Tile) :
      relabel (Sum.map Prod.fst Prod.fst) (List.zipWith addIndex (S.ports d.1) (idx d)) = S.ports d.1 := by
    refine List.ext_getElem (by simp [relabel, idx]) fun i h1 h2 => ?_
    simp only [relabel, List.getElem_map, List.getElem_zipWith]
    obtain ⟨l | e, s⟩ := (S.ports d.1)[i] <;> rfl
  convert paired_rim_map_relabel (E := S.Edge × ℕ) Prod.fst Prod.fst h using 2
  · simp [legWords, Function.comp_def]
  · exact (Multiset.map_congr rfl fun d _ => (e d).symm).trans (Multiset.map_map ..).symm

namespace PlaneGluingFamily

variable (A : PlaneGluingFamily b M g Q) (Z : Finset Counter)

lemma mem_bd {p d} : d ∈ A.bd p ↔ d ∈ allPorts p ∧ mate d ∉ allPorts p := by
  rw [← Multiset.mem_coe, A.bd_eq, loose]; simp only [Multiset.mem_filter]

lemma no_leg {p} (h : p ∈ A.Ps) (l) : (.inl l, false) ∉ allPorts p := fun hl => by
  obtain ⟨v, hv, hl⟩ := mem_allPorts.1 hl
  exact (A.vertex p h v hv).2.2 l hl

lemma piece_nodup {p} (h : p ∈ A.Ps) : p.Nodup := nodup_of_ports (A.nodup p h) fun v hv => (A.vertex p h v hv).1

def shapes : Finset (Multiset (List (Port (ℕ ⊕ A.Λ)) × Counter)) :=
  A.Ps.attach.biUnion fun p => (card_lifts (A.piece_nodup p.2) fun _ => Z.finite_toSet).1.toFinset

variable {A Z} in
lemma mem_shapes {s} : s ∈ A.shapes Z ↔ s.map Prod.fst ∈ A.Ps ∧ ∀ a ∈ s, a.2 ∈ Z := by
  simp only [shapes, Finset.mem_biUnion, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨p, _, h, h'⟩ => ⟨h ▸ p.2, h'⟩, fun h => ⟨⟨_, h.1⟩, Finset.mem_attach .., rfl, h.2⟩⟩

lemma card_shapes : (A.shapes Z).card ≤ (M + b + 1) ^ Q * (Z.card + 1) ^ Q := by
  refine (Finset.card_biUnion_le_card_mul _ _ _ fun p _ => ?_).trans (Nat.mul_le_mul_right _ (by simpa using A.card))
  rw [← Set.ncard_eq_toFinset_card _ _, (card_lifts (A.piece_nodup p.2) fun _ => Z.finite_toSet).2]
  simp only [Set.ncard_coe_finset, Multiset.map_const', Multiset.prod_replicate]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (A.size _ p.2).2.1)

abbrev box : Box ℕ where
  Edge := A.Λ
  Tile := A.shapes Z
  ports s := A.bd (s.1.map Prod.fst)
  legs s l h := A.no_leg (mem_shapes.1 s.2).1 l (A.mem_bd.1 h).1

variable (ports : T → List (Port ((ℕ × ℕ) ⊕ ℕ))) (count : T → Counter)

def fills (s : Multiset (List (Port (ℕ ⊕ A.Λ)) × Counter)) (ys : List ℕ) :
    Set (Multiset ((List (Port (ℕ ⊕ A.Λ)) × Counter) × T)) :=
  {q | q.map Prod.fst = s ∧ ∃ y : ℕ ⊕ A.Λ → ℕ, ys = (A.bd (s.map Prod.fst)).map (fun d => y d.1) ∧
    ∀ c ∈ q, count c.2 = c.1.2 ∧ ports c.2 = relabel (word y) c.1.1}

variable {Z} [Fintype T]

lemma fills_finite (s : A.shapes Z) (ys) : (A.fills ports count s ys).Finite :=
  (card_lifts (A.piece_nodup (mem_shapes.1 s.2).1).of_map fun _ => Set.finite_univ).1.subset
    fun _ h => ⟨h.1, fun _ _ => trivial⟩

lemma isPatch_fills (hm : Fintype.card T ≤ m) (s : A.shapes Z) :
    IsPatch m (4 * Q) (A.bd (s.1.map Prod.fst)).length fun ys => (A.fills ports count s ys).ncard := by
  obtain ⟨s, hs⟩ := s
  have hp := (mem_shapes.1 hs).1
  obtain ⟨n, e, he, es⟩ := exists_enum (A.piece_nodup hp).of_map
  have ep : s.map Prod.fst = Finset.univ.val.map fun i => (e i).1 := by rw [es, Multiset.map_map]; rfl
  have := isPatch_count (Q := 4 * Q) (fun i => (e i).1) (B := A.bd (s.map Prod.fst)) (by rw [A.bd_eq, ep])
    (ep ▸ A.nodup _ hp) (fun i => (A.vertex _ hp _ (by simp [ep])).2.1)
    (fun i t y => count t = (e i).2 ∧ ports t = relabel (word y) (e i).1)
    (fun i t y y' h => by simp only [h.1, h.2, true_and, relabel_eq_iff, word_eq_iff]) hm
    (by simpa [ep] using (A.size _ hp).2.1)
  convert this using 2 with ys
  obtain ⟨E⟩ := graph_equiv he fun q => ∃ y : ℕ ⊕ A.Λ → ℕ, ys = (A.bd (s.map Prod.fst)).map (fun d => y d.1) ∧
    ∀ c ∈ q, count c.2 = c.1.2 ∧ ports c.2 = relabel (word y) c.1.1
  have := Nat.card_congr E.symm
  simp only [Multiset.forall_mem_map_iff, Finset.mem_univ_val, forall_const, ← es] at this
  exact this

end PlaneGluingFamily

end GaussianFoundations.Seed.Cut
end
end

-- PlanarCrossing/Cut/Count.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.Cut

variable {α β W Λ T : Type} {b M g Q m : ℕ}

lemma eq_of_piece {K : Multiset α} {f : α → Net W} (h : (allPorts (K.map f).join).Nodup) {s t d} (hs : s ∈ K)
    (ht : t ∈ K) (h1 : d ∈ allPorts (f s)) (h2 : d ∈ allPorts (f t)) : s = t := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hs
  obtain rfl | ht := Multiset.mem_cons.1 ht
  · rfl
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ht
  rw [Multiset.map_cons, Multiset.join_cons, allPorts_add, Multiset.nodup_add] at h
  exact (Multiset.disjoint_left.1 h.2.2 h1 (by simp [h2])).elim

def both (x : ℕ → Bool) (u : Λ → ℕ) : ℕ ⊕ Λ → ℕ := Sum.elim (fun k => (x k).toNat) u

lemma word_both (x) (u : Λ → ℕ) : word (both x u) = Sum.map (fun k => (k, (x k).toNat)) u := by
  ext1 (l | e) <;> rfl

lemma tag_both (x) (u : Λ → ℕ) : tag (both x u) = Sum.map (fun k => (k, (x k).toNat)) fun e => (e, u e) := by
  ext1 (l | e) <;> rfl

def strip : List (Port ((ℕ × ℕ) ⊕ ℕ)) → List (Port (ℕ ⊕ ℕ)) := relabel (Sum.map Prod.fst id)

lemma strip_word (x) (u : Λ → ℕ) (v) : strip (relabel (word (both x u)) v) = rename u v := by
  rw [strip, relabel_relabel, rename_eq, relabel_eq_iff]
  rintro ⟨l | e, s⟩ - <;> rfl

lemma word_rename (x) (u : Λ → ℕ) (v) : relabel (word (both x id)) (rename u v) = relabel (word (both x u)) v := by
  rw [rename_eq, relabel_relabel, relabel_eq_iff]
  rintro ⟨l | e, s⟩ - <;> rfl

lemma disc_strip {x} {G : Net ((ℕ × ℕ) ⊕ ℕ)} (h : IsDisc (legWords b x) G) :
    IsDisc (List.range b) (G.map strip) ∧ ∀ v ∈ G, relabel (word (both x id)) (strip v) = v := by
  have key : ∀ d ∈ allPorts G, word (both x id) (Sum.map Prod.fst id d.1) = d.1 := by
    rintro ⟨l | e, s⟩ hd
    · have : l ∈ legWords b x := by
        simpa [outerVertex, h.legs l] using mem_any h.paired (w := .inl l) (s := s) (by simp [hd]) false
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 this
      rfl
    · rfl
  refine ⟨disc_relabel h _ _ key (by simp [relabel_rim_eq_rim_map, legWords, Function.comp_def]) fun l hl => ?_, fun v hv =>
    (relabel_relabel ..).trans (relabel_eq_self fun d hd => key d (mem_allPorts.2 ⟨v, hv, hd⟩))⟩
  rw [allPorts_relabel] at hl
  obtain ⟨⟨k | e, s⟩, hd, ⟨⟩⟩ := Multiset.mem_map.1 hl
  exact h.legs _ hd

namespace PlaneGluingFamily

abbrev Filled (A : PlaneGluingFamily b M g Q) (Z : Finset Counter) (m : ℕ) (T : Type) :=
  ((A.box Z).expand m).Tile × Multiset ((List (Port (ℕ ⊕ A.Λ)) × Counter) × T)

variable {A : PlaneGluingFamily b M g Q} {Z : Finset Counter}

def piece (a : A.Filled Z m T) : Net (ℕ ⊕ A.Λ) := a.1.1.1.map Prod.fst

lemma piece_mem (a : A.Filled Z m T) : piece a ∈ A.Ps := (mem_shapes.1 a.1.1.2).1

lemma pieces_mem (K : Multiset (A.Filled Z m T)) : ∀ p ∈ K.map piece, p ∈ A.Ps :=
  Multiset.forall_mem_map_iff.2 fun a _ => piece_mem a

def tiles (K : Multiset (A.Filled Z m T)) : Multiset T := (K.bind Prod.snd).map Prod.snd

variable (ports : T → List (Port ((ℕ × ℕ) ⊕ ℕ))) (count : T → Counter)

structure Local (y : ℕ ⊕ A.Λ → ℕ) (a : A.Filled Z m T) : Prop where
  shape : a.2.map Prod.fst = a.1.1.1
  idx : idx a.1 = (A.bd (piece a)).map fun d => y d.1
  tile : ∀ c ∈ a.2, count c.2 = c.1.2 ∧ ports c.2 = relabel (word y) c.1.1

structure Over (y : ℕ ⊕ A.Λ → ℕ) (K : Multiset (A.Filled Z m T)) : Prop where
  paired : Paired (outerVertex (List.range b) ::ₘ (K.map piece).map A.bd)
  loc : ∀ a ∈ K, Local ports count y a

variable {ports count} {K K' : Multiset (A.Filled Z m T)} {x : ℕ → Bool} {y : ℕ ⊕ A.Λ → ℕ} {u u' : A.Λ → ℕ}

lemma Local.piece_eq {a : A.Filled Z m T} (h : Local ports count y a) : piece a = a.2.map fun c => c.1.1 := by
  rw [piece, ← h.shape, Multiset.map_map]; rfl

lemma Over.join_eq (h : Over ports count y K) : (K.map piece).join = (K.bind Prod.snd).map fun c => c.1.1 := by
  rw [Multiset.map_bind]
  exact Multiset.bind_congr fun a ha => (h.loc a ha).piece_eq

lemma Over.tile (h : Over ports count y K) {c} (hc : c ∈ K.bind Prod.snd) :
    count c.2 = c.1.2 ∧ ports c.2 = relabel (word y) c.1.1 := by
  obtain ⟨a, ha, hc⟩ := Multiset.mem_bind.1 hc
  exact (h.loc a ha).tile c hc

lemma Over.tiles_eq (h : Over ports count y K) : (tiles K).map ports = (K.map piece).join.map (relabel (word y)) := by
  rw [h.join_eq, tiles, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun c hc => (h.tile hc).2

lemma Over.tiles_paired (h : Over ports count (both x u) K) : Paired (outerVertex (legWords b x) ::ₘ (tiles K).map ports) := by
  rw [h.tiles_eq, word_both]
  exact paired_rim_map_relabel _ _ ((paired_join A.bd_eq (fun p hp => A.nodup p (pieces_mem K p hp)) _).2 h.paired)

lemma Over.diagram (h : Over ports count (both x u) K) :
    K.map Prod.fst ∈ ((A.box Z).expand m).diagrams (legWords b x) := by
  have := paired_rim_map_relabel (fun k => (k, (x k).toNat)) (fun e => (e, u e)) h.paired
  have e : (K.map Prod.fst).map ((A.box Z).expand m).ports =
      ((K.map piece).map A.bd).map (relabel (tag (both x u))) := by
    simp only [Multiset.map_map]
    exact Multiset.map_congr rfl fun a ha => expand_ports (h.loc a ha).idx
  rw [← tag_both, ← e] at this
  exact this

lemma exists_over (hD : K.map Prod.fst ∈ ((A.box Z).expand m).diagrams (legWords b x))
    (hK : ∀ a ∈ K, a.2 ∈ A.fills ports count a.1.1.1 (idx a.1)) : ∃ u, Over ports count (both x u) K := by
  have hp : Paired (outerVertex (List.range b) ::ₘ (K.map piece).map A.bd) := by
    have := expand_diagram hD
    rw [Multiset.map_map] at this ⊢
    exact this
  have nd := (A.sound _ (pieces_mem K) hp).2.2.1.nodup
  choose y hy ht using fun a : {a // a ∈ K} => (hK a.1 a.2).2
  have mem (d : Port ((ℕ × ℕ) ⊕ A.Λ × ℕ)) :
      d ∈ allPorts (W := (ℕ × ℕ) ⊕ A.Λ × ℕ) ((K.map Prod.fst).map ((A.box Z).expand m).ports) ↔
      ∃ a : {a // a ∈ K}, d ∈ relabel (tag (y a)) (A.bd (piece a.1)) := by
    refine mem_allPorts.trans ⟨?_, fun ⟨a, h⟩ =>
      ⟨_, Multiset.mem_map.2 ⟨_, Multiset.mem_map_of_mem Prod.fst a.2, expand_ports (hy a)⟩, h⟩⟩
    rintro ⟨v, hv, hd⟩
    obtain ⟨s, hs, e⟩ := Multiset.mem_map.1 hv
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hs
    obtain rfl : relabel (tag (y ⟨a, ha⟩)) (A.bd (piece a)) = v := (expand_ports (hy ⟨a, ha⟩)).symm.trans e
    exact ⟨⟨a, ha⟩, hd⟩
  obtain ⟨G, hG, mem⟩ : ∃ G : Net ((ℕ × ℕ) ⊕ A.Λ × ℕ), Paired (outerVertex (legWords b x) ::ₘ G) ∧
    ∀ d, d ∈ allPorts G ↔ ∃ a : {a // a ∈ K}, d ∈ relabel (tag (y a)) (A.bd (piece a.1)) := ⟨_, hD, mem⟩
  have leg (a : {a // a ∈ K}) {k s} (h : (.inl k, s) ∈ allPorts (piece a.1)) : y a (.inl k) = (x k).toNat := by
    obtain rfl : s = true := by cases s; exacts [(A.no_leg (piece_mem _) _ h).elim, rfl]
    have := (mem _).2 ⟨a, List.mem_map_of_mem (A.mem_bd.2 ⟨h, A.no_leg (piece_mem _) _⟩)⟩
    have := mem_any hG (by rw [allPorts_cons]; exact Multiset.mem_add.2 (.inr this)) false
    rw [allPorts_cons, Multiset.mem_add, mem] at this
    obtain h | ⟨a', h⟩ := this
    · simp [outerVertex, legWords, tag] at h
      exact h.2.symm
    · obtain ⟨⟨w, s⟩, h, e⟩ := List.mem_map.1 h
      obtain ⟨e, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, -⟩ := tag_inj e
      exact (A.no_leg (piece_mem _) _ (A.mem_bd.1 h).1).elim
  obtain ⟨u, hu⟩ := glue (fun (a : {a // a ∈ K}) e => ∃ s, (.inr e, s) ∈ allPorts (piece a.1))
    (fun a e => y a (.inr e)) <| by
    rintro a a' e ⟨s, h⟩ ⟨s', h'⟩
    by_cases ne : (.inr e, s') ∈ allPorts (piece a.1)
    · rw [Subtype.ext (eq_of_piece nd a.2 a'.2 ne h')]
    obtain rfl | rfl := Bool.eq_or_eq_not s' s
    · exact (ne h).elim
    have : (.inr (e, y a (.inr e)), s) ∈ allPorts G := (mem _).2 ⟨a, List.mem_map.2 ⟨_, A.mem_bd.2 ⟨h, ne⟩, rfl⟩⟩
    obtain ⟨a'', h⟩ := (mem _).1 (inner_any hG this !s)
    obtain ⟨⟨w, s''⟩, h, eq⟩ := List.mem_map.1 h
    obtain ⟨eq, rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl, eq'⟩ := tag_inj (y' := y a) (w' := .inr e) eq
    rw [← eq', Subtype.ext (eq_of_piece nd a''.2 a'.2 (A.mem_bd.1 h).1 h')]
  refine ⟨u, hp, fun a ha => ?_⟩
  have eq : ∀ d ∈ allPorts (piece a), both x u d.1 = y ⟨a, ha⟩ d.1 := by
    rintro ⟨k | e, s⟩ hd
    exacts [(leg ⟨a, ha⟩ hd).symm, hu ⟨a, ha⟩ e ⟨s, hd⟩]
  refine ⟨(hK a ha).1, (hy ⟨a, ha⟩).trans (List.map_congr_left fun d hd => (eq d (A.mem_bd.1 hd).1).symm),
    fun c hc => (ht ⟨a, ha⟩ c hc).imp_right fun h => h.trans (relabel_eq_iff.2 fun d hd => word_eq_iff.2 (eq d ?_))⟩
  exact mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ ((hK a ha).1 ▸ Multiset.mem_map_of_mem _ hc), hd⟩

lemma exists_local (h2 : 2 ≤ m) (hm : ∀ t e s, (.inr e, s) ∈ ports t → e < m) {p} (hp : p ∈ A.Ps) {R : Multiset T}
    (h : p.Rel (fun v t => relabel (word (both x u)) v = ports t) R) (hZ : ∀ t, count t ∈ Z) :
    ∃ a : A.Filled Z m T, Local ports count (both x u) a ∧ piece a = p ∧ a.2.map Prod.snd = R := by
  obtain ⟨q, rfl, rfl, hq⟩ : ∃ q : Multiset ((List (Port (ℕ ⊕ A.Λ)) × Counter) × T), (q.map Prod.fst).map Prod.fst = p ∧
      q.map Prod.snd = R ∧ ∀ c ∈ q, count c.2 = c.1.2 ∧ ports c.2 = relabel (word (both x u)) c.1.1 := by
    clear hp
    induction h with
    | zero => exact ⟨0, by simp⟩
    | @cons v t _ _ h _ ih =>
      obtain ⟨q, rfl, rfl, hq⟩ := ih
      exact ⟨((v, count t), t) ::ₘ q, by simp, by simp, Multiset.forall_mem_cons.2 ⟨⟨rfl, h.symm⟩, hq⟩⟩
  have hs : q.map Prod.fst ∈ A.shapes Z :=
    mem_shapes.2 ⟨hp, Multiset.forall_mem_map_iff.2 fun c hc => (hq c hc).1 ▸ hZ _⟩
  obtain ⟨d, h1, h2⟩ := expand_exists (S := A.box Z) (m := m) ⟨_, hs⟩
    (ys := (A.bd ((q.map Prod.fst).map Prod.fst)).map fun d => both x u d.1) ⟨List.length_map _, by
    rw [List.forall_mem_map]
    rintro ⟨k | e, s⟩ hd
    · exact (Bool.toNat_lt _).trans_le h2
    obtain ⟨v, hv, hd⟩ := mem_allPorts.1 (A.mem_bd.1 hd).1
    rw [Multiset.map_map] at hv
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hv
    exact hm c.2 _ s ((hq c hc).2 ▸ List.mem_map.2 ⟨_, hd, rfl⟩)⟩
  have e : piece (A := A) (d, q) = (q.map Prod.fst).map Prod.fst := congrArg (fun s => s.1.map Prod.fst) h1
  exact ⟨(d, q), ⟨(congrArg Subtype.val h1).symm, e ▸ h2, hq⟩, e, rfl⟩

lemma exists_locals (h2 : 2 ≤ m) (hm : ∀ t e s, (.inr e, s) ∈ ports t → e < m) (hZ : ∀ t, count t ∈ Z)
    {H : Multiset _} (hH : ∀ p ∈ H, p ∈ A.Ps) {R : Multiset T}
    (h : H.join.map (relabel (word (both x u))) = R.map ports) :
    ∃ K : Multiset (A.Filled Z m T), (∀ a ∈ K, Local ports count (both x u) a) ∧ K.map piece = H ∧ tiles K = R := by
  rw [← Multiset.rel_eq, Multiset.rel_map] at h
  induction H using Multiset.induction generalizing R with
  | empty => exact ⟨0, by simp, rfl, (Multiset.rel_zero_left.1 h).symm⟩
  | cons p H ih =>
    rw [Multiset.forall_mem_cons] at hH
    rw [Multiset.join_cons, Multiset.rel_add_left] at h
    obtain ⟨R, R', h, h', rfl⟩ := h
    obtain ⟨a, ha, rfl, rfl⟩ := exists_local h2 hm hH.1 h hZ
    obtain ⟨K, hK, rfl, rfl⟩ := ih hH.2 h'
    exact ⟨a ::ₘ K, Multiset.forall_mem_cons.2 ⟨ha, hK⟩, by simp, by simp [tiles]⟩

lemma Over.unique (h : Over ports count (both x u) K) (h' : Over ports count (both x u') K') (eR : tiles K = tiles K')
    (nd : (allPorts ((tiles K).map ports)).Nodup) (eH : K.map piece = K'.map piece)
    (eu : ∀ v ∈ (K.map piece).join, rename u v = rename u' v) : K = K' := by
  have disc := (A.sound _ (pieces_mem K) h.paired).2.1
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
    (nodup_of_ports disc.nodup disc.linked.ne).of_map.of_map).2 fun a ha => ?_)
    (by simpa using (congrArg Multiset.card eH).ge)
  obtain ⟨a', ha', e⟩ := Multiset.mem_map.1 (eH ▸ Multiset.mem_map_of_mem piece ha)
  have l := h.loc a ha
  have l' := h'.loc a' ha'
  have ew : ∀ v ∈ piece a, relabel (word (both x u)) v = relabel (word (both x u')) v := fun v hv => by
    rw [← word_rename, eu v (Multiset.mem_bind.2 ⟨a, ha, hv⟩), word_rename]
  have e' := e
  rw [l.piece_eq, l'.piece_eq] at e'
  have e2 : a.2 = a'.2 := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
      (l.piece_eq ▸ A.piece_nodup (piece_mem a)).of_map).2 fun c hc => ?_)
      (by simpa using (congrArg Multiset.card e').le)
    have hv := Multiset.mem_map_of_mem (fun c => c.1.1) hc
    obtain ⟨c', hc', ev⟩ := Multiset.mem_map.1 (e' ▸ hv)
    rw [← l.piece_eq] at hv
    have ep : ports c.2 = ports c'.2 := by rw [(l.tile c hc).2, (l'.tile c' hc').2, ev, ew _ hv]
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil (ports c.2)
      (by simpa [(l.tile c hc).2, relabel] using (A.vertex _ (piece_mem a) _ hv).1)
    have m' : c'.2 ∈ tiles K' := Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨a', ha', hc'⟩)
    have et : c.2 = c'.2 :=
      eq_of_mem_of_nodup_allPorts nd (Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨a, ha, hc⟩)) (eR ▸ m') hd (ep ▸ hd)
    rwa [show c = c' from Prod.ext (Prod.ext ev.symm (by rw [← (l.tile c hc).1, et, (l'.tile c' hc').1])) et]
  rwa [show a = a' from Prod.ext (expand_ext (Subtype.ext (by rw [← l.shape, e2, l'.shape])) ?_) e2]
  rw [l.idx, l'.idx, e]
  refine List.map_congr_left fun d hd => ?_
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 (A.mem_bd.1 hd).1
  exact (word_eq_iff.1 (relabel_eq_iff.1 (ew v hv) d hd)).symm

theorem bijOn_tiles (h2 : 2 ≤ m) (hm : ∀ t e s, (.inr e, s) ∈ ports t → e < m) (hZ : ∀ t, count t ∈ Z)
    (h3 : ∀ t, (ports t).length ≤ 3) (good : ∀ R : Multiset T, Paired (outerVertex (legWords b x) ::ₘ R.map ports) →
      R.card ≤ M ∧ IsDisc (legWords b x) (R.map ports)) :
    Set.BijOn tiles {K : Multiset (A.Filled Z m T) | ∃ u, Over ports count (both x u) K}
      {R | Paired (outerVertex (legWords b x) ::ₘ R.map ports)} := by
  have ex {R : Multiset T} (hR : Paired (outerVertex (legWords b x) ::ₘ R.map ports)) :=
    A.exist _ (disc_strip (good R hR).2).1 (by simpa using (good R hR).1) (by
      simp only [Multiset.forall_mem_map_iff]; simp [strip, relabel, h3])
  refine ⟨fun K ⟨u, h⟩ => h.tiles_paired, ?_, fun R hR => ?_⟩
  · rintro K ⟨u, h⟩ K' ⟨u', h'⟩ e
    obtain ⟨H, u₀, -, -, -, uniq⟩ := ex h.tiles_paired
    obtain ⟨rfl, e1⟩ := uniq _ u (pieces_mem K) h.paired (by simp only [h.tiles_eq, Multiset.map_map,
      Function.comp_apply, strip_word])
    obtain ⟨e2, e3⟩ := uniq _ u' (pieces_mem K') h'.paired (by simp only [e, h'.tiles_eq, Multiset.map_map,
      Function.comp_apply, strip_word])
    exact h.unique h' e (good _ h.tiles_paired).2.nodup e2.symm fun v hv => (e1 v hv).trans (e3 v hv).symm
  obtain ⟨H, u, hH, hp, e, -⟩ := ex hR
  have e := congrArg (Multiset.map (relabel (word (both x id)))) e
  rw [Multiset.map_map, Multiset.map_map] at e
  simp only [Function.comp_apply, word_rename] at e
  rw [Multiset.map_congr rfl (disc_strip (good R hR).2).2, Multiset.map_id'] at e
  obtain ⟨K, hK, rfl, rfl⟩ := exists_locals h2 hm hZ hH e
  exact ⟨K, ⟨u, hp, hK⟩, rfl⟩

end PlaneGluingFamily

end GaussianFoundations.Seed.Cut
end
end

-- PlanarCrossing/Cut/Main.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.Cut

variable {T : Type} [Fintype T] {b M g Q m : ℕ}

lemma prod_mono {α : Type} (s : Multiset α) (c : α → Counter) : (s.map fun a => mono (c a)).prod = mono (s.map c).sum := by
  induction s using Multiset.induction with
  | empty => rfl
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, ih]; simp [mono]

theorem PlaneGluingFamily.total_eq (A : PlaneGluingFamily b M g Q) {Z : Finset Counter} {ports : T → List (Port ((ℕ × ℕ) ⊕ ℕ))}
    {count : T → Counter} {x} (h2 : 2 ≤ m) (hm : ∀ t e s, (.inr e, s) ∈ ports t → e < m) (hZ : ∀ t, count t ∈ Z)
    (h3 : ∀ t, (ports t).length ≤ 3) (good : ∀ R : Multiset T, Paired (outerVertex (legWords b x) ::ₘ R.map ports) →
      R.card ≤ M ∧ IsDisc (legWords b x) (R.map ports)) :
    ∑ᶠ R ∈ {R : Multiset T | Paired (outerVertex (legWords b x) ::ₘ R.map ports)}, (R.map fun t => mono (count t)).prod =
      (A.box Z).contraction m (fun s ys => (A.fills ports count s.1 ys).ncard • mono (s.1.map Prod.snd).sum) b x := by
  let F (d : ((A.box Z).expand m).Tile) := A.fills ports count d.1.1 (idx d)
  have fin (d) : (F d).Finite := A.fills_finite ports count _ _
  have nd : ∀ D ∈ ((A.box Z).expand m).diagrams (legWords b x), D.Nodup := fun D hD => by
    have disc := (A.sound (D.map fun d => d.1.1.map Prod.fst)
      (Multiset.forall_mem_map_iff.2 fun d _ => (mem_shapes.1 d.1.2).1)
      (by rw [Multiset.map_map]; exact expand_diagram hD)).2.1
    exact (nodup_of_ports disc.nodup disc.linked.ne).of_map.of_map
  have e : {K : Multiset (A.Filled Z m T) | ∃ u, Over ports count (both x u) K} =
      ⋃ D ∈ ((A.box Z).expand m).diagrams (legWords b x), lifts D F := by
    ext K
    rw [Set.mem_iUnion₂]
    refine ⟨fun ⟨u, h⟩ => ⟨_, h.diagram, rfl, fun a ha => ⟨(h.loc a ha).1, _, (h.loc a ha).2, (h.loc a ha).3⟩⟩, ?_⟩
    rintro ⟨D, hD, rfl, hK⟩
    exact exists_over hD hK
  rw [← finsum_mem_eq_of_bijOn _ (bijOn_tiles (A := A) h2 hm hZ h3 good) fun _ _ => rfl, e,
    finsum_mem_biUnion (I := ((A.box Z).expand m).diagrams (legWords b x)) (t := fun D => lifts D F) (fun D _ D' _ ne => Set.disjoint_left.2 fun K h h' => ne (h.1.symm.trans h'.1))
      ((Set.finite_range Finset.val).subset fun D hD => ⟨⟨D, nd D hD⟩, rfl⟩) fun D hD => (card_lifts (nd D hD) fin).1]
  refine finsum_mem_congr rfl fun D hD => ?_
  obtain ⟨f, c⟩ := card_lifts (nd D hD) fin
  have : ∀ K ∈ lifts D F, ((tiles K).map fun t => mono (count t)).prod =
      (D.map fun d => mono (d.1.1.map Prod.snd).sum).prod := by
    rintro K ⟨rfl, hK⟩
    rw [tiles, Multiset.map_map, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    obtain ⟨h1, y, -, h2⟩ := hK a ha
    simp only [Function.comp_apply, prod_mono, ← h1, Multiset.map_map]
    rw [Multiset.map_congr rfl fun c hc => (h2 c hc).1]
  rw [finsum_mem_congr rfl this, finsum_mem_eq_finite_toFinset_sum _ f, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ f, c]
  simp only [nsmul_eq_mul, Multiset.prod_map_mul, Nat.cast_multiset_prod, Multiset.map_map]
  rfl

lemma exists_code (P : Box (ℕ × ℕ)) (h3 : ∀ t, (P.ports t).length ≤ 3) : ∃ code : P.Edge → ℕ,
    (∀ e, code e ≤ 3 * Fintype.card P.Tile) ∧ ∀ ls (R : Multiset P.Tile),
      (Paired (outerVertex ls ::ₘ R.map fun t => rename code (P.ports t)) ↔ R ∈ P.diagrams ls) ∧
      (IsDisc ls (R.map P.ports) → IsDisc ls (R.map fun t => rename code (P.ports t))) := by
  let l := (Finset.univ.biUnion fun t => ((P.ports t).map Prod.fst).toFinset).toList
  have len : l.length ≤ 3 * Fintype.card P.Tile := by
    rw [Finset.length_toList, mul_comm]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun t _ => (List.toFinset_card_le _).trans (by simpa using h3 t)
  have (e : P.Edge) : ∃ i ≤ l.length, .inr e ∈ l → l.getD i (.inl 0) = .inr e := by
    by_cases h : .inr e ∈ l
    · obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 h
      exact ⟨i, hi.le, fun _ => by simp [hi, h]⟩
    · exact ⟨0, Nat.zero_le _, fun h' => (h h').elim⟩
  choose code hc hl using this
  let σ : (ℕ × ℕ) ⊕ ℕ → (ℕ × ℕ) ⊕ P.Edge := Sum.elim .inl fun i => l.getD i (.inl 0)
  have hσ (t) : ∀ d ∈ P.ports t, σ (Sum.map id code d.1) = d.1 := by
    rintro ⟨k | e, s⟩ hd
    · rfl
    exact hl e (Finset.mem_toList.2 (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _,
      List.mem_toFinset.2 (List.mem_map.2 ⟨_, hd, rfl⟩)⟩))
  refine ⟨code, fun e => (hc e).trans len, fun ls R => ?_⟩
  have e : R.map (fun t => rename code (P.ports t)) = (R.map P.ports).map (rename code) := by simp
  refine ⟨⟨fun h => ?_, fun h => e ▸ paired_rename code h⟩, fun h => ?_⟩
  · have := paired_relabel σ h
    simp only [Multiset.map_cons, Multiset.map_map, Function.comp_apply, rename_eq, relabel_relabel,
      fun t => relabel_eq_self (f := fun w => σ (Sum.map id code w)) (hσ t)] at this
    rwa [show relabel σ (outerVertex ls) = outerVertex ls by simp [relabel, outerVertex, σ]] at this
  rw [e]
  refine disc_relabel h _ σ (fun d hd => ?_) (by simp [relabel_rim_eq_rim_map]) fun k hk => ?_
  · obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
    obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hv
    exact hσ t d hd
  rw [allPorts_relabel] at hk
  obtain ⟨⟨k | e, s⟩, hd, ⟨⟩⟩ := Multiset.mem_map.1 hk
  exact h.legs _ hd

theorem cutClaim (names : LabelledPlaneGraphStatement) (division : DivisionClaim) (contract : ContractClaim) : CutClaim := by
  intro g
  obtain ⟨Q, hQ⟩ := exists_planeGluingFamily names division contract g
  refine ⟨4 * Q, fun P b M m Z hb good h3 hZ hm => ?_⟩
  obtain ⟨A⟩ := hQ b M hb
  obtain ⟨code, hc, hR⟩ := exists_code P.toBox h3
  have mem (G : Multiset (A.shapes Z)) : ∀ p ∈ G.map fun s => s.1.map Prod.fst, p ∈ A.Ps :=
    Multiset.forall_mem_map_iff.2 fun s _ => (PlaneGluingFamily.mem_shapes.1 s.2).1
  have sound {G} (hG : G ∈ (A.box Z).diagrams (List.range b)) := A.sound _ (mem G) (by rw [Multiset.map_map]; exact hG)
  simp only [Multiset.map_map, Multiset.card_join, Function.comp_apply, Multiset.card_map] at sound
  refine ⟨A.box Z, fun s => s.1.map Prod.snd,
    fun s ys => (A.fills (fun t => rename code (P.ports t)) P.count s.1 ys).ncard,
    fun G hG => ⟨(sound hG).1.trans (Nat.mul_le_mul_right _ (by omega)), (sound hG).2.1⟩, fun ls G hG => ?_, ?_,
    fun s => ?_, fun G hG => by simpa only [Multiset.card_map] using (sound hG).2.2.2, fun x => ?_⟩
  · rw [List.map_id]
    exact A.tight ls _ (mem G) (by rw [Multiset.map_map]; exact hG)
  · calc _ = (A.shapes Z).card := Fintype.card_coe _
      _ ≤ (M + b + Z.card + 1) ^ Q * (M + b + Z.card + 1) ^ Q := (A.card_shapes Z).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · obtain ⟨hp, hs⟩ := PlaneGluingFamily.mem_shapes.1 s.2
    obtain ⟨h1, h2, h3⟩ := A.size _ hp
    rw [Multiset.card_map] at h2
    exact ⟨by simpa using h1, by rw [Multiset.card_map]; omega, Multiset.forall_mem_map_iff.2 hs,
      List.length_pos_iff.2 h3, A.isPatch_fills _ _ (by omega) s⟩
  refine Eq.trans (finsum_mem_congr (Set.ext fun R => (hR _ R).1.symm) fun _ _ => rfl)
    (A.total_eq (by omega) (fun t e s h => ?_) hZ (by simpa [rename] using h3) fun R h =>
      (good x R ((hR _ R).1.1 h)).imp_right (hR _ R).2)
  obtain ⟨⟨k | e, s⟩, -, ⟨⟩⟩ := List.mem_map.1 h
  have := hc e
  omega

end GaussianFoundations.Seed.Cut
end
end

-- PlanarCrossing/Trees/PlaneTreesDigits.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Trees

variable {β : Type} [Fintype β] {B : ℕ}

inductive Tree (B : ℕ) : ℕ → (List β → ℕ) → Prop
  | cap {F : List β → ℕ} : (∀ a, F [a] ≤ 2 ^ B) → Tree B 1 F
  | merge {i j : ℕ} {F G : List β → ℕ} (t : β → β → β → ℕ) : (∀ a b c, t a b c ≤ 2 ^ B) → Tree B (i + j + 1) G →
      (∀ u v : List β, u.length = i → v.length = j → ∀ a b, F (u ++ a :: b :: v) = ∑ c, t a b c * G (u ++ c :: v)) →
      Tree B (i + j + 2) F

lemma sum_digits {B a : ℕ} (h : a ≤ 2 ^ B) : ∑ i : Fin (B + 1), 2 ^ i.1 * (a.testBit i).toNat = a := by
  have key (n) : ∑ i ∈ range n, 2 ^ i * (a.testBit i).toNat = a % 2 ^ n := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.toNat_testBit]
  rw [← sum_range fun i => 2 ^ i * (a.testBit i).toNat, key,
    Nat.mod_eq_of_lt (h.trans_lt (Nat.pow_lt_pow_succ one_lt_two))]

lemma Tree.digits {ℓ m : ℕ} {F : List β → ℕ} (h : Tree B ℓ F) (dec : ℕ → β)
    (hdec : ∀ g : β → ℕ, ∑ c ∈ range m, g (dec c) = ∑ c, g c) :
    ∃ (ι : Type) (_ : Fintype ι) (ν : ι → ℕ) (N : ι → List ℕ → ℕ), Fintype.card ι = (B + 1) ^ ℓ ∧
      (∀ i, ν i ≤ B * ℓ ∧ Plane m ℓ ℓ (N i)) ∧ ∀ ys : List ℕ, ys.length = ℓ → F (ys.map dec) = ∑ i, 2 ^ ν i * N i ys := by
  induction h with
  | @cap F h =>
    refine ⟨Fin (B + 1), inferInstance, Fin.val, fun i ys => ((F (ys.map dec)).testBit i).toNat, by simp,
      fun i => ⟨by omega, .cap fun _ _ => Bool.toNat_le _⟩, fun ys hy => ?_⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hy
    exact (sum_digits (h _)).symm
  | @merge i j F G t ht _ hF ih =>
    obtain ⟨ι, _, ν, N, hc, hN, hG⟩ := ih
    let N' (r : ι × Fin (B + 1)) (ys : List ℕ) := ∑ c ∈ range m,
      if (t (dec (ys.getD i 0)) (dec (ys.getD (i + 1) 0)) (dec c)).testBit r.2 then N r.1 (ys.take i ++ c :: ys.drop (i + 2))
      else 0
    have hN' (r) (u v : List ℕ) (hu : u.length = i) (a b) : N' r (u ++ a :: b :: v) =
        ∑ c ∈ range m, if (t (dec a) (dec b) (dec c)).testBit r.2 then N r.1 (u ++ c :: v) else 0 := by
      simp [N', ← hu]
    refine ⟨ι × Fin (B + 1), inferInstance, fun r => ν r.1 + r.2, N', by simp [hc]; ring,
      fun r => ⟨by linarith [(hN r.1).1, r.2.2], .merge _ (hN r.1).2 fun u v hu _ a _ b _ => hN' r u v hu.1 a b⟩,
      fun ys hy => ?_⟩
    obtain ⟨u, a, b, v, rfl, hu⟩ : ∃ u a b v, ys = u ++ a :: b :: v ∧ u.length = i :=
      ⟨ys.take i, ys[i], ys[i + 1], ys.drop (i + 1 + 1), by simp, by simp; omega⟩
    have hv : v.length = j := by simp at hy; omega
    simp only [hN' _ u v hu, mul_sum, List.map_append, List.map_cons]
    rw [hF _ _ (by simpa) (by simpa), ← hdec, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    have := hG (u ++ c :: v) (by simp; omega)
    simp only [List.map_append, List.map_cons] at this
    conv_lhs => rw [this, ← sum_digits (ht ..), sum_mul_sum]
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun d _ => sum_congr rfl fun r _ => ?_
    cases (t (dec a) (dec b) (dec c)).testBit d <;> simp; ring

def Branch (B ℓ : ℕ) (G : List β → β → ℕ) : Prop :=
  ∀ i j H, Tree B (i + j + 1) H → ∃ F, Tree B (i + j + ℓ) F ∧ ∀ u w v : List β, u.length = i → w.length = ℓ →
    v.length = j → F (u ++ (w ++ v)) = ∑ c, G w c * H (u ++ c :: v)

lemma Branch.leaf : Branch (β := β) B 1 fun w c => if w = [c] then 1 else 0 := fun i j H hH =>
  ⟨H, hH, fun u w v _ hw _ => by obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hw; simp⟩

lemma Branch.node {ℓ ℓ' : ℕ} {G G' : List β → β → ℕ} (h : Branch B ℓ G) (h' : Branch B ℓ' G') (t : β → β → β → ℕ)
    (ht : ∀ a b c, t a b c ≤ 2 ^ B) :
    Branch B (ℓ + ℓ') fun w c => ∑ b, ∑ a, t a b c * G (w.take ℓ) a * G' (w.drop ℓ) b := by
  intro i j H hH
  let H₁ (ys : List β) := ∑ c, (ys[i]?.elim 0 fun a => ys[i + 1]?.elim 0 fun b => t a b c) *
    H (ys.take i ++ c :: ys.drop (i + 2))
  have e₁ (u v : List β) (hu : u.length = i) (a b) : H₁ (u ++ a :: b :: v) = ∑ c, t a b c * H (u ++ c :: v) := by
    simp [H₁, ← hu]
  obtain ⟨H₂, h₂, e₂⟩ := h i (j + 1) H₁ (.merge t ht hH fun u v hu _ => e₁ u v hu)
  obtain ⟨F, hF, e⟩ := h' (i + ℓ) j H₂ (by convert h₂ using 1; omega)
  refine ⟨F, by convert hF using 1; omega, fun u w v hu hw hv => ?_⟩
  have := e (u ++ w.take ℓ) (w.drop ℓ) v (by simp; omega) (by simp; omega) hv
  rw [List.append_assoc, ← List.append_assoc (w.take ℓ), List.take_append_drop] at this
  simp only [this, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [List.append_assoc, e₂ u _ _ hu (by simp; omega) (by simpa), sum_comm]
  simp only [e₁ u v hu, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring

def Bough (B b : ℕ) (vs : List ℕ) (G : (ℕ → β) → β → ℕ) : Prop :=
  (vs = [] ∧ ∃ g : β → ℕ, (∀ s, g s ≤ 2 ^ b) ∧ ∀ x s, G x s = g s) ∨
    ∃ (M : β → β → ℕ) (G₀ : _), (∀ s c, M s c ≤ 2 ^ b) ∧ Branch B vs.length G₀ ∧ ∀ x s, G x s = ∑ c, M s c * G₀ (vs.map x) c

lemma Bough.node {b b' n : ℕ} {vs vs' : List ℕ} {G G' : (ℕ → β) → β → ℕ} (h : Bough B b vs G) (h' : Bough B b' vs' G')
    (t : β → β → β → ℕ) (ht : ∀ a a' c, t a a' c ≤ 1) (hn : Fintype.card β ^ 2 ≤ 2 ^ n) (hB : n + b + b' ≤ B) :
    Bough B (n + b + b') (vs ++ vs') fun x s => ∑ a : β × β, t a.1 a.2 s * G x a.1 * G' x a.2 := by
  have bound {g g' : β → ℕ} (h : ∀ a, g a ≤ 2 ^ b) (h' : ∀ a, g' a ≤ 2 ^ b') (s) :
      ∑ a : β × β, t a.1 a.2 s * g a.1 * g' a.2 ≤ 2 ^ (n + b + b') := by
    refine (sum_le_card_nsmul _ _ _ fun a _ => Nat.mul_le_mul (Nat.mul_le_mul (ht ..) (h _)) (h' _)).trans ?_
    rw [card_univ, Fintype.card_prod, ← sq]
    simpa [pow_add, mul_assoc]
  rcases h with ⟨rfl, g, hg, e⟩ | ⟨M, G₀, hM, h, e⟩ <;> rcases h' with ⟨rfl, g', hg', e'⟩ | ⟨M', G₀', hM', h', e'⟩ <;>
    simp only [e, e', List.nil_append, List.append_nil]
  · exact .inl ⟨rfl, _, bound hg hg', fun _ _ => rfl⟩
  · refine .inr ⟨_, _, fun s c => bound hg (hM' · c) s, h', fun x s => ?_⟩
    simp only [mul_sum, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  · refine .inr ⟨_, _, fun s c => bound (hM · c) hg' s, h, fun x s => ?_⟩
    simp only [mul_sum, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  · have := h.node h' _ fun c c' s => (bound (hM · c) (hM' · c') s).trans (Nat.pow_le_pow_right two_pos hB)
    rw [← List.length_append] at this
    refine .inr ⟨fun s c => if s = c then 1 else 0, _, fun s c => by dsimp; split <;> simp [Nat.one_le_two_pow], this,
      fun x s => ?_⟩
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, ← List.map_take, ← List.map_drop,
      List.take_left, List.drop_left]
    simp only [mul_sum, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))

end GaussianFoundations.Seed.Trees
end
end

-- PlanarCrossing/Division/Stage.lean
section
open Finset

namespace GaussianFoundations.Seed.Division

structure Cubic where
  G : Finset ℕ
  n : ℕ → ℕ → ℕ
  mem : ∀ v ∈ G, ∀ j < 3, n v j ∈ G
  symm : ∀ F : ℕ → ℕ → ℕ, ∑ v ∈ G, ∑ j ∈ range 3, F v (n v j) = ∑ v ∈ G, ∑ j ∈ range 3, F (n v j) v

lemma sum_min_le (S : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (m : ℕ → ℕ) (γ Q : ℕ) (hm : ∀ A, m A ≤ Q)
    (h : ∀ T : Finset ℕ, ∑ A ∈ T, ∑ B ∈ T, (if R A B then 1 else 0) ≤ 6 * (T.card + γ)) :
    ∑ A ∈ S, ∑ B ∈ S, (if R A B then min (m A) (m B) else 0) ≤ 6 * (∑ A ∈ S, m A + γ * Q) := by
  have hlayerCake (x : ℕ) (hx : x ≤ Q) : ∑ l ∈ range Q, (if l < x then 1 else 0) = x := by
    rw [← card_filter, show (range Q).filter (· < x) = range x by ext; simp; omega, card_range]
  calc _ = ∑ l ∈ range Q, ∑ A ∈ S with l < m A, ∑ B ∈ S with l < m B, if R A B then 1 else 0 := by
        simp only [sum_filter, ite_sum_zero]
        rw [sum_comm (s := range Q)]
        refine sum_congr rfl fun A _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun B _ => ?_
        by_cases hR : R A B
        · rw [← hlayerCake (min (m A) (m B)) ((min_le_left _ _).trans (hm A))]
          simp only [hR, ite_true, lt_min_iff, ite_and]
        · simp [hR]
    _ ≤ ∑ l ∈ range Q, 6 * ((S.filter (l < m ·)).card + γ) := sum_le_sum fun l _ => h _
    _ = _ := by
        simp only [← mul_sum, sum_add_distrib, card_filter]
        rw [sum_comm, sum_congr rfl fun A _ => hlayerCake _ (hm A)]
        simp [mul_comm]

lemma exists_kernel (S : Finset ℕ) (rk : ℕ → ℕ) (R : ℕ → ℕ → Prop) :
    ∃ K ⊆ S, ∀ A ∈ S, A ∈ K ↔ ∀ B ∈ K, R A B → rk B ≤ rk A := by
  induction S using Finset.induction_on_min_value rk with
  | empty => exact ⟨∅, by simp⟩
  | insert a S ha hmin ih =>
    obtain ⟨K, hK, h⟩ := ih
    by_cases hs : ∀ B ∈ K, R a B → rk B ≤ rk a
    · exact ⟨insert a K, insert_subset_insert _ hK, by grind⟩
    · exact ⟨K, hK.trans (subset_insert _ _), by grind⟩

namespace Cubic

variable (Γ : Cubic) (g N : ℕ) (c : ℕ → ℕ)

def link (A B : ℕ) : ℕ := ∑ v ∈ Γ.G, ∑ j ∈ range 3, if c v = A ∧ c (Γ.n v j) = B then 1 else 0

def colourClassMass (A : ℕ) : ℕ := ∑ v ∈ Γ.G, if c v = A then 1 + g * ∑ j ∈ range 3, (if c (Γ.n v j) = A then 0 else 1) else 0

def rk (A : ℕ) : ℕ := Γ.colourClassMass g c A * N + A

def cut : ℕ := ∑ v ∈ Γ.G, ∑ j ∈ range 3, if c (Γ.n v j) = c v then 0 else 1

structure Conn : Prop where
  mem : ∀ v ∈ Γ.G, c v ∈ Γ.G
  idem : ∀ v ∈ Γ.G, c (c v) = c v
  spread : ∀ P : ℕ → Prop, (∀ v ∈ Γ.G, ∀ j < 3, c (Γ.n v j) = c v → (P v ↔ P (Γ.n v j))) → ∀ v ∈ Γ.G, P v ↔ P (c v)

def Sparse (γ : ℕ) : Prop :=
  ∀ T : Finset ℕ, ∑ A ∈ T, ∑ B ∈ T, (if A ≠ B ∧ 0 < Γ.link c A B then 1 else 0) ≤ 6 * (T.card + γ)

structure Move (π : ℕ → ℕ) : Prop where
  mem : ∀ A ∈ Γ.G.image c, π A ∈ Γ.G.image c
  idem : ∀ A ∈ Γ.G.image c, π (π A) = π A
  leans : ∀ A ∈ Γ.G.image c, π A ≠ A → Γ.colourClassMass g c A ≤ 12 * g * Γ.link c A (π A)
  le : ∀ A ∈ Γ.G.image c, Γ.rk g N c A ≤ Γ.rk g N c (π A)
  best : ∀ A ∈ Γ.G.image c, ∀ B ∈ Γ.G.image c, π B = B → Γ.colourClassMass g c A ≤ 12 * g * Γ.link c A B →
    Γ.rk g N c B ≤ Γ.rk g N c (π A)

lemma link_comm (A B : ℕ) : Γ.link c A B = Γ.link c B A := by
  rw [link, Γ.symm fun u v => if c u = A ∧ c v = B then 1 else 0]; simp only [link, and_comm]

lemma link_pos {A B : ℕ} : 0 < Γ.link c A B ↔ ∃ v ∈ Γ.G, ∃ j < 3, c v = A ∧ c (Γ.n v j) = B := by
  simp only [link, Finset.sum_pos_iff, mem_range]; grind

lemma sum_link (F : ℕ → ℕ → ℕ) : ∑ v ∈ Γ.G, ∑ j ∈ range 3, F (c v) (c (Γ.n v j)) =
    ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, Γ.link c A B * F A B := by
  simp only [link, sum_mul]
  rw [← sum_product', ← sum_product']
  simp only [← sum_product' Γ.G]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_product, mem_range] at hx
  rw [sum_eq_single_of_mem (c x.1, c (Γ.n x.1 x.2))
    (mem_product.2 ⟨mem_image_of_mem c hx.1, mem_image_of_mem c (Γ.mem _ hx.1 _ hx.2)⟩)]
  · simp
  · grind

lemma colourClassMass_eq {A : ℕ} (hA : A ∈ Γ.G.image c) :
    Γ.colourClassMass g c A = #{v ∈ Γ.G | c v = A} + g * ∑ B ∈ Γ.G.image c, if B = A then 0 else Γ.link c A B := by
  have := Γ.sum_link c fun A' B => if A' = A then (if B = A then 0 else 1) else 0
  simp only [mul_ite, mul_zero, mul_one, ← ite_sum_zero, sum_ite_eq', ite_eq_left hA] at this
  rw [← this, card_filter, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by split_ifs <;> simp

lemma colourClassMass_pos {A : ℕ} (hA : A ∈ Γ.G.image c) : 0 < Γ.colourClassMass g c A := by
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
  exact Finset.sum_pos_iff.2 ⟨v, hv, by simp⟩

lemma card_le_colourClassMass (A : ℕ) : #{v ∈ Γ.G | c v = A} ≤ Γ.colourClassMass g c A := by
  rw [card_filter]; exact sum_le_sum fun v _ => by split_ifs <;> simp

lemma cut_comp (π : ℕ → ℕ) :
    Γ.cut (π ∘ c) = ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, if π B = π A then 0 else Γ.link c A B := by
  simpa only [mul_ite, mul_zero, mul_one, cut, Function.comp] using Γ.sum_link c fun A B => if π B = π A then 0 else 1

variable {Γ g N c}

lemma rk_mod {A : ℕ} (hA : A < N) : Γ.rk g N c A % N = A := by simp [rk, Nat.mod_eq_of_lt hA]

lemma rk_inj {A B : ℕ} (hA : A < N) (hB : B < N) (h : Γ.rk g N c A = Γ.rk g N c B) : A = B := by
  rw [← rk_mod (Γ := Γ) (g := g) (c := c) hA, h, rk_mod hB]

lemma exists_move (hN : ∀ A ∈ Γ.G.image c, A < N) : ∃ π, Γ.Move g N c π := by
  obtain ⟨K, hK, h⟩ := exists_kernel (Γ.G.image c) (Γ.rk g N c) fun A B => Γ.colourClassMass g c A ≤ 12 * g * Γ.link c A B
  choose π h1 h2 using fun A => exists_max_image (insert A (K.filter fun B => Γ.colourClassMass g c A ≤ 12 * g * Γ.link c A B))
    (Γ.rk g N c) (insert_nonempty _ _)
  simp only [mem_insert, mem_filter] at h1 h2
  have mem (A) (hA : A ∈ Γ.G.image c) : π A ∈ Γ.G.image c := (h1 A).elim (fun e => e.symm ▸ hA) fun e => hK e.1
  have stay (A) (hA : A ∈ K) : π A = A := (h1 A).elim id fun e =>
    rk_inj (hN _ (hK e.1)) (hN _ (hK hA)) (le_antisymm ((h A (hK hA)).1 hA _ e.1 e.2) (h2 _ _ (.inl rfl)))
  refine ⟨π, mem, fun A _ => (h1 A).elim (fun e => by simp [e]) fun e => stay _ e.1,
    fun A _ e => ((h1 A).resolve_left e).2, fun A _ => h2 _ _ (.inl rfl), fun A _ B hB e l => h2 _ _ (.inr ⟨?_, l⟩)⟩
  exact (h B hB).2 fun C hC l => by simpa [e] using h2 B C (.inr ⟨hC, l⟩)

variable {π : ℕ → ℕ}

lemma Move.conn (h : Γ.Move g N c π) (hc : Γ.Conn c) : Γ.Conn (π ∘ c) := by
  have key (v) (hv : v ∈ Γ.G) : π (c v) ∈ Γ.G ∧ c (π (c v)) = π (c v) := by
    obtain ⟨u, hu, e⟩ := mem_image.1 (h.mem _ (mem_image_of_mem c hv))
    exact e ▸ ⟨hc.mem u hu, hc.idem u hu⟩
  refine ⟨fun v hv => (key v hv).1, fun v hv => by simp [(key v hv).2, h.idem _ (mem_image_of_mem c hv)],
    fun P hP v hv => ?_⟩
  have old := hc.spread P fun v hv j hj e => hP v hv j hj (congrArg π e)
  have hA := mem_image_of_mem c hv
  by_cases e : π (c v) = c v
  · simpa [e] using old v hv
  obtain ⟨u, hu, j, hj, e1, e2⟩ := (Γ.link_pos c).1
    (Nat.pos_of_mul_pos_left ((Γ.colourClassMass_pos g c hA).trans_le (h.leans _ hA e)))
  rw [old v hv, Function.comp, ← e2, ← e1, ← old u hu, ← old _ (Γ.mem u hu j hj)]
  exact hP u hu j hj (by simp [e1, e2, h.idem _ hA])

lemma Move.colourClassMass_comp_le (h : Γ.Move g N c π) (B : ℕ) : Γ.colourClassMass g (π ∘ c) B ≤ 13 * Γ.colourClassMass g c B := by
  have h1 : Γ.colourClassMass g (π ∘ c) B ≤ ∑ A ∈ Γ.G.image c, if π A = B then Γ.colourClassMass g c A else 0 := by
    simp only [colourClassMass, ite_sum_zero]
    rw [sum_comm]
    refine sum_le_sum fun v hv => le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_image_of_mem c hv))
    simp only [Function.comp, ite_true]
    split_ifs with e
    · gcongr with j; grind
    · rfl
  refine h1.trans ?_
  by_cases hB : B ∈ Γ.G.image c
  · calc _ ≤ ∑ A ∈ Γ.G.image c, ((if A = B then Γ.colourClassMass g c B else 0) + 12 * g * if A = B then 0 else Γ.link c B A) :=
          sum_le_sum fun A hA => by have := h.leans A hA; rw [Γ.link_comm c B A]; grind
      _ ≤ _ := by
          rw [sum_add_distrib, sum_ite_eq', ite_eq_left hB, ← mul_sum]
          have := Γ.colourClassMass_eq g c hB
          rw [mul_assoc]; omega
  · rw [sum_eq_zero fun A hA => ite_eq_right fun e : π A = B => hB (e ▸ h.mem A hA)]; exact Nat.zero_le _

lemma Move.cut_le (h : Γ.Move g N c π) (hN : ∀ A ∈ Γ.G.image c, A < N) {γ Q : ℕ} (hs : Γ.Sparse c γ)
    (hQ : ∀ A, Γ.colourClassMass g c A ≤ Q) : 24 * (g * Γ.cut (π ∘ c)) ≤ 23 * (g * Γ.cut c) + (Γ.G.card + γ * Q) := by
  have e0 : Γ.cut c = _ := Γ.cut_comp c id
  have e1 := Γ.cut_comp c π
  have em : ∑ A ∈ Γ.G.image c, Γ.colourClassMass g c A = Γ.G.card + g * Γ.cut c := by
    rw [sum_congr rfl fun A => Γ.colourClassMass_eq g c, sum_add_distrib, ← card_eq_sum_card_image, ← mul_sum, e0]; rfl
  have light := sum_min_le (Γ.G.image c) _ _ γ Q hQ hs
  let σ (A B : ℕ) := if π A = B then (if π A = A then 0 else Γ.link c A B) else 0
  let μ (A B : ℕ) := if π A = A then 0 else if B = A then 0 else Γ.link c A B
  have h1 : Γ.cut (π ∘ c) + ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, (σ A B + σ B A) ≤ Γ.cut c := by
    simp only [e0, e1, ← sum_add_distrib]
    refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
    have i1 := h.idem A hA; have i2 := h.idem B hB
    simp only [σ, id, Γ.link_comm c B A]; clear * - i1 i2; grind
  have h2 : g * ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, μ A B ≤ 12 * g * ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, σ A B := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun A hA => ?_
    by_cases e : π A = A
    · simp [μ, e]
    · simp only [σ, μ, ite_eq_right e, sum_ite_eq, ite_eq_left (h.mem A hA)]
      exact le_trans (by rw [Γ.colourClassMass_eq g c hA]; omega) (h.leans A hA e)
  have h3 : 12 * g * Γ.cut c ≤ 12 * g * ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, (μ A B + μ B A) + ∑ A ∈ Γ.G.image c,
      ∑ B ∈ Γ.G.image c, if A ≠ B ∧ 0 < Γ.link c A B then min (Γ.colourClassMass g c A) (Γ.colourClassMass g c B) else 0 := by
    simp only [e0, mul_sum, ← sum_add_distrib, id]
    refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
    by_cases e : B = A
    · simp [e]
    by_cases hl : Γ.link c A B = 0
    · simp [hl]
    rw [ite_eq_right e, ite_eq_left ⟨Ne.symm e, Nat.pos_of_ne_zero hl⟩]
    by_cases st : π A = A ∧ π B = B
    · have b1 := h.best A hA B hB st.2
      have b2 := h.best B hB A hA st.1
      rw [st.1] at b1; rw [st.2, Γ.link_comm c B A] at b2
      have ne := mt (rk_inj (Γ := Γ) (g := g) (c := c) (hN B hB) (hN A hA)) e
      have mono (A B) (hA : A < N) (l : Γ.colourClassMass g c A < Γ.colourClassMass g c B) : Γ.rk g N c A < Γ.rk g N c B := by
        simp only [rk]; nlinarith
      have m1 := mono A B (hN A hA); have m2 := mono B A (hN B hB)
      refine le_add_left ?_
      clear * - b1 b2 ne m1 m2; omega
    · refine le_add_right (Nat.mul_le_mul_left _ ?_)
      simp only [μ, Γ.link_comm c B A]; clear * - st e; grind
  simp only [sum_add_distrib] at h1 h3
  rw [sum_comm (f := fun A B => σ B A)] at h1
  rw [sum_comm (f := fun A B => μ B A)] at h3
  rw [em] at light
  linarith [Nat.mul_le_mul_left g h1]

end Cubic

end GaussianFoundations.Seed.Division
end

-- PlanarCrossing/Division/Ranks.lean
section
open Finset

namespace GaussianFoundations.Seed.Division

lemma step_congr {g N t x : ℕ} {X Y : Finset ℕ} {own own' : ℕ → ℕ → ℕ} {nb nb' : ℕ → ℕ → ℕ → ℕ} (f : ℕ → ℕ)
    (hf : Set.InjOn f X) (hY : ∀ y ∈ X, f y ∈ Y) (ho : ∀ y ∈ X, ∀ u ≤ t + 1, own y u = own' (f y) u)
    (hn : ∀ y ∈ X, ∀ j < 3, ∀ u ≤ t + 1, nb y j u = nb' (f y) j u) (hx : x ∈ X)
    (all : ∀ v ∈ Y, own' v t % N = own' (f x) t % N → ∃ y ∈ X, f y = v) :
    Step g N X own nb t x ↔ Step g N Y own' nb' t (f x) := by
  have hm : mass g N X own nb t (own' (f x) t % N) = mass g N Y own' nb' t (own' (f x) t % N) := by
    refine sum_of_injOn f hf hY (fun v hv h => ite_eq_right fun e => h (all v hv e)) fun y hy => ?_
    rw [ho y hy t t.le_succ, sum_congr rfl fun j hj => by rw [hn y hy j (mem_range.1 hj) t t.le_succ]]
  have hp (B) : pull N X own nb t (own' (f x) t % N) B = pull N Y own' nb' t (own' (f x) t % N) B := by
    refine sum_of_injOn f hf hY (fun v hv h => ite_eq_right fun e => h (all v hv e)) fun y hy => ?_
    rw [ho y hy t t.le_succ, sum_congr rfl fun j hj => by
      rw [hn y hy j (mem_range.1 hj) t t.le_succ, hn y hy j (mem_range.1 hj) _ le_rfl]]
  simp only [Step, Choice, ho x hx t t.le_succ, ho x hx _ le_rfl, hm, hp]

namespace Cubic

variable {Γ : Cubic} {g N t : ℕ} {r r' : ℕ → ℕ → ℕ} {c π : ℕ → ℕ}

variable (Γ g N t r) in
def Steps : Prop := ∀ v ∈ Γ.G, Step g N Γ.G r (fun v j => r (Γ.n v j)) t v

lemma mass_eq (h : ∀ v ∈ Γ.G, r v t % N = c v) (A : ℕ) :
    mass g N Γ.G r (fun v j => r (Γ.n v j)) t A = Γ.colourClassMass g c A := by
  refine sum_congr rfl fun v hv => ?_
  dsimp only
  rw [h v hv, sum_congr rfl fun j hj => by rw [h _ (Γ.mem v hv j (mem_range.1 hj))]]

lemma Steps.unique (h : Γ.Steps g N t r) (h' : Γ.Steps g N t r') (e : ∀ v ∈ Γ.G, r v t % N = r' v t % N) :
    ∀ v ∈ Γ.G, r v t = r' v t ∧ r v (t + 1) % N = r' v (t + 1) % N := by
  have e1 (v) (hv : v ∈ Γ.G) : r v t = r' v t := by
    refine Nat.ext_div_mod (n := N) ?_ (e v hv)
    rw [(h v hv).1, (h' v hv).1, mass_eq e, mass_eq fun _ _ => rfl, e v hv]
  refine fun v hv => ⟨e1 v hv, ?_⟩
  by_contra bad
  obtain ⟨v, hv, top⟩ := exists_max_image (Γ.G.filter fun v => r v (t + 1) % N ≠ r' v (t + 1) % N) (r · t)
    ⟨v, mem_filter.2 ⟨hv, bad⟩⟩
  obtain ⟨hv, bad⟩ := mem_filter.1 hv
  have key (B) (hB : r v t ≤ B) : Choice g N Γ.G r (fun v j => r (Γ.n v j)) t v B ↔
      Choice g N Γ.G r' (fun v j => r' (Γ.n v j)) t v B := by
    obtain rfl | hB := hB.eq_or_lt
    · exact iff_of_true (.inl rfl) (.inl (e1 v hv))
    have (A : ℕ) : pull N Γ.G r (fun v j => r (Γ.n v j)) t A B = pull N Γ.G r' (fun v j => r' (Γ.n v j)) t A B := by
      refine sum_congr rfl fun u hu => if_congr (by rw [e u hu]) (sum_congr rfl fun j hj => if_congr ?_ rfl rfl) rfl
      have hn := Γ.mem u hu j (mem_range.1 hj)
      dsimp only
      rw [← e1 _ hn]
      refine and_congr_right fun eB => ?_
      rw [show r (Γ.n u j) (t + 1) % N = r' (Γ.n u j) (t + 1) % N from
        by_contra fun ne => (top _ (mem_filter.2 ⟨hn, ne⟩)).not_gt (eB ▸ hB)]
    rw [Choice, Choice, this, mass_eq e, mass_eq fun _ _ => rfl, e1 v hv]
  obtain ⟨B, c1, n1, m1⟩ := (h v hv).2
  obtain ⟨B', c2, n2, m2⟩ := (h' v hv).2
  have l1 := m2 B ((key B (m1 _ (.inl rfl))).1 c1)
  have l2 := m1 B' ((key B' (m2 _ (.inl (e1 v hv)))).2 c2)
  exact bad (by rw [n1, n2, le_antisymm l1 l2])

lemma Move.steps (h : Γ.Move g N c π) (hN : ∀ A ∈ Γ.G.image c, A < N) (h0 : ∀ v, r v t = Γ.rk g N c (c v))
    (h1 : ∀ v ∈ Γ.G, r v (t + 1) % N = π (c v)) : Γ.Steps g N t r := by
  have nm (v) (hv : v ∈ Γ.G) : r v t % N = c v := by rw [h0, rk_mod (hN _ (mem_image_of_mem c hv))]
  have hp (A B) (hB : B ∈ Γ.G.image c) :
      pull N Γ.G r (fun v j => r (Γ.n v j)) t A (Γ.rk g N c B) = if π B = B then Γ.link c A B else 0 := by
    simp only [pull, link, ite_sum_zero]
    refine sum_congr rfl fun v hv => sum_congr rfl fun j hj => ?_
    have hn := Γ.mem v hv j (mem_range.1 hj)
    have := rk_inj (Γ := Γ) (g := g) (c := c) (hN _ (mem_image_of_mem c hn)) (hN B hB)
    rw [nm v hv]; simp only [h0, h1 _ hn, rk_mod (hN B hB)]; clear * - this; grind
  intro v hv
  have hA := mem_image_of_mem c hv
  have hB := h.mem _ hA
  simp only [Step, Choice, mass_eq nm, nm v hv]
  refine ⟨?_, Γ.rk g N c (π (c v)), ?_, by rw [h1 v hv, rk_mod (hN _ hB)], ?_⟩
  · rw [h0, rk, add_comm, Nat.add_mul_div_right _ _ (hN _ hA).pos, Nat.div_eq_of_lt (hN _ hA), zero_add]
  · rw [hp _ _ hB, ite_eq_left (h.idem _ hA), h0]
    exact (eq_or_ne (π (c v)) (c v)).imp (congrArg _) (h.leans _ hA)
  · rintro B (rfl | l)
    · exact h0 v ▸ h.le _ hA
    have pos := Nat.pos_of_mul_pos_left ((Γ.colourClassMass_pos g c hA).trans_le l)
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Γ.G, r u t = B := by
      by_contra no
      refine pos.ne' (sum_eq_zero fun u hu => ite_eq_right_iff.2 fun _ => sum_eq_zero fun j hj => ite_eq_right fun e => ?_)
      exact no ⟨_, Γ.mem u hu j (mem_range.1 hj), e.1⟩
    have hC := mem_image_of_mem c hu
    rw [h0, hp _ _ hC] at pos l
    split_ifs at pos l with e
    · exact h0 u ▸ h.best _ hA _ hC e l
    · omega

variable (Γ) (p : Par)

structure Solves (r : ℕ → ℕ → ℕ) : Prop where
  first : ∀ v ∈ Γ.G, r v 0 % 2 ^ p.a = v
  steps : ∀ t < p.s, Γ.Steps (2 ^ p.k) (2 ^ p.a) t r
  last : ∀ v ∈ Γ.G, r v p.s < 2 ^ p.a

structure IsTrue (γ : ℕ) (r : ℕ → ℕ → ℕ) : Prop extends Γ.Solves p r where
  lt : ∀ v ∈ Γ.G, ∀ t, r v t < 2 ^ p.d
  inside : ∀ v ∈ Γ.G, ∀ t ≤ p.s, r v t % 2 ^ p.a ∈ Γ.G ∧ r (r v t % 2 ^ p.a) p.s = r v p.s
  conn : Γ.Conn (r · p.s)
  card_le : ∀ A, #{v ∈ Γ.G | r v p.s = A} ≤ p.Q
  cut_le : 2 ^ p.k * Γ.cut (r · p.s) ≤ 2 * Γ.G.card + γ * p.Q

variable {Γ p}

theorem Solves.unique (h : Γ.Solves p r) (h' : Γ.Solves p r') : ∀ v ∈ Γ.G, ∀ t ≤ p.s, r v t = r' v t := by
  have key (t) (ht : t ≤ p.s) : ∀ v ∈ Γ.G, r v t % 2 ^ p.a = r' v t % 2 ^ p.a := by
    induction t with
    | zero => exact fun v hv => by rw [h.first v hv, h'.first v hv]
    | succ t ih => exact fun v hv => ((h.steps t ht).unique (h'.steps t ht) (ih (by omega)) v hv).2
  intro v hv t ht
  obtain rfl | lt := ht.eq_or_lt
  · simpa only [Nat.mod_eq_of_lt (h.last v hv), Nat.mod_eq_of_lt (h'.last v hv)] using key _ ht v hv
  · exact ((h.steps t lt).unique (h'.steps t lt) (key t ht) v hv).1

theorem exists_true {γ : ℕ} (hG : ∀ v ∈ Γ.G, v < 2 ^ p.a) (hs : ∀ c, Γ.Conn c → Γ.Sparse c γ) : ∃ r, Γ.IsTrue p γ r := by
  have hN {c} (hc : Γ.Conn c) : ∀ A ∈ Γ.G.image c, A < 2 ^ p.a := forall_mem_image.2 fun v hv => hG _ (hc.mem v hv)
  choose! π hπ using fun c (hc : Γ.Conn c) => exists_move (g := 2 ^ p.k) (hN hc)
  obtain ⟨c, c0, cs⟩ : ∃ c : ℕ → ℕ → ℕ, c 0 = id ∧ ∀ t, c (t + 1) = π (c t) ∘ c t :=
    ⟨fun t => Nat.rec id (fun _ c => π c ∘ c) t, rfl, fun _ => rfl⟩
  have conn (t) : Γ.Conn (c t) := by
    induction t with
    | zero => rw [c0]; exact ⟨fun _ h => h, fun _ _ => rfl, fun _ _ _ _ => .rfl⟩
    | succ t ih => exact cs t ▸ (hπ _ ih).conn ih
  have three (P : ℕ → Prop) [DecidablePred P] : ∑ j ∈ range 3, (if P j then 0 else 1) ≤ 3 :=
    sum_le_card_nsmul (range 3) _ 1 fun _ _ => by split_ifs <;> simp
  have grow (t A) : Γ.colourClassMass (2 ^ p.k) (c t) A ≤ 2 ^ (p.k + 2 + 4 * t) := by
    induction t with
    | zero =>
      simp only [c0, colourClassMass, id, sum_ite_eq']
      split_ifs
      · rw [mul_zero, add_zero, pow_add]; nlinarith [three (Γ.n A · = A), Nat.two_pow_pos p.k]
      · exact Nat.zero_le _
    | succ t ih =>
      have := (hπ _ (conn t)).colourClassMass_comp_le A
      rw [cs, mul_add, ← add_assoc, pow_add]; omega
  have hQ (t) (ht : t ≤ p.s) (A) : Γ.colourClassMass (2 ^ p.k) (c t) A ≤ p.Q :=
    (grow t A).trans (Nat.pow_le_pow_right two_pos (by rw [Par.s] at ht; omega))
  have shrink (t) (ht : t ≤ p.s) : 24 ^ t * (2 ^ p.k * Γ.cut (c t)) ≤
      23 ^ t * 2 ^ (p.k + 2) * Γ.G.card + 24 ^ t * (Γ.G.card + γ * p.Q) := by
    induction t with
    | zero =>
      have : Γ.cut (c 0) ≤ Γ.G.card * 3 := sum_le_card_nsmul _ _ 3 fun v _ => three _
      refine le_add_right ?_
      rw [pow_add]; nlinarith [Nat.two_pow_pos p.k]
    | succ t ih =>
      have := Nat.mul_le_mul_left (24 ^ t) ((hπ _ (conn t)).cut_le (hN (conn t)) (hs _ (conn t)) (hQ t (by omega)))
      rw [cs, pow_succ 24, pow_succ 23]; linarith [ih (by omega)]
  have lt (t v) (hv : v ∈ Γ.G) : c t v < 2 ^ p.a := hG _ ((conn t).mem v hv)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ → ℕ, ∀ v t, r v t = if t < p.s then Γ.rk (2 ^ p.k) (2 ^ p.a) (c t) (c t v) else c t v :=
    ⟨_, fun _ _ => rfl⟩
  have nm (t v) (hv : v ∈ Γ.G) : r v t % 2 ^ p.a = c t v := by
    rw [hr]; split_ifs
    exacts [rk_mod (lt t v hv), Nat.mod_eq_of_lt (lt t v hv)]
  have rs (v) : r v p.s = c p.s v := by simp [hr]
  refine ⟨r, ⟨fun v hv => by rw [nm _ v hv, c0, id], fun t ht => ?_, fun v hv => rs v ▸ lt _ v hv⟩, fun v hv t => ?_,
    fun v hv t ht => ?_, by simpa only [rs] using conn p.s, fun A => ?_, ?_⟩
  · exact (hπ _ (conn t)).steps (hN (conn t)) (fun v => by rw [hr, ite_eq_left ht]) fun v hv => by rw [nm _ v hv, cs]; rfl
  · have : 2 ^ p.d = 2 ^ p.a * p.Q * 2 := by rw [Par.d, Par.Q, pow_succ, pow_add]
    have pos : 0 < p.Q := Nat.two_pow_pos _
    rw [hr, this, rk]; split_ifs with ht
    · nlinarith [hQ t ht.le (c t v), lt t v hv]
    · nlinarith [lt t v hv]
  · rw [nm t v hv, rs, rs]
    refine ⟨(conn t).mem v hv, ?_⟩
    generalize p.s = s at ht
    induction s, ht using Nat.le_induction with
    | base => exact (conn t).idem v hv
    | succ s _ ih => simp only [cs, Function.comp, ih]
  · simpa only [rs] using (Γ.card_le_colourClassMass _ _ A).trans (hQ _ le_rfl A)
  · have : 23 ^ p.s * 2 ^ (p.k + 2) ≤ 24 ^ p.s := by
      rw [Par.s, pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) _
    simp only [rs]
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by norm_num : 0 < 24) p.s)
    linarith [shrink _ le_rfl, Nat.mul_le_mul_right Γ.G.card this]

end Cubic

end GaussianFoundations.Seed.Division
end

-- PlanarCrossing/RibbonCutting/Glue.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division

variable {W W' L E : Type}

def Bal (D : Multiset (Port W)) : Prop := D.map mate = D

lemma paired_iff {G : Net W} : Paired G ↔ Bal (allPorts G) := Iff.rfl

lemma Bal.add_iff {A B : Multiset (Port W)} (h : Bal B) : Bal (A + B) ↔ Bal A := by
  unfold Bal at *; rw [Multiset.map_add, h, add_left_inj]

def recode (f : W → W') (d : Port W) : Port W' := (f d.1, d.2)

lemma Bal.map {D : Multiset (Port W)} (h : Bal D) (f : W → W') : Bal (D.map (recode f)) := by
  unfold Bal at *
  conv_rhs => rw [← h]
  simp only [Multiset.map_map]; rfl

lemma recode_recode {D : Multiset (Port W)} {f : W → W'} {g : W' → W} (h : ∀ d ∈ D, g (f d.1) = d.1) :
    (D.map (recode f)).map (recode g) = D := by
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl fun d hd => by simp [recode, h d hd]).trans (Multiset.map_id D)

lemma allPorts_recode {α : Type} (Y : Multiset α) (v : α → List (Port W)) (f : W → W') :
    allPorts (Y.map fun y => (v y).map (recode f)) = (allPorts (Y.map v)).map (recode f) := by
  induction Y using Multiset.induction <;> simp_all

lemma loose_recode {G : Net W} {G' : Net W'} {f : W → W'} (h : allPorts G' = (allPorts G).map (recode f)) :
    (loose G').card ≤ (loose G).card := by
  simp only [loose, h, Multiset.filter_map, Multiset.card_map]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun d h h' => h (Multiset.mem_map_of_mem _ h'))

lemma mem_loose {G : Net W} {d} : d ∈ loose G ↔ d ∈ allPorts G ∧ mate d ∉ allPorts G := Multiset.mem_filter

lemma loose_le (G : Net W) : loose G ≤ allPorts G := Multiset.filter_le ..

lemma exists_inner {G : Net W} (h : (allPorts G).Nodup) : ∃ B, Bal B ∧ allPorts G = loose G + B := by
  refine ⟨(allPorts G).filter fun d => mate d ∈ allPorts G, ?_, ?_⟩
  · refine (((h.filter _).map mate_injective).ext (h.filter _)).2 fun d => ?_
    conv_lhs => rw [← mate_mate d]
    rw [Multiset.mem_map_of_injective mate_injective]
    simp [and_comm]
  · rw [add_comm, loose]; convert (Multiset.filter_add_not _ _).symm

structure Setup (L E : Type) where
  p : Par
  ports : ℕ → List (Port (L ⊕ E))
  ok : ℕ → Prop
  f : L ⊕ E × ℕ × ℕ → ℕ
  g : ℕ → L ⊕ E × ℕ × ℕ
  inv : ∀ y, ok (p.vert y) → ∀ d ∈ p.labelledPorts ports y, g (f d.1) = d.1
  inv_leg : ∀ l, g (f (.inl l)) = .inl l
  deg : ∀ v, (ports v).length ≤ 3
  legs : ∀ v l, (.inl l, false) ∉ ports v
  lt : ∀ v, ok v → v < 2 ^ p.a

namespace Setup

variable (Z : Setup L E) {ls : List L} {γ : ℕ} {Y : Multiset ℕ}

def net (Y : Multiset ℕ) : Net ℕ := Y.map fun y => (Z.p.labelledPorts Z.ports y).map (recode Z.f)

def outside (ls : List L) : Multiset (Port ℕ) := (Multiset.ofList (outerVertex ls)).map (recode Z.f)

structure Sound (X : Finset ℕ) : Prop where
  passes : Z.p.Passes Z.ports X
  card : X.card ≤ Z.p.Q
  ok : ∀ y ∈ X, Z.ok (Z.p.vert y)
  nodup : (allPorts (Z.net X.val)).Nodup

def graphs (ls : List L) : Set (Multiset ℕ) := {G | (∀ v ∈ G, Z.ok v) ∧ Paired (outerVertex ls ::ₘ G.map Z.ports)}

def Tame (ls : List L) (γ : ℕ) : Prop :=
  ∀ G ∈ Z.graphs ls, (allPorts (G.map Z.ports)).Nodup ∧ Handles γ (G.map Z.ports) ∧
    ∀ G' ≤ G, Paired (G'.map Z.ports) → G' = 0

lemma erase (Y : Multiset ℕ) : allPorts ((Y.map Z.p.vert).map Z.ports) =
    (allPorts (Y.map (Z.p.labelledPorts Z.ports))).map (recode (Sum.map id Prod.fst)) := by
  rw [← allPorts_recode, Multiset.map_map]
  congr 2; funext y
  refine List.ext_getElem (by simp [Par.labelledPorts]) fun j h h' => ?_
  simp [Par.labelledPorts, recode, Function.comp_def]
  exact Prod.ext (by cases ((Z.ports (Z.p.vert y))[j]).1 <;> rfl) rfl

lemma bal_iff (h : ∀ y ∈ Y, Z.ok (Z.p.vert y)) :
    Bal (Z.outside ls + allPorts (Z.net Y)) ↔ Paired (outerVertex ls ::ₘ Y.map (Z.p.labelledPorts Z.ports)) := by
  rw [net, allPorts_recode, outside, ← Multiset.map_add, ← allPorts_cons, paired_iff]
  refine ⟨fun H => ?_, fun H => H.map _⟩
  have := H.map Z.g
  rwa [recode_recode] at this
  intro d hd
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  rcases Multiset.mem_cons.1 hv with rfl | hv
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hd; exact Z.inv_leg l
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hv; exact Z.inv y (h y hy) d hd

lemma paired_erase (h : Paired (outerVertex ls ::ₘ Y.map (Z.p.labelledPorts Z.ports))) :
    Paired (outerVertex ls ::ₘ (Y.map Z.p.vert).map Z.ports) := by
  have := Bal.map h (Sum.map id Prod.fst)
  rw [paired_iff, allPorts_cons, erase]
  simpa [outerVertex, Function.comp_def, recode] using this

lemma nodup_net (h : ∀ y ∈ Y, Z.ok (Z.p.vert y)) (H : (allPorts ((Y.map Z.p.vert).map Z.ports)).Nodup) :
    (allPorts (Z.net Y)).Nodup := by
  rw [erase] at H
  refine .of_map (recode Z.g) ?_
  rw [net, allPorts_recode, recode_recode]
  · exact H.of_map
  intro d hd
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hv
  exact Z.inv y (h y hy) d hd

lemma card_loose (Y : Multiset ℕ) : (loose (Z.net Y)).card ≤ (loose (Y.map (Z.p.labelledPorts Z.ports))).card :=
  loose_recode (allPorts_recode ..)

lemma card_loose_le (Y : Multiset ℕ) : (loose (Z.net Y)).card ≤ 3 * Y.card := by
  refine (Multiset.card_le_card (loose_le _)).trans ?_
  induction Y using Multiset.induction with
  | empty => simp [net]
  | cons y Y ih =>
    have := Z.deg (Z.p.vert y)
    simp [net, Par.labelledPorts] at ih ⊢; omega

variable {Z}

lemma Tame.onSurface (h : Z.Tame ls γ) {G} (hG : G ∈ Z.graphs ls) :
    ∃ G' : Finset ℕ, G'.val = G ∧ OnSurface Z.ports G' ls γ := by
  obtain ⟨h1, h2, h3⟩ := h G hG
  refine ⟨⟨G, Multiset.nodup_iff_ne_cons_cons.2 ?_⟩, rfl, fun v _ => Z.deg v, fun v _ => Z.legs v, h1, hG.2, h2⟩
  rintro v G rfl
  cases e : Z.ports v with
  | nil => simpa using h3 {v} (by simp) (by simp [Paired, allPorts, e])
  | cons d l =>
    simp only [Multiset.map_cons, allPorts_cons, Multiset.nodup_add, Multiset.disjoint_left] at h1
    obtain ⟨-, -, h1⟩ := h1
    exact @h1 d (by simp [e]) (by simp [e])

end Setup

structure RibbonCuttingDef1 (Z : Setup L E) where
  valid : ℕ → Prop
  piece : ℕ → Finset ℕ
  report : ℕ → List (Port ℕ)
  bij : Set.BijOn piece {a | valid a} {X | Z.Sound X}
  report_eq : ∀ a, valid a → (report a : Multiset _) = loose (Z.net (piece a).val)

namespace RibbonCuttingDef1

variable {Z : Setup L E} (I : RibbonCuttingDef1 Z) {ls : List L} {γ : ℕ} {R : Finset ℕ}

def complete (ls : List L) : Set (Finset ℕ) :=
  {R | (∀ a ∈ R, I.valid a) ∧ Bal (Z.outside ls + allPorts (R.val.map I.report))}

def labelled (R : Finset ℕ) : Multiset ℕ := (R.val.map I.piece).bind Finset.val

def graph (R : Finset ℕ) : Multiset ℕ := (I.labelled R).map Z.p.vert

variable {I}

lemma sound {a} (h : I.valid a) : Z.Sound (I.piece a) := I.bij.mapsTo h

lemma ok_labelled (h : ∀ a ∈ R, I.valid a) : ∀ y ∈ I.labelled R, Z.ok (Z.p.vert y) := by
  intro y hy
  obtain ⟨a, ha, hy⟩ : ∃ a ∈ R, y ∈ I.piece a := by simpa [labelled] using hy
  exact (sound (h a ha)).ok y hy

lemma inner (h : ∀ a ∈ R, I.valid a) :
    ∃ B, Bal B ∧ allPorts (Z.net (I.labelled R)) = allPorts (R.val.map I.report) + B := by
  induction R using Finset.cons_induction with
  | empty => exact ⟨0, rfl, rfl⟩
  | cons a R ha ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨B, hB, e⟩ := ih h.2
    obtain ⟨B', hB', e'⟩ := exists_inner (sound h.1).nodup
    refine ⟨B + B', hB'.add_iff.2 hB, ?_⟩
    have : Z.net (I.labelled (R.cons a ha)) = Z.net (I.piece a).val + Z.net (I.labelled R) := by
      simp only [labelled, Finset.cons_val, Multiset.map_cons, Multiset.cons_bind, Setup.net, Multiset.map_add]
    rw [this, allPorts_add, e, e', Finset.cons_val, Multiset.map_cons, allPorts_cons, I.report_eq a h.1]
    abel

lemma mem_complete : R ∈ I.complete ls ↔
    (∀ a ∈ R, I.valid a) ∧ Paired (outerVertex ls ::ₘ (I.labelled R).map (Z.p.labelledPorts Z.ports)) := by
  refine and_congr_right fun h => ?_
  obtain ⟨B, hB, e⟩ := inner h
  rw [← Z.bal_iff (ok_labelled h), e, ← add_assoc, hB.add_iff]

lemma graph_mem (h : R ∈ I.complete ls) : I.graph R ∈ Z.graphs ls :=
  ⟨Multiset.forall_mem_map_iff.2 (ok_labelled h.1), Z.paired_erase (mem_complete.1 h).2⟩

lemma passes (h : R ∈ I.complete ls) : ∀ X ∈ R.val.map I.piece, Z.p.Passes Z.ports X :=
  Multiset.forall_mem_map_iff.2 fun a ha => (sound (h.1 a ha)).passes

theorem bijOn (hP : PiecesClaim) (hZ : Z.Tame ls γ) : Set.BijOn I.graph (I.complete ls) (Z.graphs ls) := by
  refine ⟨fun _ => graph_mem, ?_, fun G hG => ?_⟩
  · suffices ∀ R ∈ I.complete ls, ∀ R' ∈ I.complete ls, I.graph R = I.graph R' → R ⊆ R' from
      fun R h R' h' e => (this R h R' h' e).antisymm (this R' h' R h e.symm)
    intro R h R' h' e a ha
    obtain ⟨G, eG, hG⟩ := hZ.onSurface (graph_mem h)
    obtain ⟨H, hH, -⟩ := hP _ _ Z.p _ _ _ _ hG fun v hv => Z.lt v ((graph_mem h).1 v (eG ▸ hv))
    have e1 := (hH _).1 ⟨passes h, eG.symm, (mem_complete.1 h).2⟩
    have e2 := (hH _).1 ⟨passes h', (eG.trans e).symm, (mem_complete.1 h').2⟩
    have : I.piece a ∈ R'.val.map I.piece := by rw [e2, ← e1]; exact Multiset.mem_map_of_mem _ ha
    obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 this
    exact I.bij.injOn (h'.1 b hb) (h.1 a ha) e ▸ hb
  obtain ⟨G, rfl, hS⟩ := hZ.onSurface hG
  obtain ⟨H, hH, hQ, -⟩ := hP _ _ Z.p _ _ _ _ hS fun v hv => Z.lt v (hG.1 v hv)
  obtain ⟨h1, h2, h3⟩ := (hH _).2 rfl
  have ok : ∀ y ∈ H.val.bind Finset.val, Z.ok (Z.p.vert y) := Multiset.forall_mem_map_iff.1 (h2 ▸ hG.1)
  have nd := Z.nodup_net ok (h2 ▸ hS.nodup)
  have : ∀ X ∈ H, Z.Sound X := fun X hX => by
    refine ⟨h1 X hX, (hQ X hX).1, fun y hy => ok y (Multiset.mem_bind.2 ⟨X, hX, hy⟩), ?_⟩
    obtain ⟨H', e⟩ := Multiset.exists_cons_of_mem hX
    rw [e, Multiset.cons_bind, Setup.net, Multiset.map_add, allPorts_add] at nd
    exact (Multiset.nodup_add.1 nd).1
  obtain ⟨R, hR, rfl⟩ := Finset.subset_set_image_iff.1 fun X hX => I.bij.surjOn (this X hX)
  rw [Finset.image_val_of_injOn (I.bij.injOn.mono hR)] at h2 h3
  exact ⟨R, mem_complete.2 ⟨fun a ha => hR ha, h3⟩, h2⟩

lemma report_ne (hZ : Z.Tame ls γ) (h : R ∈ I.complete ls) {a} (ha : a ∈ R) : I.report a ≠ [] := by
  intro e
  have hX := sound (h.1 a ha)
  obtain ⟨B, hB, e'⟩ := exists_inner hX.nodup
  rw [← I.report_eq a (h.1 a ha), e] at e'
  have := Z.paired_erase ((Z.bal_iff (ls := []) (Y := (I.piece a).val) hX.ok).1
    (by simpa [e', Setup.outside, outerVertex] using hB))
  have := (hZ _ (graph_mem h)).2.2 ((I.piece a).val.map Z.p.vert)
    (Multiset.map_le_map (Multiset.le_bind _ (Multiset.mem_map_of_mem _ ha))) (by simpa [Paired, outerVertex] using this)
  exact hX.passes.nonempty.ne_empty (by simpa using this)

lemma eq_of_report (hZ : Z.Tame ls γ) (h : R ∈ I.complete ls) {a b d} (ha : a ∈ R) (hb : b ∈ R)
    (da : d ∈ I.report a) (db : d ∈ I.report b) : a = b := by
  have nd := Z.nodup_net (ok_labelled h.1) (hZ _ (graph_mem h)).1
  obtain ⟨B, -, e⟩ := inner h.1
  obtain ⟨R', e'⟩ := Multiset.exists_cons_of_mem ha
  rw [e, e', Multiset.map_cons, allPorts_cons] at nd
  rcases Multiset.mem_cons.1 (e' ▸ show b ∈ R.val from hb) with rfl | hb
  · rfl
  exact (Multiset.disjoint_left.1 (Multiset.nodup_add.1 (Multiset.nodup_add.1 nd).1).2.2 da
    (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ hb, db⟩)).elim

lemma sum_report (hP : PiecesClaim) (hZ : Z.Tame ls γ) (h : R ∈ I.complete ls) :
    2 ^ Z.p.k * ∑ a ∈ R, (I.report a).length ≤ 2 * (I.graph R).card + γ * Z.p.Q + 2 ^ Z.p.k * ls.length := by
  obtain ⟨G, eG, hG⟩ := hZ.onSurface (graph_mem h)
  obtain ⟨H, hH, -, hc⟩ := hP _ _ Z.p _ _ _ _ hG fun v hv => Z.lt v ((graph_mem h).1 v (eG ▸ hv))
  have e := (hH _).1 ⟨passes h, eG.symm, (mem_complete.1 h).2⟩
  rw [← eG]
  refine le_trans (Nat.mul_le_mul_left _ ?_) hc
  rw [Finset.sum_eq_multiset_sum H, ← e, Multiset.map_map]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [← Multiset.coe_card, I.report_eq a (h.1 a ha)]
  exact Z.card_loose _

end RibbonCuttingDef1

end GaussianFoundations.Seed.Narrow
end
end

-- PlanarCrossing/RibbonCutting/Words.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division

def quad (a b c d : ℕ) : ℕ := Nat.pair (Nat.pair a b) (Nat.pair c d)

@[simp] lemma quad_inj {a b c d a' b' c' d'} : quad a b c d = quad a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp [quad, and_assoc]

lemma pair_lt {a b m : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) : Nat.pair a b < 2 ^ (m * 2) :=
  (Nat.pair_lt_max_add_one_sq a b).trans_le (by rw [pow_mul]; gcongr; omega)

def sideOf (h w k c : ℕ) : ℕ := if 2 ≤ c then c % 2 else if k < h ^ 3 ∨ (k - h ^ 3) % (2 * w) < w then 1 else 0

def wordOf (h w i k c A : ℕ) : ℕ :=
  if 2 ≤ c then quad (2 * A + 2) i k 0 else if k < h ^ 3 then quad 0 i k c
  else if (k - h ^ 3) % (2 * w) < w then quad (2 * A + 1) i k c
  else quad (2 * A + 1) ((i + 2 ^ min ((k - h ^ 3) / (2 * w)) h) % 2 ^ h)
    (h ^ 3 + 2 * w * ((k - h ^ 3) / (2 * w)) + (2 * w - 1 - (k - h ^ 3) % (2 * w))) c

def toPort (c : ℕ) : Port ℕ := (c / 2, c % 2 = 1)

def ofPort (d : Port ℕ) : ℕ := 2 * d.1 + d.2.toNat

@[simp] lemma toPort_ofPort (d : Port ℕ) : toPort (ofPort d) = d := by
  obtain ⟨a, _ | _⟩ := d <;> simp [toPort, ofPort]; omega

@[simp] lemma ofPort_toPort (c : ℕ) : ofPort (toPort c) = c := by
  by_cases h : c % 2 = 1 <;> simp [toPort, ofPort, h] <;> omega

def codeOf (h w i k c own nb : ℕ) : ℕ :=
  2 * wordOf h w i k c (if sideOf h w k c = 1 then Nat.pair own nb else Nat.pair nb own) + sideOf h w k c

structure Framed where
  P : CountedTileSet
  (h w n k : ℕ)
  fits : P.Fits (numLegs h w) h n
  n_le : n ≤ h
  h_pos : 1 ≤ h

namespace Framed

variable (F : Framed)

abbrev Tile := {t : F.P.Tile // ∀ k y s, (.inl (k, y), s) ∈ F.P.ports t → k < numLegs F.h F.w ∧ y < 2}

def size : ℕ := Fintype.card F.Tile

lemma size_le : F.size ≤ 2 ^ F.n := (Fintype.card_subtype_le _).trans F.fits.card

lemma size_le' : F.size ≤ 2 ^ F.h := F.size_le.trans (Nat.pow_le_pow_right two_pos F.n_le)

def tile : Fin F.size ≃ F.Tile := (Fintype.equivFin _).symm

def raw (i : ℕ) : List (Port ((ℕ × ℕ) ⊕ F.P.Edge)) := if h : i < F.size then F.P.ports (F.tile ⟨i, h⟩).1 else []

def count (i : ℕ) : Counter := if h : i < F.size then F.P.count (F.tile ⟨i, h⟩).1 else 0

lemma length_raw_le_three (i) : (F.raw i).length ≤ 3 := by unfold raw; split_ifs <;> simp [F.fits.deg]

lemma lt_numLegs_of_mem_raw {i k y s} (h : (.inl (k, y), s) ∈ F.raw i) : k < numLegs F.h F.w ∧ y < 2 := by
  unfold raw at h; split_ifs at h
  · exact (F.tile _).2 k y s h
  · simp at h

def words : List ((ℕ × ℕ) ⊕ F.P.Edge) := (List.range F.size).flatMap fun i => (F.raw i).map Prod.fst

lemma mem_words {i d} (h : d ∈ F.raw i) : d.1 ∈ F.words := by
  refine List.mem_flatMap.2 ⟨i, ?_, List.mem_map_of_mem h⟩
  by_contra c; rw [List.mem_range] at c; simp [raw, c] at h

def edge (e : F.P.Edge) : ℕ := @List.idxOf _ instBEqOfDecidableEq (.inr e) F.words

lemma edge_le (e) : F.edge e ≤ F.size * 3 := by
  let _ : BEq ((ℕ × ℕ) ⊕ F.P.Edge) := instBEqOfDecidableEq
  refine List.idxOf_le_length.trans ?_
  rw [words, List.length_flatMap]
  exact (List.sum_le_length_nsmul _ 3 (List.forall_mem_map.2 fun i _ => by simpa using F.length_raw_le_three i)).trans (by simp)

def place (i j : ℕ) : ℕ := ((F.raw i)[j]?).elim 0 fun d => d.1.elim Prod.fst F.edge

def kind (i j : ℕ) : ℕ := ((F.raw i)[j]?).elim 0 fun d => d.1.elim Prod.snd fun _ => 2 + d.2.toNat

lemma place_le (i j) : F.place i j ≤ numLegs F.h F.w + 2 ^ F.h * 3 ∧ F.kind i j < 4 := by
  unfold place kind
  rcases e : (F.raw i)[j]? with _ | ⟨⟨k, y⟩ | e', s⟩
  · simp
  · have := F.lt_numLegs_of_mem_raw (List.mem_of_getElem? e); simp; omega
  · have := F.edge_le e'; have := F.size_le'; have := s.toNat_le; simp; omega

abbrev Edge := (ℕ × ℕ × ℕ) ⊕ ℕ × F.P.Edge

def ports (v : ℕ) : List (Port ((ℕ × ℕ × ℕ) ⊕ F.Edge)) := globalPorts F.h F.w (v % 2 ^ F.h) (F.raw (v / 2 ^ F.h))

def par : Par := ⟨F.k, F.h + F.h⟩

def code : (ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ → ℕ
  | .inl (i, k, y) => quad 0 i k y
  | .inr (.inl (i, k, y), a, b) => quad (2 * Nat.pair a b + 1) i k y
  | .inr (.inr (i, e), a, b) => quad (2 * Nat.pair a b + 2) i (F.edge e) 0

def used : Set ((ℕ × ℕ × ℕ) ⊕ F.Edge × ℕ × ℕ) := {x | ∀ i e c, x = .inr (.inr (i, e), c) → .inr e ∈ F.words}

lemma code_inj : Set.InjOn F.code F.used := by
  rintro (⟨i, k, y⟩ | ⟨⟨i, k, y⟩ | ⟨i, e⟩, a, b⟩) hx (⟨i', k', y'⟩ | ⟨⟨i', k', y'⟩ | ⟨i', e'⟩, a', b'⟩) - h <;>
    simp only [code, quad_inj] at h <;> try omega
  · simp_all
  · simp_all
  · let _ : BEq ((ℕ × ℕ) ⊕ F.P.Edge) := instBEqOfDecidableEq
    have := (List.idxOf_inj (hx _ _ _ rfl)).1 h.2.2.1
    simp_all

def setup : Setup (ℕ × ℕ × ℕ) F.Edge where
  p := F.par
  ports := F.ports
  ok v := v / 2 ^ F.h < F.size
  f := F.code
  g := Function.invFunOn F.code F.used
  inv y _ d hd := F.code_inj.leftInvOn_invFunOn fun i e c h => by
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hd
    obtain ⟨⟨⟨k, y⟩ | e', s⟩, hd, E⟩ := List.mem_map.1 (List.getElem_mem hj) <;> rw [← E] at h <;> clear E
    · dsimp only at h; split_ifs at h <;> simp at h
    · simp at h; exact h.1.2 ▸ F.mem_words hd
  inv_leg l := F.code_inj.leftInvOn_invFunOn (by simp [used])
  deg v := by simpa [ports, globalPorts] using F.length_raw_le_three _
  legs v l h := by
    obtain ⟨⟨⟨k, y⟩ | e', s⟩, -, h⟩ := List.mem_map.1 h
    · dsimp only at h; split_ifs at h <;> simp at h
    · simp at h
  lt v h := by simpa [par, pow_add, Nat.div_lt_iff_lt_mul] using h.trans_le F.size_le'

def idx (y : ℕ) : ℕ := F.par.vert y / 2 ^ F.h

def port (y j : ℕ) : ℕ :=
  codeOf F.h F.w (F.par.vert y % 2 ^ F.h) (F.place (F.idx y) j) (F.kind (F.idx y) j) (fld F.par.hb y 3) (fld F.par.hb y j)

lemma mod_min (i r h : ℕ) : (i + 2 ^ min r h) % 2 ^ h = (i + 2 ^ r) % 2 ^ h := by
  rcases le_total r h with c | c
  · rw [min_eq_left c]
  · obtain ⟨d, e⟩ := pow_dvd_pow 2 c; simp [c, e]

lemma net_eq (Y : Multiset ℕ) :
    F.setup.net Y = Y.map fun y => (List.range (F.raw (F.idx y)).length).map fun j => toPort (F.port y j) := by
  refine Multiset.map_congr rfl fun y _ =>
    List.ext_getElem (by simp [setup, Par.labelledPorts, ports, globalPorts, idx]) fun j _ hj => ?_
  rw [List.length_map, List.length_range] at hj
  have hd := List.getElem_mem hj
  simp only [List.getElem_map, List.getElem_range, port, place, kind, List.getElem?_eq_getElem hj, Option.elim]
  simp only [setup, Par.labelledPorts, ports, globalPorts, List.getElem_mapIdx, List.getElem_map, idx] at hd ⊢
  generalize (F.raw (F.par.vert y / 2 ^ F.h))[j]'hj = d at hd ⊢
  generalize F.par.vert y % 2 ^ F.h = i
  refine (toPort_ofPort _).symm.trans (congrArg toPort ?_)
  obtain ⟨⟨k, c⟩ | e, s⟩ := d
  · have := not_le.2 (F.lt_numLegs_of_mem_raw hd).2
    by_cases a : k < F.h ^ 3
    · simp [codeOf, wordOf, sideOf, ofPort, recode, code, this, a]
    by_cases b : (k - F.h ^ 3) % (2 * F.w) < F.w <;>
      simp [codeOf, wordOf, sideOf, ofPort, recode, code, this, a, b, mod_min]
  · cases s <;> simp [codeOf, wordOf, sideOf, ofPort, recode, code]

def name (t : F.P.Placed F.h F.w) : ℕ := t.1 + 2 ^ F.h * F.tile.symm t.2

lemma name_div (t) : F.name t / 2 ^ F.h = F.tile.symm t.2 := by
  rw [name, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt t.1.2, zero_add]

lemma name_mod (t) : F.name t % 2 ^ F.h = t.1 := by rw [name, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.1.2]

lemma name_inj : Function.Injective F.name := fun t u h =>
  Prod.ext (Fin.ext (by rw [← name_mod, h, name_mod]))
    (F.tile.symm.injective (Fin.ext (by rw [← name_div, h, name_div])))

lemma name_div_two_pow_lt_size (t) : F.name t / 2 ^ F.h < F.size := by rw [name_div]; exact Fin.is_lt _

lemma ports_name : F.setup.ports ∘ F.name = CountedTileSet.Placed.ports := by
  funext t; simp [setup, ports, name_div, name_mod, raw, CountedTileSet.Placed.ports]

lemma count_name (t) : F.count (F.name t / 2 ^ F.h) = F.P.count t.2.1 := by simp [count, name_div]

lemma name_bij (x) :
    Set.BijOn (Multiset.map F.name) (F.P.surfaces F.h F.w x) (F.setup.graphs (inputLegs F.h x)) := by
  refine ⟨fun R h => ⟨Multiset.forall_mem_map_iff.2 fun t _ => F.name_div_two_pow_lt_size t, ?_⟩,
    (Multiset.map_injective F.name_inj).injOn, ?_⟩
  · rwa [Multiset.map_map, ports_name]
  rintro G ⟨h, h'⟩
  obtain ⟨R, rfl⟩ : ∃ R : Multiset _, R.map F.name = G := by
    refine ⟨G.pmap (fun v hv => (⟨v % 2 ^ F.h, Nat.mod_lt _ (by positivity)⟩, F.tile ⟨_, hv⟩)) h, ?_⟩
    refine (Multiset.map_pmap ..).trans ?_
    simp [name, Nat.mod_add_div]
    exact (Multiset.pmap_eq_map _ id _ _).trans G.map_id
  rw [Multiset.map_map, ports_name] at h'
  exact ⟨R, h', rfl⟩

def graphCounter (G : Multiset ℕ) : Counter := 2 ^ F.h • F.P.start + (G.map fun v => F.count (v / 2 ^ F.h)).sum

lemma graphCounter_name (R) : F.graphCounter (Multiset.map F.name R) = F.P.frameTotalCount R := by
  simp only [graphCounter, CountedTileSet.frameTotalCount, Multiset.map_map, Function.comp_def, count_name]

variable (hS : SurfaceClaim) (x : ℕ → ℕ)
include hS

lemma value_eq : F.P.value F.h F.w x = ∑ᶠ G ∈ F.setup.graphs (inputLegs F.h x), weight (F.graphCounter G) :=
  (hS _ _ _ _ x F.h_pos F.fits.good F.fits.tight).1.trans
    (finsum_mem_eq_of_bijOn _ (F.name_bij x) fun R _ => by rw [graphCounter_name])

lemma tame : F.setup.Tame (inputLegs F.h x) (2 ^ F.h * F.h) := by
  intro G hG
  obtain ⟨R, hR, rfl⟩ := (F.name_bij x).surjOn hG
  obtain ⟨a, b, c, -⟩ := (hS _ _ _ _ x F.h_pos F.fits.good F.fits.tight).2 R hR
  rw [Multiset.map_map, ports_name]
  refine ⟨a, b, fun G' hG' h => ?_⟩
  obtain ⟨R', hR', rfl⟩ : ∃ R' ≤ R, R'.map F.name = G' := by
    obtain ⟨l⟩ := R
    obtain ⟨l'⟩ := G'
    obtain ⟨u, hu, s⟩ := hG'
    obtain ⟨v, hv, rfl⟩ := List.sublist_map_iff.1 s
    exact ⟨v, hv.subperm, Quot.sound hu⟩
  rw [Multiset.map_map, ports_name] at h
  rw [c R' hR' h]; rfl

lemma card_le {V G} (hV : F.P.Size F.h F.w V) (hG : G ∈ F.setup.graphs (inputLegs F.h x)) (h : 0 ≤ F.graphCounter G) :
    G.card ≤ 2 ^ F.h * V := by
  obtain ⟨R, hR, rfl⟩ := (F.name_bij x).surjOn hG
  rw [graphCounter_name] at h
  rw [Multiset.card_map]
  exact ((hS _ _ _ _ x F.h_pos F.fits.good F.fits.tight).2 R hR).2.2.2 V hV h

end Framed

end GaussianFoundations.Seed.Narrow
end
end

-- PlanarCrossing/Division/EdgeIncidenceWire.lean
section
open Finset

namespace GaussianFoundations.Seed.Division

variable {L E W : Type} {ports : ℕ → List (Port (L ⊕ E))} {G : Finset ℕ} {ls : List L} {γ : ℕ}

lemma mem_ports {f : ℕ → List (Port W)} {d : Port W} : d ∈ allPorts (G.val.map f) ↔ ∃ v ∈ G, d ∈ f v := by
  simp [mem_allPorts]

lemma mate_mem {N : Net W} (h : Paired N) {d : Port W} (hd : d ∈ allPorts N) : mate d ∈ allPorts N :=
  h ▸ Multiset.mem_map_of_mem _ hd

lemma edge_mem {N : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ N)) {e : E} {b : Bool} (hd : (.inr e, b) ∈ allPorts N) :
    (.inr e, !b) ∈ allPorts N := by
  simpa [outerVertex] using mate_mem h (d := (.inr e, b)) (by simp [hd])

lemma OnSurface.nodup_ports (h : OnSurface ports G ls γ) {v : ℕ} (hv : v ∈ G) : (ports v).Nodup :=
  (Multiset.nodup_bind.1 h.nodup).1 _ (Multiset.mem_map_of_mem _ hv)

lemma OnSurface.owner (h : OnSurface ports G ls γ) {u v : ℕ} (hu : u ∈ G) (hv : v ∈ G) {d} (du : d ∈ ports u)
    (dv : d ∈ ports v) : u = v := by
  by_contra ne
  have := h.nodup
  rw [← Multiset.cons_erase (s := G.val) hv, Multiset.map_cons, allPorts_cons, Multiset.nodup_add] at this
  exact Multiset.disjoint_left.1 this.2.2 (Multiset.mem_coe.2 dv)
    ((mem_ports (G := G.erase v)).2 ⟨u, mem_erase.2 ⟨ne, hu⟩, du⟩)

lemma OnSurface.place (h : OnSurface ports G ls γ) {u v i j : ℕ} (hu : u ∈ G) (hv : v ∈ G) {d}
    (du : (ports u)[i]? = some d) (dv : (ports v)[j]? = some d) : u = v ∧ i = j := by
  obtain rfl := h.owner hu hv (List.mem_of_getElem? du) (List.mem_of_getElem? dv)
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 du
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 dv
  exact ⟨rfl, (h.nodup_ports hu).getElem_inj_iff.1 e.symm⟩

lemma OnSurface.lt (h : OnSurface ports G ls γ) {v j : ℕ} (hv : v ∈ G) {d} (dv : (ports v)[j]? = some d) : j < 3 :=
  (List.getElem?_eq_some_iff.1 dv).1.trans_le (h.deg v hv)

structure IsEdgeNumberingWire (ports : ℕ → List (Port (L ⊕ E))) (G : Finset ℕ) (n : ℕ → ℕ → ℕ) : Prop where
  mem : ∀ v ∈ G, ∀ j < 3, n v j ∈ G
  symm : ∀ F : ℕ → ℕ → ℕ, ∑ v ∈ G, ∑ j ∈ range 3, F v (n v j) = ∑ v ∈ G, ∑ j ∈ range 3, F (n v j) v
  edge : ∀ v ∈ G, ∀ j e b, (ports v)[j]? = some (.inr e, b) → (.inr e, !b) ∈ ports (n v j)
  idle : ∀ v ∈ G, ∀ j, (∀ e b, (ports v)[j]? ≠ some (.inr e, b)) → n v j = v

lemma OnSurface.exists_isEdgeNumberingWire (h : OnSurface ports G ls γ) : ∃ n, IsEdgeNumberingWire ports G n := by
  have (v) (hv : v ∈ G) (j : ℕ) : ∃ u ∈ G, ∃ i : ℕ,
      (∀ e b, (ports v)[j]? = some (.inr e, b) → (ports u)[i]? = some (.inr e, !b)) ∧
      ((∀ e b, (ports v)[j]? ≠ some (.inr e, b)) → u = v ∧ i = j) := by
    by_cases! ex : ∃ e b, (ports v)[j]? = some (.inr e, b)
    · obtain ⟨e, b, he⟩ := ex
      obtain ⟨u, hu, m⟩ := mem_ports.1 (edge_mem h.paired (mem_ports.2 ⟨v, hv, List.mem_of_getElem? he⟩))
      obtain ⟨i, hi⟩ := List.getElem?_of_mem m
      exact ⟨u, hu, i, fun _ _ e => by cases he.symm.trans e; exact hi, fun no => (no _ _ he).elim⟩
    · exact ⟨v, hv, j, fun e b he => (ex e b he).elim, fun _ => ⟨rfl, rfl⟩⟩
  choose! n mem m edge idle using this
  have inv (x : ℕ × ℕ) (hx : x ∈ G ×ˢ range 3) : (n x.1 x.2, m x.1 x.2) ∈ G ×ˢ range 3 ∧
      (n (n x.1 x.2) (m x.1 x.2), m (n x.1 x.2) (m x.1 x.2)) = x := by
    obtain ⟨v, j⟩ := x
    simp only [mem_product, mem_range, Prod.mk.injEq] at hx ⊢
    have hn := mem v hx.1 j
    by_cases! ex : ∃ e b, (ports v)[j]? = some (.inr e, b)
    · obtain ⟨e, b, he⟩ := ex
      have e1 := edge v hx.1 j e b he
      exact ⟨⟨hn, h.lt hn e1⟩, h.place (mem _ hn _) hx.1 (edge _ hn _ _ _ e1) (by simpa using he)⟩
    · simp [idle v hx.1 j ex, hx]
  refine ⟨n, fun v hv j _ => mem v hv j, fun F => ?_, fun v hv j e b he => List.mem_of_getElem? (edge v hv j e b he),
    fun v hv j no => (idle v hv j no).1⟩
  rw [← sum_product', ← sum_product']
  exact sum_nbij' (fun x => (n x.1 x.2, m x.1 x.2)) (fun x => (n x.1 x.2, m x.1 x.2)) (fun x hx => (inv x hx).1)
    (fun x hx => (inv x hx).1) (fun x hx => (inv x hx).2) (fun x hx => (inv x hx).2)
    fun x hx => congrArg (fun y : ℕ × ℕ => F y.1 (n x.1 x.2)) (inv x hx).2.symm

lemma IsEdgeNumberingWire.cases {n} (h : IsEdgeNumberingWire ports G n) {v : ℕ} (hv : v ∈ G) (j : ℕ) :
    n v j = v ∨ ∃ e b, (ports v)[j]? = some (.inr e, b) ∧ (.inr e, !b) ∈ ports (n v j) := by
  by_cases! ex : ∃ e b, (ports v)[j]? = some (.inr e, b)
  · obtain ⟨e, b, he⟩ := ex; exact .inr ⟨e, b, he, h.edge v hv j e b he⟩
  · exact .inl (h.idle v hv j ex)

end GaussianFoundations.Seed.Division
end

-- PlanarCrossing/Division/Pieces.lean
section
open Finset Classical

namespace GaussianFoundations.Seed.Division

lemma fld_succ (w y i : ℕ) : fld w y (i + 1) = fld w (y / 2 ^ w) i := by
  rw [fld, fld, Nat.div_div_eq_div_mul, ← pow_add, mul_add_one, add_comm]

lemma fld_ext {w n x y : ℕ} (hx : x < 2 ^ (w * n)) (hy : y < 2 ^ (w * n)) (h : ∀ i < n, fld w x i = fld w y i) : x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    rw [mul_add_one, add_comm, pow_add] at hx hy
    refine Nat.ext_div_mod (n := 2 ^ w) (ih (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy) fun i hi => ?_) ?_
    · simpa only [fld_succ] using h (i + 1) (by omega)
    · simpa [fld] using h 0 (by omega)

lemma exists_fld (w n : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i < 2 ^ w) : ∃ y < 2 ^ (w * n), ∀ i < n, fld w y i = f i := by
  induction n generalizing f with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, e⟩ := ih (f <| · + 1) fun _ => h _
    refine ⟨f 0 + y * 2 ^ w, by rw [mul_add_one, pow_add]; nlinarith [h 0], ?_⟩
    rintro (_ | i) hi
    · simp [fld, Nat.mod_eq_of_lt (h 0)]
    · rw [fld_succ, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (h 0), zero_add, e i (by omega)]

variable {L E : Type} {ports : ℕ → List (Port (L ⊕ E))} {ls : List L} {γ : ℕ} {p : Par} {Γ : Cubic}
variable {r : ℕ → ℕ → ℕ} {f f' : ℕ → ℕ}

variable (p Γ) in
structure Labels (f : ℕ → ℕ) : Prop where
  lt : ∀ v ∈ Γ.G, f v < 2 ^ (p.hb * 5)
  vert : ∀ v ∈ Γ.G, p.vert (f v) = v
  nb : ∀ v ∈ Γ.G, ∀ j < 3, fld p.hb (f v) j = fld p.hb (f (Γ.n v j)) 3

lemma Labels.ext (h : Labels p Γ f) (h' : Labels p Γ f') (e : ∀ v ∈ Γ.G, ∀ t ≤ p.s, p.own (f v) t = p.own (f' v) t) :
    ∀ v ∈ Γ.G, f v = f' v := by
  have key (v) (hv : v ∈ Γ.G) : fld p.hb (f v) 3 = fld p.hb (f' v) 3 :=
    fld_ext (w := p.d) (n := p.s + 1) (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
      fun t ht => e v hv t (by omega)
  refine fun v hv => fld_ext (h.lt v hv) (h'.lt v hv) fun j hj => ?_
  obtain hj | rfl | rfl : j < 3 ∨ j = 3 ∨ j = 4 := by omega
  · rw [h.nb v hv j hj, h'.nb v hv j hj, key _ (Γ.mem v hv j hj)]
  · exact key v hv
  · exact (h.vert v hv).trans (h'.vert v hv).symm

lemma exists_labels (hG : ∀ v ∈ Γ.G, v < 2 ^ p.a) (hr : ∀ v ∈ Γ.G, ∀ t, r v t < 2 ^ p.d) :
    ∃ f, Labels p Γ f ∧ ∀ v ∈ Γ.G, ∀ t ≤ p.s, p.own (f v) t = r v t := by
  choose! H H1 H2 using fun v hv => exists_fld p.d (p.s + 1) (r v) (hr v hv)
  have le : 2 ^ p.a ≤ 2 ^ p.hb := Nat.pow_le_pow_right two_pos (by simp only [Par.hb, Par.d]; nlinarith)
  choose! f f1 f2 using fun v (hv : v ∈ Γ.G) =>
    exists_fld p.hb 5 (fun j => if j < 3 then H (Γ.n v j) else if j = 3 then H v else v) fun j => by
      split_ifs with hj
      exacts [H1 _ (Γ.mem v hv j hj), H1 v hv, (hG v hv).trans_le le]
  refine ⟨f, ⟨f1, fun v hv => f2 v hv 4 (by omega), fun v hv j hj => ?_⟩, fun v hv t ht => ?_⟩
  · simp [f2 v hv j (by omega), f2 _ (Γ.mem v hv j hj) 3, hj]
  · simp [Par.own, Par.nb, f2 v hv 3, H2 v hv t (by omega)]

lemma Labels.step_iff (h : Labels p Γ f) (hr : ∀ v ∈ Γ.G, ∀ t ≤ p.s, p.own (f v) t = r v t) {X : Finset ℕ}
    (hX : X ⊆ Γ.G.image f) {t v : ℕ} (ht : t < p.s) (hv : v ∈ Γ.G) (hx : f v ∈ X)
    (all : ∀ u ∈ Γ.G, r u t % 2 ^ p.a = r v t % 2 ^ p.a → f u ∈ X) :
    Step (2 ^ p.k) (2 ^ p.a) X p.own p.nb t (f v) ↔ Step (2 ^ p.k) (2 ^ p.a) Γ.G r (fun v j => r (Γ.n v j)) t v := by
  conv_rhs => rw [← h.vert v hv]
  have ind {P : ℕ → Prop} (hP : ∀ v ∈ Γ.G, P (f v)) : ∀ y ∈ X, P y := fun y hy => forall_mem_image.2 hP y (hX hy)
  refine step_congr p.vert (ind fun u hu => ind fun w hw e => ?_) (ind fun u hu => by rwa [h.vert u hu])
    (ind fun u hu s hs => by rw [h.vert u hu, hr u hu s (by omega)]) (ind fun u hu j hj s hs => ?_) hx
    fun u hu e => ⟨f u, all u hu (by rwa [h.vert v hv] at e), h.vert u hu⟩
  · rw [h.vert u hu, h.vert w hw] at e; rw [e]
  · rw [h.vert u hu, Par.nb, h.nb u hu j hj]; exact hr _ (Γ.mem u hu j hj) s (by omega)

variable (p Γ r f) in
def pieces : Finset (Finset ℕ) := (Γ.G.image (r · p.s)).image fun A => image f {v ∈ Γ.G | r v p.s = A}

lemma Labels.inj (h : Labels p Γ f) : Set.InjOn f Γ.G := Set.LeftInvOn.injOn (f₁' := p.vert) h.vert

lemma Labels.mem (h : Labels p Γ f) {v A : ℕ} (hv : v ∈ Γ.G) : f v ∈ image f {v ∈ Γ.G | r v p.s = A} ↔ r v p.s = A := by
  simp only [mem_image, mem_filter]
  exact ⟨fun ⟨u, hu, e⟩ => h.inj hu.1 hv e ▸ hu.2, fun e => ⟨v, ⟨hv, e⟩, rfl⟩⟩

lemma Labels.sum_pieces {M : Type} [AddCommMonoid M] (h : Labels p Γ f) (F : Finset ℕ → M) :
    ∑ X ∈ pieces p Γ r f, F X = ∑ A ∈ Γ.G.image (r · p.s), F (image f {v ∈ Γ.G | r v p.s = A}) := by
  refine sum_image fun A hA B _ e => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
  exact (h.mem hv).1 ((Finset.ext_iff.1 e _).1 ((h.mem hv).2 rfl))

lemma Labels.val (h : Labels p Γ f) (A : ℕ) :
    (image f {v ∈ Γ.G | r v p.s = A}).val = (Γ.G.filter (r · p.s = A)).val.map f :=
  image_val_of_injOn (h.inj.mono (filter_subset _ _))

lemma Labels.bind_pieces (h : Labels p Γ f) : (pieces p Γ r f).val.bind Finset.val = Γ.G.val.map f := by
  have (S : Finset ℕ) : S.val.map f = ∑ v ∈ S, {f v} := (Multiset.bind_singleton _ f).symm
  refine (h.sum_pieces Finset.val).trans ?_
  simp only [h.val, this]
  exact sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem (r · p.s) hv) _

lemma Labels.passes (h : Labels p Γ f) (hw : IsEdgeNumberingWire ports Γ.G Γ.n) (ht : Γ.IsTrue p γ r)
    (hr : ∀ v ∈ Γ.G, ∀ t ≤ p.s, p.own (f v) t = r v t) : ∀ X ∈ pieces p Γ r f, p.Passes ports X := by
  refine forall_mem_image.2 (forall_mem_image.2 fun u hu => ?_)
  have ind {P : ℕ → Prop} (hP : ∀ v ∈ Γ.G, r v p.s = r u p.s → P (f v)) :
      ∀ y ∈ image f {v ∈ Γ.G | r v p.s = r u p.s}, P y :=
    forall_mem_image.2 fun v hv => hP v (mem_filter.1 hv).1 (mem_filter.1 hv).2
  refine ⟨⟨f u, (h.mem hu).2 rfl⟩, ind fun v hv _ => h.lt v hv, ind fun v hv _ j hj no => ?_, ind fun v hv _ => ?_,
    ind fun v hv e t lt => ?_, ind fun v hv e t le => ?_, ind fun v hv _ => hr v hv _ le_rfl ▸ ht.last v hv,
    ind fun v hv e => ind fun w hw e' => by rw [hr v hv _ le_rfl, hr w hw _ le_rfl, e, e']⟩
  · rw [h.vert v hv] at no; rw [h.nb v hv j hj, hw.idle v hv j no]
  · rw [hr v hv 0 (Nat.zero_le _), ht.first v hv, h.vert v hv]
  · refine (h.step_iff hr (image_subset_image (filter_subset _ _)) lt hv ((h.mem hv).2 e)
      fun w hw e' => (h.mem hw).2 ?_).2 (ht.steps t lt v hv)
    rw [← (ht.inside w hw t lt.le).2, e', (ht.inside v hv t lt.le).2, e]
  · obtain ⟨m, e'⟩ := ht.inside v hv t le
    exact ⟨_, (h.mem m).2 (e'.trans e), by rw [h.vert _ m, hr v hv t le]⟩

theorem Labels.only (h : Labels p Γ f) (hs : OnSurface ports Γ.G ls γ) (hw : IsEdgeNumberingWire ports Γ.G Γ.n) (ht : Γ.Solves p r)
    (hr : ∀ v ∈ Γ.G, ∀ t ≤ p.s, p.own (f v) t = r v t) {H : Multiset (Finset ℕ)} (pass : ∀ X ∈ H, p.Passes ports X)
    (cover : (H.bind Finset.val).map p.vert = Γ.G.val)
    (paired : Paired (outerVertex ls ::ₘ (H.bind Finset.val).map (p.labelledPorts ports))) : H = (pieces p Γ r f).val := by
  have nd : ((H.bind Finset.val).map p.vert).Nodup := cover ▸ Γ.G.nodup
  have inY {X y} (hX : X ∈ H) (hy : y ∈ X) : y ∈ H.bind Finset.val := Multiset.mem_bind.2 ⟨X, hX, hy⟩
  have inG {y} (hy : y ∈ H.bind Finset.val) : p.vert y ∈ Γ.G := by
    rw [mem_def, ← cover]; exact Multiset.mem_map_of_mem _ hy
  have disj {X X' y} (hX : X ∈ H) (hX' : X' ∈ H.erase X) (hy : y ∈ X) : y ∉ X' := fun hy' => by
    have := nd.of_map _
    rw [← Multiset.cons_erase hX, Multiset.cons_bind, Multiset.nodup_add] at this
    exact Multiset.disjoint_left.1 this.2.2 hy (Multiset.mem_bind.2 ⟨X', hX', hy'⟩)
  have (v) (hv : v ∈ Γ.G) : ∃ y ∈ H.bind Finset.val, p.vert y = v := by rwa [← Multiset.mem_map, cover]
  choose! f' f1 f2 using this
  have inv {y} (hy : y ∈ H.bind Finset.val) : f' (p.vert y) = y :=
    Multiset.inj_on_of_nodup_map nd _ (f1 _ (inG hy)) _ hy (f2 _ (inG hy))
  have inX (v) (hv : v ∈ Γ.G) : ∃ X ∈ H, f' v ∈ X := Multiset.mem_bind.1 (f1 v hv)
  choose! P P1 P2 using inX
  have ps (v hv) := pass _ (P1 v hv)
  have lab : Labels p Γ f' := by
    refine ⟨fun v hv => (ps v hv).lt _ (P2 v hv), f2, fun v hv j hj => ?_⟩
    by_cases! ex : ∀ e b, (ports v)[j]? ≠ some (.inr e, b)
    · rw [hw.idle v hv j ex]; exact (ps v hv).idle _ (P2 v hv) j hj (by rwa [f2 v hv])
    obtain ⟨e, b, he⟩ := ex
    have : (p.labelledPorts ports (f' v))[j]? = _ := List.getElem?_mapIdx ..
    rw [f2 v hv, he] at this
    obtain ⟨_, m, hd⟩ := mem_allPorts.1 (edge_mem paired
      (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ (f1 v hv), List.mem_of_getElem? this⟩))
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨i, hi, eq⟩ := List.mem_mapIdx.1 hd
    have m := List.getElem_mem hi
    generalize (ports (p.vert y))[i] = d at m eq
    obtain ⟨_ | e', b'⟩ := d
    · simp at eq
    simp only [Sum.map_inr, Prod.mk.injEq, Sum.inr.injEq] at eq
    obtain ⟨⟨rfl, eq⟩, rfl⟩ := eq
    rw [hs.owner (Γ.mem v hv j hj) (inG hy) (hw.edge v hv j _ _ he) m, inv hy]
    cases b <;> simp at eq <;> omega
  have all {X v t} (hX : X ∈ H) (hv : f' v ∈ X) (le : t ≤ p.s) (u) (hu : u ∈ Γ.G)
      (e : p.own (f' u) t % 2 ^ p.a = p.own (f' v) t % 2 ^ p.a) : f' u ∈ X := by
    obtain ⟨y, hy, e1⟩ := (pass X hX).inside _ hv t le
    obtain ⟨y', hy', e2⟩ := (ps u hu).inside _ (P2 u hu) t le
    obtain rfl : y' = y := by rw [← inv (inY (P1 u hu) hy'), e2, e, ← e1, inv (inY hX hy)]
    obtain rfl : P u = X := by_contra fun ne => disj hX ((Multiset.mem_erase_of_ne ne).2 (P1 u hu)) hy hy'
    exact P2 u hu
  have sub {X} (hX : X ∈ H) : X ⊆ Γ.G.image f' := fun y hy => mem_image.2 ⟨_, inG (inY hX hy), inv (inY hX hy)⟩
  have sol : Γ.Solves p fun v => p.own (f' v) :=
    ⟨fun v hv => ((ps v hv).first _ (P2 v hv)).trans (f2 v hv), fun t lt v hv =>
      (lab.step_iff (fun _ _ _ _ => rfl) (sub (P1 v hv)) lt hv (P2 v hv) (all (P1 v hv) (P2 v hv) lt.le)).1
        ((ps v hv).step _ (P2 v hv) t lt), fun v hv => (ps v hv).last _ (P2 v hv)⟩
  have eq := lab.ext h fun v hv t le => (sol.unique ht v hv t le).trans (hr v hv t le).symm
  have rs (v) (hv : v ∈ Γ.G) : p.own (f' v) p.s = r v p.s := sol.unique ht v hv _ le_rfl
  have key {X v} (hX : X ∈ H) (hv : v ∈ Γ.G) (m : f' v ∈ X) : image f {u ∈ Γ.G | r u p.s = r v p.s} = X := by
    refine subset_antisymm (image_subset_iff.2 fun u hu => ?_) fun y hy => ?_
    · obtain ⟨hu, e⟩ := mem_filter.1 hu
      exact eq u hu ▸ all hX m le_rfl u hu (by rw [rs u hu, rs v hv, e])
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 (sub hX hy)
      rw [eq u hu, h.mem hu, ← rs u hu, ← rs v hv, (pass X hX).one _ m _ hy]
  refine (Multiset.Nodup.ext (Multiset.nodup_iff_ne_cons_cons.2 fun X H' e => ?_) (Finset.nodup _)).2 fun X => ⟨fun hX => ?_, ?_⟩
  · have hX : X ∈ H := by simp [e]
    obtain ⟨y, hy⟩ := (pass X hX).nonempty
    exact disj hX (by simp [e]) hy hy
  · obtain ⟨y, hy⟩ := (pass X hX).nonempty
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (sub hX hy)
    exact mem_image.2 ⟨_, mem_image_of_mem _ hv, key hX hv hy⟩
  · intro hX
    obtain ⟨_, hA, rfl⟩ := mem_image.1 hX
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
    rw [key (P1 v hv) hv (P2 v hv)]; exact P1 v hv

end GaussianFoundations.Seed.Division
end

-- PlanarCrossing/RibbonCutting/Codes.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division

variable {W Q a b : ℕ}

lemma fld_lt (W a i : ℕ) : fld W a i < 2 ^ W := Nat.mod_lt _ (by positivity)

lemma fld_zero (W a : ℕ) : fld W a 0 = a % 2 ^ W := by simp [fld]

lemma fld_succ (W a i : ℕ) : fld W a (i + 1) = fld W (a / 2 ^ W) i := by
  rw [fld, fld, Nat.div_div_eq_div_mul, mul_add_one, pow_add, mul_comm]

lemma fld_ext (ha : a < 2 ^ (W * Q)) (hb : b < 2 ^ (W * Q)) (h : ∀ i < Q, fld W a i = fld W b i) : a = b := by
  induction Q generalizing a b with
  | zero => simp_all
  | succ Q ih =>
    rw [mul_add_one, pow_add, ← Nat.div_lt_iff_lt_mul (by positivity)] at ha hb
    exact Nat.ext_div_mod (ih ha hb fun i hi => by simpa only [fld_succ] using h (i + 1) (by omega))
      (by simpa only [fld_zero] using h 0 (by omega))

lemma exists_fld (Q : ℕ) (f : ℕ → ℕ) (h : ∀ i < Q, f i < 2 ^ W) : ∃ a < 2 ^ (W * Q), ∀ i < Q, fld W a i = f i := by
  induction Q generalizing f with
  | zero => simp
  | succ Q ih =>
    obtain ⟨a, ha, e⟩ := ih (fun i => f (i + 1)) fun i hi => h _ (by omega)
    have h0 := h 0 (by omega)
    refine ⟨f 0 + 2 ^ W * a, by rw [mul_add_one, pow_add]; nlinarith, ?_⟩
    rintro (_ | i) hi
    · simp [fld_zero, Nat.mod_eq_of_lt h0]
    · rw [fld_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add, e i (by omega)]

def IsCode (W Q a : ℕ) : Prop :=
  a < 2 ^ (W * (Q + 1)) ∧ fld W a 0 ≤ Q ∧
    (∀ i < Q, ∀ j < Q, j < i → i < fld W a 0 → fld W a (j + 1) < fld W a (i + 1)) ∧
    ∀ i < Q, fld W a 0 ≤ i → fld W a (i + 1) = 0

def members (W a : ℕ) : List ℕ := (List.range (fld W a 0)).map fun i => fld W a (i + 1)

def decode (W Q a : ℕ) : Finset ℕ := if IsCode W Q a then (members W a).toFinset else ∅

lemma IsCode.sorted (h : IsCode W Q a) : (members W a).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h.2.1
  simp [members] at hj ⊢
  exact h.2.2.1 j (by omega) i (by omega) hij hj

lemma IsCode.val (h : IsCode W Q a) : (decode W Q a).val = members W a := by
  rw [decode, ite_eq_left h, List.toFinset_val, List.Nodup.dedup (h.sorted.imp ne_of_lt)]

lemma IsCode.inj (ha : IsCode W Q a) (hb : IsCode W Q b) (h : decode W Q a = decode W Q b) : a = b := by
  have e : members W a = members W b := ha.sorted.eq_of_mem_iff hb.sorted fun x => by
    simpa [decode, ha, hb] using Finset.ext_iff.1 h x
  have e0 : fld W a 0 = fld W b 0 := by simpa [members] using congrArg List.length e
  refine fld_ext ha.1 hb.1 ?_
  rintro (_ | i) hi
  · exact e0
  by_cases c : i < fld W b 0
  · simp only [members, e0, List.map_inj_left, List.mem_range] at e; exact e i c
  · rw [ha.2.2.2 i (by omega) (by omega), hb.2.2.2 i (by omega) (by omega)]

lemma exists_code (hQ : Q < 2 ^ W) {X : Finset ℕ} (hX : X.card ≤ Q) (h : ∀ x ∈ X, x < 2 ^ W) :
    ∃ a, IsCode W Q a ∧ decode W Q a = X := by
  obtain ⟨l, hl, rfl⟩ : ∃ l : List ℕ, l.Pairwise (· < ·) ∧ l.toFinset = X :=
    ⟨X.sort, X.sortedLT_sort.pairwise, by simp⟩
  rw [List.toFinset_card_of_nodup (hl.imp ne_of_lt)] at hX
  obtain ⟨a, ha, e⟩ := exists_fld (W := W) (Q + 1) (fun i => (l.length :: l).getD i 0) (by
    rintro (_ | i) -
    · exact hX.trans_lt hQ
    by_cases c : i < l.length
    · simpa [c] using h l[i] (by simp)
    · simp [c])
  have e0 : fld W a 0 = l.length := e 0 (by omega)
  have e1 (i) (hi : i < l.length) : fld W a (i + 1) = l[i] := by simpa [hi] using e (i + 1) (by omega)
  have : IsCode W Q a := by
    refine ⟨ha, e0 ▸ hX, fun i _ j _ hj hi => ?_, fun i hi c => ?_⟩
    · rw [e1 i (by omega), e1 j (by omega)]; exact List.pairwise_iff_getElem.1 hl _ _ _ _ hj
    · rw [e0] at c; simpa [c] using e (i + 1) (by omega)
  refine ⟨a, this, ?_⟩
  rw [decode, ite_eq_left this]
  congr 1
  exact List.ext_getElem (by simp [members, e0]) fun i _ hi => by simp [members, e1 i hi]

lemma mem_decode {x : ℕ} : x ∈ decode W Q a ↔ ∃ i < Q, (IsCode W Q a ∧ i < fld W a 0) ∧ fld W a (i + 1) = x := by
  by_cases h : IsCode W Q a <;> simp [decode, h, members]
  exact exists_congr fun i => (and_iff_right_of_imp fun c => c.1.trans_le h.2.1).symm

lemma sum_decode (f : ℕ → ℕ) :
    ∑ x ∈ decode W Q a, f x = ∑ i ∈ range Q, if IsCode W Q a ∧ i < fld W a 0 then f (fld W a (i + 1)) else 0 := by
  by_cases h : IsCode W Q a
  · rw [← sum_filter, sum_eq_multiset_sum, h.val, show (range Q).filter _ = range (fld W a 0) by
      have := h.2.1; ext; simp [h]; omega]
    simp only [members, Multiset.map_coe, List.map_map]; rfl
  · simp [decode, h]

lemma forall_decode (P : ℕ → Prop) :
    (∀ x ∈ decode W Q a, P x) ↔ ∀ i < Q, IsCode W Q a ∧ i < fld W a 0 → P (fld W a (i + 1)) := by
  simp only [mem_decode]; grind

lemma exists_decode (P : ℕ → Prop) :
    (∃ x ∈ decode W Q a, P x) ↔ ∃ i < Q, (IsCode W Q a ∧ i < fld W a 0) ∧ P (fld W a (i + 1)) := by
  simp only [mem_decode]
  exact ⟨fun ⟨_, ⟨i, a, b, e⟩, c⟩ => ⟨i, a, b, e ▸ c⟩, fun ⟨i, a, b, c⟩ => ⟨_, ⟨i, a, b, rfl⟩, c⟩⟩

end GaussianFoundations.Seed.Narrow
end
end

