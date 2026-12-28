import Conjectures.Erdos.P1020.Found2

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Checker.Tables
section
open Finset
noncomputable section
namespace Checker
namespace Env
variable {α : Type} {d : α}
theorem get_nil (p : Path) : (nil : Env α).get d p = d := by
  induction p with
  | e => rfl
  | w p ih | x p ih | y p ih | z p ih => exact ih
theorem get_set (p : Path) (t : α) : ∀ E : Env α, (E.set p t).get d p = t := by
  induction p with
  | e => intro E; rfl
  | w p ih | x p ih | y p ih | z p ih => intro E; cases E <;> exact ih _
theorem get_set_ne {p q : Path} (t : α) (hq : q ≠ p) : ∀ {E : Env α}, E.get d p ≠ d →
    (E.set p t).get d q = E.get d q := by
  induction p generalizing q with
  | e =>
    intro E h
    cases E with
    | nil => exact absurd rfl h
    | leaf s =>
      cases q with
      | e => exact absurd rfl hq
      | w q | x q | y q | z q => exact (get_nil q).trans (get_nil q).symm
    | node _ _ _ _ => exact absurd rfl h
  | w p ih | x p ih | y p ih | z p ih =>
    intro E h
    cases E with
    | nil => exact absurd (get_nil p) h
    | leaf s => exact absurd (get_nil p) h
    | node _ _ _ _ =>
      cases q with
      | e => rfl
      | w q | x q | y q | z q => first | rfl | exact ih (fun e => hq (by rw [e])) h
theorem get_set_used {p q : Path} (t : α) : ∀ {E : Env α}, p.vacant E = true → q.used E = true →
    (E.set p t).get d q = E.get d q ∧ q.used (E.set p t) = true := by
  induction p generalizing q with
  | e =>
    intro E h h'
    cases E with
    | nil => cases q <;> cases h'
    | leaf _ => cases h
    | node _ _ _ _ => cases h
  | w p ih | x p ih | y p ih | z p ih =>
    intro E h h'
    cases E with
    | nil => cases q <;> cases h'
    | leaf _ => cases h
    | node _ _ _ _ =>
      cases q with
      | e => cases h'
      | w q | x q | y q | z q => first | exact ⟨rfl, h'⟩ | exact ih h h'
theorem used_set (p : Path) (t : α) : ∀ E : Env α, p.used (E.set p t) = true := by
  induction p with
  | e => intro E; rfl
  | w p ih | x p ih | y p ih | z p ih => intro E; cases E <;> exact ih _
abbrev Like {β : Type} (A : Env α) (E : Env β) : Prop := Rel (fun _ _ => True) A E
theorem Like.vacant {β : Type} {p : Path} : ∀ {A : Env α} {E : Env β}, Like A E → p.vacant A = p.vacant E := by
  induction p with
  | e => intro A E h; cases h <;> rfl
  | w p ih | x p ih | y p ih | z p ih => intro A E h; cases h <;> first | rfl | (apply ih; assumption)
theorem Like.used {β : Type} {p : Path} : ∀ {A : Env α} {E : Env β}, Like A E → p.used A = p.used E := by
  induction p with
  | e => intro A E h; cases h <;> rfl
  | w p ih | x p ih | y p ih | z p ih => intro A E h; cases h <;> first | rfl | (apply ih; assumption)
end Env
theorem Env.get_set_cases {p q : Path} {α : Type} {d : α} (t : α) : ∀ {E : Env α},
    (q = p ∧ (E.set p t).get d q = t) ∨ (E.set p t).get d q = E.get d q ∨ (E.set p t).get d q = d := by
  induction p generalizing q with
  | e =>
    intro E
    cases q with
    | e => exact .inl ⟨rfl, rfl⟩
    | w q | x q | y q | z q => exact .inr (.inr (Env.get_nil q))
  | w p ih | x p ih | y p ih | z p ih =>
    intro E
    cases E <;> cases q with
    | e => exact .inr (.inr rfl)
    | w q | x q | y q | z q => first
      | exact .inr (.inr (Env.get_nil q))
      | exact .inr (.inl rfl)
      | exact ih.imp (fun h => ⟨congrArg _ h.1, h.2⟩) id
theorem Ex.reads_value {α : Type} {A : Env α} {E F : Env ℝ}
    (h : ∀ q : Path, q.used A = true → F.get 0 q = E.get 0 q)
    {T : Ex} (hT : T.reads A = true) : T.value F = T.value E := by
  induction T with
  | ref p => exact h p hT
  | const g n d => rfl
  | add a b iha ihb | mul a b iha ihb =>
    simp only [reads, Bool.and_eq_true] at hT
    rw [value, value, iha hT.1, ihb hT.2]
  | smul g k a ih => rw [value, value, ih hT]
  | inv a ih => rw [value, value, ih hT]
theorem Ex.beq_hole {T : Ex} (h : T.beq hole = false) : T ≠ hole := by
  rintro rfl
  exact absurd h (by decide)
theorem book_spec {α : Type} {k : Env Ex → Option α} {out : α} : ∀ {L : Lines} {A : Env Ex} {E : Env ℝ},
    book k L A = some out → Env.Like A E → ∃ B, k B = some out ∧
      (∀ q : Path, q.used A = true → (runValue L E).get 0 q = E.get 0 q) ∧
      ∀ q T, B.get hole q = T → T ≠ hole → A.get hole q = T ∨ (runValue L E).get 0 q = T.value (runValue L E) := by
  intro L
  induction L with
  | nil => intro A E h _; exact ⟨A, h, fun _ _ => rfl, fun q T e _ => .inl e⟩
  | cons c L ih =>
    obtain ⟨p, T⟩ := c
    intro A E h hA
    rw [book] at h
    rcases hc : T.reads A && p.vacant A with _ | _
    · rw [hc, sel_false] at h; cases h
    rw [hc, sel_true] at h
    rw [Bool.and_eq_true] at hc
    have hv : p.vacant E = true := hA.vacant ▸ hc.2
    have hs : Env.Like (A.set p T) (E.set p (T.value E)) := hA.set trivial p
    obtain ⟨B, hk, h₁, h₂⟩ := ih h hs
    have keep : ∀ q : Path, q.used A = true → (runValue ((p, T) :: L) E).get 0 q = E.get 0 q := by
      intro q hq
      have hq' : q.used E = true := hA.used ▸ hq
      have := Env.get_set_used (d := (0 : ℝ)) (T.value E) hv hq'
      exact (h₁ q (hs.used ▸ this.2)).trans this.1
    refine ⟨B, hk, keep, fun q T' e hT' => ?_⟩
    rcases h₂ q T' e hT' with h | h
    · rcases Env.get_set_cases (d := hole) (q := q) (p := p) T (E := A) with g | g | g
      · right
        obtain ⟨rfl, g⟩ := g
        rw [← h, g]
        change (runValue L _).get 0 q = T.value _
        rw [h₁ q (Env.used_set q T A), Env.get_set, Ex.reads_value keep hc.1]
      · exact .inl (g ▸ h)
      · exact absurd (g ▸ h).symm hT'
    · exact .inr h
theorem seats_spec {α : Type} {k : Env Ex → Option α} {out : α} :
    ∀ {ps : List Path} {l : List ℝ} {A : Env Ex} {E : Env ℝ},
    ps.length = l.length → seats k ps A = some out → Env.Like A E → (∀ q, A.get hole q = hole) →
      ∃ A', k A' = some out ∧ Env.Like A' ((ps.zip l).foldl (fun E d => E.set d.1 d.2) E) ∧
      (∀ q, A'.get hole q = hole) ∧
      (∀ q : Path, q.used A = true → q.used A' = true ∧
        ((ps.zip l).foldl (fun E d => E.set d.1 d.2) E).get 0 q = E.get 0 q) ∧
      ∀ c ∈ ps.zip l, c.1.used A' = true ∧ ((ps.zip l).foldl (fun E d => E.set d.1 d.2) E).get 0 c.1 = c.2 := by
  intro ps
  induction ps with
  | nil => intro l A E _ h hA hh; exact ⟨A, h, hA, hh, fun q hq => ⟨hq, rfl⟩, fun c hc => by cases hc⟩
  | cons p ps ih =>
    intro l A E hl h hA hh
    cases l with
    | nil => cases hl
    | cons t l =>
      rw [seats] at h
      rcases hc : p.vacant A with _ | _
      · rw [hc, sel_false] at h; cases h
      rw [hc, sel_true] at h
      have hs : Env.Like (A.set p hole) (E.set p t) := hA.set trivial p
      obtain ⟨A', k', like, hh', h₁, h₂⟩ := ih (by simpa using hl) h hs fun q => by
        rcases Env.get_set_cases (d := hole) (q := q) (p := p) hole (E := A) with g | g | g
        · exact g.2
        · exact g.trans (hh q)
        · exact g
      refine ⟨A', k', like, hh', fun q hq => ?_, fun c hc' => ?_⟩
      · have hq' : q.used E = true := hA.used ▸ hq
        have := Env.get_set_used (d := (0 : ℝ)) t (hA.vacant ▸ hc) hq'
        have g := h₁ q (hs.used ▸ this.2)
        exact ⟨g.1, g.2.trans this.1⟩
      · rcases List.mem_cons.1 hc' with rfl | hc'
        · have g := h₁ p (Env.used_set p hole A)
          exact ⟨g.1, g.2.trans (Env.get_set p t E)⟩
        · exact h₂ c hc'
section
variable {v : Env ℝ} {μ : ℕ → ℝ}
def left (v : Env ℝ) (μ : ℕ → ℝ) (E : Env Places) (z : Path) : ℝ := Places.value v μ (E.get [] z)
theorem pick_spec {m : List ℕ} {c z : Path} {E E' : Env Places} (h : pick m c z E = some E') (z' : Path) :
    left v μ E z' = left v μ E' z' + (if z = z' then 1 else 0) * (v.get 0 c * mono μ m) := by
  rw [pick] at h
  split at h
  · cases h
  rename_i m' c' l hE
  split at h
  · rename_i hm
    rcases hc : c.beq c' with _ | _
    · rw [hc, sel_false] at h; cases h
    rw [hc, sel_true] at h
    cases h
    by_cases hz : z = z'
    · subst hz
      rw [left, left, Env.get_set, hE, Places.value_cons, order_one hm, Path.beq_eq hc]
      simp only [ite_true]; ring
    · rw [ite_eq_right hz, zero_mul, add_zero, left, left,
        Env.get_set_ne l (fun e => hz e.symm) (by rw [hE]; simp)]
  · cases h
theorem pickAll_spec {α : Type} {m : List ℕ} {c : Path} {k : Env Places → Option α} {out : α} :
    ∀ {zs : List Path} {E : Env Places}, pickAll m c k zs E = some out → ∃ E', k E' = some out ∧
      ∀ z, left v μ E z = left v μ E' z + (zs.count z : ℝ) * (v.get 0 c * mono μ m) := by
  intro zs
  induction zs with
  | nil => intro E h; exact ⟨E, h, fun z => by simp⟩
  | cons z₀ zs ih =>
    intro E h
    rw [pickAll] at h
    split at h
    · cases h
    rename_i E₁ h₁
    obtain ⟨E', hk, h'⟩ := ih h
    refine ⟨E', hk, fun z => ?_⟩
    rw [pick_spec h₁ z, h' z, List.count_cons]
    simp only [beq_iff_eq]
    push_cast
    ring
theorem pickTerms_spec {α : Type} {m : List ℕ} {k : Env Places → Option α} {out : α} :
    ∀ {l : List (Path × List Path)} {E : Env Places}, pickTerms m k l E = some out →
      ∃ E', k E' = some out ∧ ∀ z, left v μ E z = left v μ E' z + mono μ m * Terms.entry v z l := by
  intro l
  induction l with
  | nil => intro E h; exact ⟨E, h, fun z => by simp [Terms.entry]⟩
  | cons t l ih =>
    obtain ⟨c, zs⟩ := t
    intro E h
    rw [pickTerms] at h
    obtain ⟨E₁, h₁, e₁⟩ := pickAll_spec (v := v) (μ := μ) h
    obtain ⟨E', h', e'⟩ := ih h₁
    refine ⟨E', h', fun z => ?_⟩
    rw [e₁ z, e' z]
    simp only [Terms.entry, List.map_cons, List.sum_cons]
    ring
theorem pickMons_spec {α : Type} {k : Env Places → Option α} {out : α} :
    ∀ {ms : List (List ℕ)} {l : List (List (Path × List Path))} {E : Env Places},
      pickMons k ms l E = some out → ∃ E', k E' = some out ∧ ∀ z, left v μ E z = left v μ E' z +
        ∑ i ∈ range l.length, mono μ (ms.getD i []) * Terms.entry v z (l.getD i []) := by
  intro ms
  induction ms with
  | nil =>
    intro l E h
    cases l with
    | nil => exact ⟨E, h, fun z => by simp⟩
    | cons _ _ => cases h
  | cons m ms ih =>
    intro l E h
    cases l with
    | nil => cases h
    | cons t l =>
      obtain ⟨E₁, h₁, e₁⟩ := pickTerms_spec (v := v) (μ := μ) (show pickTerms m _ t E = _ from h)
      obtain ⟨E', h', e'⟩ := ih h₁
      refine ⟨E', h', fun z => ?_⟩
      rw [e₁ z, e' z, List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring
theorem Env.bare_spec : ∀ {E : Env Places}, E.bare = true → ∀ z, left v μ E z = 0 := by
  have hn : ∀ z, left v μ .nil z = 0 := fun z => by
    rw [left, Env.get_nil]; rfl
  intro E
  induction E with
  | nil => intro _ z; exact hn z
  | leaf l =>
    intro h z
    cases l with
    | nil => cases z <;> first | rfl | exact hn _
    | cons _ _ => cases h
  | node w x y z hw hx hy hz =>
    intro h p
    simp only [bare, Bool.and_eq_true] at h
    cases p with
    | e => rfl
    | w p => exact hw h.1 p
    | x p => exact hx h.2.1 p
    | y p => exact hy h.2.2.1 p
    | z p => exact hz h.2.2.2 p
end
theorem Shape.plant_spec {α : Type} {d : α} (s : Shape) : ∀ {β : Type} {l : List α}
    {k : Env α → List α → β}, s.paths.length ≤ l.length → ∃ E, s.plant l k = k E (l.drop s.paths.length) ∧
      s.paths.map (E.get d) = l.take s.paths.length := by
  induction s with
  | nil => intro β l k _; exact ⟨.nil, rfl, rfl⟩
  | leaf =>
    intro β l k h
    cases l with
    | nil => cases h
    | cons t l => exact ⟨.leaf t, rfl, rfl⟩
  | node w x y z hw hx hy hz =>
    intro β l k h
    simp only [paths, List.length_append, List.length_map] at h
    obtain ⟨W, e₁, g₁⟩ := hw (l := l) (k := fun W l => x.plant l fun X l => y.plant l fun Y l =>
      z.plant l fun Z l => k (.node W X Y Z) l) (by omega)
    obtain ⟨X, e₂, g₂⟩ := hx (l := l.drop w.paths.length) (k := fun X l => y.plant l fun Y l =>
      z.plant l fun Z l => k (.node W X Y Z) l) (by rw [List.length_drop]; omega)
    obtain ⟨Y, e₃, g₃⟩ := hy (l := (l.drop w.paths.length).drop x.paths.length)
      (k := fun Y l => z.plant l fun Z l => k (.node W X Y Z) l) (by simp only [List.length_drop]; omega)
    obtain ⟨Z, e₄, g₄⟩ := hz (l := ((l.drop w.paths.length).drop x.paths.length).drop y.paths.length)
      (k := fun Z l => k (.node W X Y Z) l) (by simp only [List.length_drop]; omega)
    refine ⟨.node W X Y Z, (e₁.trans e₂).trans ((e₃.trans e₄).trans ?_), ?_⟩
    · simp only [paths, List.length_append, List.length_map, List.drop_drop]
      congr 2; ring
    · simp only [paths, List.map_append, List.map_map, List.length_append, List.length_map]
      rw [List.take_add, List.take_add, List.take_add, ← g₁, ← g₂, ← g₃, ← g₄]
      rfl
namespace Table
variable {κ : Type} {N : Names κ} {rule : κ → Rule κ} {T : Table κ} {S : Sys} {V : κ → ℝ}
def unknown (T : Table κ) (V : κ → ℝ) (i : ℕ) : ℝ := (T.atoms.map V).getD i 0
def moments (T : Table κ) (V : κ → ℝ) (i : ℕ) : ℝ := mono (T.unknown V) (T.names.getD i [])
theorem start_good {v : Env ℝ} (hg : ∀ c ∈ T.given.zip S.ins, V c.1 = v.get 0 c.2) :
    (T.start N S).Good V v (T.unknown V) := by
  have atoms : ∀ (l : List (κ × ℕ)) (D : Dict κ), D.Good V v (T.unknown V) →
      (∀ c ∈ l, V c.1 = T.unknown V c.2) →
      (l.foldl (fun D c => D.add N c.1 [([c.2], .const false 1 1)]) D).Good V v (T.unknown V) := by
    intro l
    induction l with
    | nil => intro D h _; exact h
    | cons c l ih =>
      intro D h hl
      refine ih _ (Dict.good_add h ?_) fun a ha => hl a (List.mem_cons_of_mem _ ha)
      rw [hl c List.mem_cons_self]
      simp [Poly.value, mono, Ex.value]
  have given : ∀ (l : List (κ × Path)) (D : Dict κ), D.Good V v (T.unknown V) →
      (∀ c ∈ l, V c.1 = v.get 0 c.2) →
      (l.foldl (fun D c => D.add N c.1 [([], .ref c.2)]) D).Good V v (T.unknown V) := by
    intro l
    induction l with
    | nil => intro D h _; exact h
    | cons c l ih =>
      intro D h hl
      refine ih _ (Dict.good_add h ?_) fun a ha => hl a (List.mem_cons_of_mem _ ha)
      rw [hl c List.mem_cons_self]
      simp [Poly.value, mono, Ex.value]
  refine given _ _ (atoms _ _ (Dict.good_empty _) fun c hc => ?_) hg
  obtain ⟨k, i⟩ := c
  obtain ⟨h, e⟩ := List.mem_zipIdx' hc
  rw [unknown, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  exact congrArg V e
theorem spec (h : T.check N rule S = true) (hg : T.given.length = S.ins.length)
    (hr : ∀ a ∈ T.rows, V a = (rule a).value V) :
    S.entries (runValue S.prog (storeValue (T.given.map V) S.ins)) (T.moments V) =
      T.entries.map (·.value V) := by
  rw [check, Option.isSome_iff_exists] at h
  obtain ⟨out, h⟩ := h
  obtain ⟨A, h, like, hh, -, hin⟩ := seats_spec (l := T.given.map V) (by simp [hg]) h
    (show Env.Like (.nil : Env Ex) (.nil : Env ℝ) from .nil) fun q => Env.get_nil q
  obtain ⟨B, h, keep, hB⟩ := book_spec h like
  change Env.Like A (storeValue (T.given.map V) S.ins) at like
  generalize hE : storeValue (T.given.map V) S.ins = E at like
  rw [show (S.ins.zip (T.given.map V)).foldl (fun E d => E.set d.1 d.2) .nil = E from hE] at keep hB hin
  generalize hv : runValue S.prog E = v at keep hB
  have hB : Book v B := fun q T hT hT' => by
    rcases hB q _ rfl (by rw [← Ex.beq_eq hT]; exact Ex.beq_hole hT') with h | h
    · exact absurd ((Ex.beq_eq hT).trans (h.symm.trans (hh q))) (Ex.beq_hole hT')
    · rw [h, ← Ex.beq_eq hT]
  have hg' : ∀ c ∈ T.given.zip S.ins, V c.1 = v.get 0 c.2 := by
    intro c hc
    have := hin (c.2, V c.1) (by
      rw [List.zip_map_right, List.mem_map]
      exact ⟨(c.2, c.1), by rw [← List.zip_swap]; exact List.mem_map.2 ⟨c, hc, rfl⟩, rfl⟩)
    rw [keep _ this.1]; exact this.2.symm
  obtain ⟨D, Q, hD, h⟩ := tabulate_spec hB hr (start_good hg') h
  obtain ⟨rs, e, h⟩ := layout_spec hB hD h
  rw [id, finish] at h
  rcases hl : Nat.beq S.shape.paths.length rs.length with _ | _
  · rw [hl, sel_false] at h; cases h
  rw [hl, sel_true] at h
  have hl := Nat.eq_of_beq_eq_true hl
  obtain ⟨E, eE, gE⟩ := Shape.plant_spec (d := []) S.shape (l := rs) (k := fun E _ =>
    pickTerms [] (pickMons (fun E => sel E.bare (some ()) none) T.names (S.mons.map (·.terms))) S.one E) hl.le
  rw [eE] at h
  obtain ⟨E₁, h, e₁⟩ := pickTerms_spec (v := v) (μ := T.unknown V) h
  obtain ⟨E₂, h, e₂⟩ := pickMons_spec (v := v) (μ := T.unknown V) h
  have hb : E₂.bare = true := by
    rcases hb : E₂.bare with _ | _
    · rw [hb, sel_false] at h; cases h
    · rfl
  rw [← e, ← List.take_length (l := rs), ← hl, ← gE, List.map_map, Sys.entries]
  refine List.map_congr_left fun z _ => ?_
  have := e₁ z
  rw [e₂ z, Env.bare_spec hb z, zero_add] at this
  rw [Function.comp, ← left, this]
  rw [show mono (T.unknown V) [] = 1 from rfl, one_mul, add_comm, Sys.entry]
  congr 1
  rw [List.length_map]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  simp [moments, List.getD_eq_getElem?_getD, hi]
end Table
end Checker
end
end

-- Checker.FastSpec
section
noncomputable section
namespace Checker.Fast
variable {α β κ : Type}
theorem sel_and (a b : Bool) : sel a b false = (a && b) := by cases a <;> rfl
theorem sel_eqb (g g' : Bool) : sel g g' (sel g' false true) = eqb g g' := by
  cases g <;> cases g' <;> rfl
theorem put_eq (t : α) (p : Path) : ∀ (k : Env α → Option β) (E : Env α),
    put t k p E = sel (p.vacant E) (k (E.set p t)) none := by
  induction p with
  | e => intro k E; cases E <;> rfl
  | w p ih | x p ih | y p ih | z p ih =>
    intro k E
    cases E with
    | nil => refine (ih _ _).trans ?_; cases p <;> rfl
    | leaf _ => rfl
    | node _ _ _ _ => exact ih _ _
theorem used_eq (p : Path) : ∀ E : Env α, used p E = p.used E := by
  induction p with
  | e => intro E; cases E <;> rfl
  | w p ih | x p ih | y p ih | z p ih => intro E; cases E <;> first | rfl | exact ih _
theorem reads_eq (E : Env α) (T : Ex) : reads E T = T.reads E := by
  induction T with
  | ref p => exact used_eq p E
  | const g n d => rfl
  | add a b iha ihb | mul a b iha ihb =>
    change sel (reads E a) (reads E b) false = _
    rw [iha, ihb, sel_and]; rfl
  | smul g k a ih => exact ih
  | inv a ih => exact ih
theorem book_eq (k : Env Ex → Option α) (L : Lines) : ∀ B, book k L B = Checker.book k L B := by
  induction L with
  | nil => intro B; rfl
  | cons c L ih =>
    obtain ⟨p, T⟩ := c
    intro B
    change sel (reads B T) (put T (book k L) p B) none = _
    rw [put_eq, reads_eq, ih, Checker.book]
    cases T.reads B <;> rfl
theorem samePath_eq (p : Path) : ∀ q, samePath p q = p.beq q := by
  induction p with
  | e => intro q; cases q <;> rfl
  | w p ih | x p ih | y p ih | z p ih => intro q; cases q <;> first | rfl | exact ih _
theorem sameEx_eq (T : Ex) : ∀ T', sameEx T T' = T.beq T' := by
  induction T with
  | ref p => intro T'; cases T' <;> first | rfl | exact samePath_eq _ _
  | const g n d =>
    intro T'
    cases T' <;> try rfl
    rename_i g' n' d'
    change sel (Nat.beq n n') (sel (Nat.beq d d') (sel g g' (sel g' false true)) false) false = _
    rw [sel_eqb, sel_and, sel_and]; rfl
  | add a b iha ihb | mul a b iha ihb =>
    intro T'
    cases T' <;> try rfl
    rename_i a' b'
    change sel (sameEx a a') (sameEx b b') false = _
    rw [iha, ihb, sel_and]; rfl
  | smul g k a ih =>
    intro T'
    cases T' <;> try rfl
    rename_i g' k' a'
    change sel (Nat.beq k k') (sel (sel g g' (sel g' false true)) (sameEx a a') false) false = _
    rw [ih, sel_eqb, sel_and, sel_and]; rfl
  | inv a ih => intro T'; cases T' <;> first | rfl | exact ih _
theorem lowest_eq (z : β) (k : Ex → β) (g : Bool) (n d : Nat) :
    lowest z k g n d = sel (Checker.lowest g n d).isZero z (k (Checker.lowest g n d)) := by
  simp only [lowest, Checker.lowest, force_eq]
  have h : Nat.beq (n.div (n.gcd d)) 0 = Nat.beq n 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · change Nat.beq (0 / _) 0 = _; rw [Nat.zero_div]
    · have hq : n / n.gcd d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n d)) (Nat.gcd_pos_of_pos_left d hn)).ne'
      rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
      exact ⟨fun e => absurd e hq, fun e => absurd e hn.ne'⟩
  rw [Ex.isZero, h]
  cases g <;> rfl
theorem plus_eq (z : β) (k : Ex → β) (a b : Ex) :
    plus z k a b = sel (a.plus b).isZero z (k (a.plus b)) := by
  cases a with
  | const g n d =>
    cases b with
    | const g' n' d' =>
      change sel (Nat.beq (Nat.mul d d') 0) _ (signed g g' (Nat.mul n d') (Nat.mul n' d)
        fun g n => lowest z k g n (Nat.mul d d')) = _
      rw [Ex.plus]
      cases Nat.beq (Nat.mul d d') 0 with
      | true => rfl
      | false =>
        simp only [sel_false, lowest_eq, signed]
        cases flip g g' <;> cases Nat.ble (Nat.mul n' d) (Nat.mul n d') <;> rfl
    | _ =>
      change sel (Nat.beq n 0) _ _ = _
      simp only [Ex.plus]
      cases Nat.beq n 0 <;> rfl
  | _ =>
    cases b with
    | const g' n' d' =>
      change sel (Nat.beq n' 0) _ _ = _
      simp only [Ex.plus]
      cases Nat.beq n' 0 <;> rfl
    | _ => rfl
theorem scale_eq (z : β) (k : Ex → β) (g : Bool) (n d : Nat) (a : Ex) (ha : a.isZero = false) :
    scale k (.const g n d) g n d a = sel (Ex.scale g n d a).isZero z (k (Ex.scale g n d a)) := by
  rw [scale, Ex.scale]
  cases Nat.beq d 1 with
  | false => rfl
  | true =>
    cases Nat.beq n 1 with
    | false => rfl
    | true => cases g <;> first | rfl | (simp only [sel_true, sel_false, ha])
theorem times_eq (z : β) (k : Ex → β) (a b : Ex) :
    times z k a b = sel (a.times b).isZero z (k (a.times b)) := by
  cases a with
  | const g n d =>
    cases b with
    | const g' n' d' =>
      change force (Nat.mul n n') (fun n => force (Nat.mul d d') fun d => lowest z k (flip g g') n d) = _
      simp only [force_eq, lowest_eq, Ex.times]
    | _ => exact scale_eq z k g n d _ rfl
  | _ =>
    cases b with
    | const g' n' d' => exact scale_eq z k g' n' d' _ rfl
    | _ => rfl
theorem order_eq (l : List Nat) : ∀ (m : List Nat) (lt eq gt : β), order l m lt eq gt =
    match Checker.order l m with | 0 => lt | 1 => eq | _ => gt := by
  induction l with
  | nil => intro m _ _ _; cases m <;> rfl
  | cons a l ih =>
    intro m lt eq gt
    cases m with
    | nil => rfl
    | cons b m =>
      change sel (Nat.beq a b) (order l m lt eq gt) (sel (Nat.blt a b) lt gt) = _
      rw [ih, Checker.order]
      cases Nat.beq a b with
      | true => rfl
      | false => cases Nat.blt a b <;> rfl
theorem addTo_eq (m : List Nat) (T : Ex) (p : Poly) {f f' : Poly → Poly} (hf : ∀ q, f q = f' q)
    (q : Poly) : addTo m T p f q = Poly.addTo m T p f' q := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    obtain ⟨m', T'⟩ := t
    change order m m' _ (plus (f q) (fun T => (m, T) :: f q) T T') ((m', T') :: addTo m T p f q) = _
    rw [order_eq, plus_eq, ih, hf, hf, Poly.addTo]
    rfl
theorem add_eq (p : Poly) : ∀ q, add p q = p.add q := by
  induction p with
  | nil => intro q; rfl
  | cons t p ih => intro q; exact addTo_eq _ _ _ ih q
theorem ins_eq (a : Nat) (l : List Nat) : ∀ k : List Nat → β, ins a l k = k (Poly.put a l) := by
  induction l with
  | nil => intro k; rfl
  | cons b l ih =>
    intro k
    change sel (Nat.blt a b) (ins a l fun r => k (b :: r)) (k (a :: b :: l)) = _
    rw [ih, Poly.put]
    cases Nat.blt a b <;> rfl
theorem join_eq (l m : List Nat) : ∀ k : List Nat → β, join l m k = k (Poly.join l m) := by
  induction l with
  | nil => intro k; rfl
  | cons a l ih =>
    intro k
    change join l m (fun r => ins a r k) = _
    rw [ih, ins_eq]; rfl
theorem shift_eq (m : List Nat) (T : Ex) (q : Poly) : shift m T q = Poly.shift m T q := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    obtain ⟨m', T'⟩ := t
    change times (shift m T q) (fun T₁ => join m m' fun m₁ => (m₁, T₁) :: shift m T q) T T' = _
    rw [times_eq, ih, join_eq]; rfl
theorem mul_eq (p q : Poly) : mul p q = p.mul q := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m, T⟩ := t
    change add (shift m T q) (mul p q) = _
    rw [add_eq, shift_eq, ih]; rfl
def pass (o : Option α) (k : α → Option β) : Option β := match o with | none => none | some a => k a
theorem pass_some (a : α) (k : α → Option β) : pass (some a) k = k a := rfl
section
variable (N : Names κ) (rule : κ → Rule κ)
theorem look_eq (k : Poly → Option α) (a : κ) (l : List (κ × Poly)) :
    look N.same none k a l = pass (Dict.look N a l) k := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨b, p⟩ := c
    change sel (N.same b a) (k p) (look N.same none k a l) = _
    rw [ih, Dict.look]
    cases N.same b a <;> rfl
theorem find_eq (k : Poly → Option α) (a : κ) (D : Dict κ) : ∀ h,
    find N.same none k a D h = pass (D.find N a h) k := by
  induction D with
  | leaf l => intro h; exact look_eq N k a l
  | node D E f g =>
    intro h
    change force (Nat.div h 2) (fun h' => sel (Nat.beq (Nat.mod h 2) 0) (find N.same none k a D h')
      (find N.same none k a E h')) = _
    rw [force_eq, f, g, Dict.find, force_eq]
    cases Nat.beq (Nat.mod h 2) 0 <;> rfl
theorem insert_eq (c : κ × Poly) (D : Dict κ) : ∀ (h : Nat) (k : Dict κ → β),
    insert c D h k = k (D.insert c h) := by
  induction D with
  | leaf l => intro h k; rfl
  | node D E f g =>
    intro h k
    change force (Nat.div h 2) (fun h' => sel (Nat.beq (Nat.mod h 2) 0) (insert c D h' _) (insert c E h' _)) = _
    rw [force_eq, f, g, Dict.insert, force_eq]
    cases Nat.beq (Nat.mod h 2) 0 <;> rfl
theorem poly_eq (D : Dict κ) (a : Rule κ) : ∀ k : Poly → Option α, poly N D a k = pass (a.poly N D) k := by
  induction a with
  | key a =>
    intro k
    change force (N.code a) (find N.same none k a D) = _
    rw [force_eq, find_eq, Rule.poly, Dict.get, force_eq]
  | num g n d =>
    intro k
    change sel (Nat.beq n 0) _ _ = _
    rw [Rule.poly, Poly.cons, Ex.isZero, pass]
    cases Nat.beq n 0 <;> rfl
  | add a b iha ihb =>
    intro k
    change poly N D a (fun p => poly N D b fun q => k (add p q)) = _
    rw [iha, Rule.poly]
    cases a.poly N D with
    | none => rfl
    | some p =>
      change poly N D b _ = _
      rw [ihb]
      cases b.poly N D with
      | none => rfl
      | some q => exact congrArg k (add_eq p q)
  | mul a b iha ihb =>
    intro k
    change poly N D a (fun p => poly N D b fun q => k (mul p q)) = _
    rw [iha, Rule.poly]
    cases a.poly N D with
    | none => rfl
    | some p =>
      change poly N D b _ = _
      rw [ihb]
      cases b.poly N D with
      | none => rfl
      | some q => exact congrArg k (mul_eq p q)
  | inv a ih =>
    intro k
    refine (ih _).trans ?_
    rw [Rule.poly]
    cases a.poly N D with
    | none => rfl
    | some p =>
      cases p with
      | nil => rfl
      | cons t p =>
        obtain ⟨m, T⟩ := t
        cases m <;> cases p <;> rfl
variable (B : Env Ex)
theorem next_eq (k : Path → List Path → Option α) (T : Ex) (Q : List Path) : next B k T Q =
    match Q with | [] => none | q :: Q => sel (T.beq (B.get hole q)) (k q Q) none := by
  cases Q with
  | nil => rfl
  | cons q Q =>
    change sel (sameEx T _) _ _ = _
    rw [sameEx_eq]
theorem settle_eq (k : Poly → List Path → Option α) (p : Poly) : ∀ (Q : List Path) (f : Poly → Poly),
    settle B k p Q f = Checker.settle B k p Q f := by
  induction p with
  | nil => intro Q f; rfl
  | cons t p ih =>
    obtain ⟨m, T⟩ := t
    intro Q f
    cases T with
    | ref _ | const _ _ _ => exact ih _ _
    | _ =>
      refine (next_eq B _ _ _).trans ?_
      cases Q with
      | nil => rfl
      | cons q Q => exact congrArg (sel _ · none) (ih _ _)
theorem tabulate_eq (k : Dict κ → List Path → Option α) (l : List κ) : ∀ (D : Dict κ) (Q : List Path),
    tabulate N rule B k l D Q = Checker.tabulate N rule B k l D Q := by
  induction l with
  | nil => intro D Q; rfl
  | cons a l ih =>
    intro D Q
    change poly N D (rule a) (fun p => settle B (fun p Q => force (N.code a) fun h =>
      insert (a, p) D h fun D => tabulate N rule B k l D Q) p Q fun p => p) = _
    rw [poly_eq, Checker.tabulate]
    cases (rule a).poly N D with
    | none => rfl
    | some p =>
      rw [pass_some, settle_eq]
      simp only [force_eq, insert_eq, ih, Dict.add]
      rfl
theorem place_eq (k : Places → List Path → Option α) (p : Poly) : ∀ (Q : List Path) (f : Places → Places),
    place B k p Q f = Checker.place B k p Q f := by
  induction p with
  | nil => intro Q f; rfl
  | cons t p ih =>
    obtain ⟨m, T⟩ := t
    intro Q f
    cases T with
    | ref _ => exact ih _ _
    | _ =>
      refine (next_eq B _ _ _).trans ?_
      cases Q with
      | nil => rfl
      | cons q Q => exact congrArg (sel _ · none) (ih _ _)
theorem layout_eq (D : Dict κ) (k : List Places → Option α) (l : List (Rule κ)) :
    ∀ (Q : List Path) (f : List Places → List Places), layout N B D k l Q f = Checker.layout N B D k l Q f := by
  induction l with
  | nil => intro Q f; rfl
  | cons a l ih =>
    intro Q f
    change poly N D a (fun p => place B (fun p Q => layout N B D k l Q fun rs => f (p :: rs)) p Q fun p => p) = _
    rw [poly_eq, Checker.layout]
    cases a.poly N D with
    | none => rfl
    | some p =>
      rw [pass_some, place_eq]
      simp only [ih]
      rfl
end
def pickList (m : List Nat) (c : Path) (l : Places) (k : Places → β) : Option β := match l with
  | [] => none
  | (m', c') :: l => match Checker.order m m' with
    | 1 => sel (c.beq c') (some (k l)) none
    | _ => none
theorem pickList_pass (m : List Nat) (c : Path) (l : Places) (f : Places → α) (k : α → Option β) :
    pass (pickList m c l f) k = pass (pickList m c l id) fun l => k (f l) := by
  cases l with
  | nil => rfl
  | cons t l =>
    obtain ⟨m', c'⟩ := t
    simp only [pickList]
    generalize Checker.order m m' = o
    match o with
    | 0 => rfl
    | 1 => cases c.beq c' <;> rfl
    | _ + 2 => rfl
theorem pick_eq (m : List Nat) (c : Path) (l : Places) (k : Places → Option β) :
    pick m c l k = pass (pickList m c l id) k := by
  cases l with
  | nil => rfl
  | cons t l =>
    obtain ⟨m', c'⟩ := t
    change order m m' none (sel (samePath c c') (k l) none) none = _
    rw [order_eq, samePath_eq, pickList]
    generalize Checker.order m m' = o
    match o with
    | 0 => rfl
    | 1 => cases c.beq c' <;> rfl
    | _ + 2 => rfl
theorem pick_list (m : List Nat) (c z : Path) (E : Env Places) :
    Checker.pick m c z E = pickList m c (E.get [] z) fun l => E.set z l := rfl
theorem change_eq (m : List Nat) (c p : Path) : ∀ (E : Env Places) (k : Env Places → Option β),
    change (pick m c) p E k = pass (Checker.pick m c p E) k := by
  induction p with
  | e =>
    intro E k
    rw [pick_list, pickList_pass]
    cases E with
    | nil | node _ _ _ _ => rfl
    | leaf l => exact pick_eq _ _ _ _
  | w p ih | x p ih | y p ih | z p ih =>
    intro E k
    rw [pick_list, pickList_pass]
    cases E with
    | nil | leaf _ =>
      have h : (Env.nil : Env Places).get [] p = [] := Env.get_nil p
      change none = pass (pickList m c ((Env.nil : Env Places).get [] p) id) _
      rw [h]; rfl
    | node a b c d =>
      refine (ih _ _).trans ?_
      rw [pick_list, pickList_pass]; rfl
theorem pickAll_eq (m : List Nat) (c : Path) (k : Env Places → Option β) (l : List Path) :
    ∀ E, pickAll m c k l E = Checker.pickAll m c k l E := by
  induction l with
  | nil => intro E; rfl
  | cons z l ih =>
    intro E
    refine (change_eq _ _ _ _ _).trans ?_
    rw [Checker.pickAll]
    cases Checker.pick m c z E with
    | none => rfl
    | some E => exact ih E
theorem pickTerms_eq (m : List Nat) (k : Env Places → Option β) (l : List (Path × List Path)) :
    ∀ E, pickTerms m k l E = Checker.pickTerms m k l E := by
  induction l with
  | nil => intro E; rfl
  | cons t l ih =>
    obtain ⟨c, zs⟩ := t
    intro E
    change pickAll m c (pickTerms m k l) zs E = _
    rw [funext ih, pickAll_eq]; rfl
theorem pickMons_eq (k : Env Places → Option β) (ms : List (List Nat)) :
    ∀ (l : List Mon) (E : Env Places), pickMons k ms l E = Checker.pickMons k ms (l.map (·.terms)) E := by
  induction ms with
  | nil => intro l E; cases l <;> rfl
  | cons m ms ih =>
    intro l E
    cases l with
    | nil => rfl
    | cons t l =>
      change pickTerms m (pickMons k ms l) t.terms E = _
      rw [funext (ih l), pickTerms_eq]; rfl
theorem bare_eq (E : Env Places) : bare E = E.bare := by
  induction E with
  | nil => rfl
  | leaf l => cases l <;> rfl
  | node w x y z hw hx hy hz =>
    change sel (bare w) (sel (bare x) (sel (bare y) (bare z) false) false) false = _
    rw [hw, hx, hy, hz, sel_and, sel_and, sel_and]; rfl
variable (N : Names κ) (rule : κ → Rule κ) (T : Table κ) (S : Sys)
theorem finish_eq (rs : List Places) : finish T S rs = T.finish S rs := by
  rw [finish, Table.finish]
  simp only [bare_eq, funext (pickTerms_eq _ _ _),
    show ∀ k, pickMons k T.names S.mons = Checker.pickMons k T.names (S.mons.map (·.terms)) from
      fun k => funext (pickMons_eq k _ _)]
theorem seats_eq (k : Env Ex → Option α) (l : List Path) : ∀ B, seats k l B = Checker.seats k l B := by
  induction l with
  | nil => intro B; rfl
  | cons p l ih =>
    intro B
    change put hole (seats k l) p B = _
    rw [put_eq, ih]; rfl
theorem check_eq : check N rule T S = T.check N rule S := by
  have h : seats (book (fun B => tabulate N rule B (fun D Q => layout N B D (finish T S) T.entries Q fun p => p)
      T.rows (T.start N S) T.places) S.prog) S.ins .nil =
      Checker.seats (Checker.book (fun B => Checker.tabulate N rule B (fun D Q =>
        Checker.layout N B D (T.finish S) T.entries Q id) T.rows (T.start N S) T.places) S.prog) S.ins .nil := by
    rw [seats_eq]
    simp only [funext (book_eq _ _), tabulate_eq, layout_eq, funext (finish_eq T S)]
    rfl
  rw [check, Table.check, h]
  generalize Checker.seats _ _ _ = o
  cases o <;> rfl
end Checker.Fast
theorem Checker.Table.fast_spec {κ : Type} {N : Names κ} {rule : κ → Rule κ} {T : Table κ} {S : Sys} {V : κ → ℝ}
    (h : Fast.check N rule T S = true) (hg : T.given.length = S.ins.length)
    (hr : ∀ a ∈ T.rows, V a = (rule a).value V) :
    S.entries (runValue S.prog (storeValue (T.given.map V) S.ins)) (T.moments V) =
      T.entries.map (·.value V) :=
  T.spec (Fast.check_eq N rule T S ▸ h) hg hr
end
end

-- Checker.Matrices
section
noncomputable section
namespace Checker.Moment
open Rule (frac)
def gramFrom {α : Type} (f : α → α → Expr) : List α → List α → List Expr
  | _, [] => []
  | pre, b :: cols => (pre ++ [b]).map (fun a => f a b) ++ gramFrom f (pre ++ [b]) cols
structure Mat where
  size : Nat
  entries : List Expr
def gram {α : Type} (cols : List α) (f : α → α → Expr) : Mat := ⟨cols.length, gramFrom f [] cols⟩
def squares (z : Expr) (cols : List Expr) : Mat := gram cols fun a b => a * b * z
structure Point where
  w : Word
  j : Nat
  z : Expr
abbrev Column := Option Point
def words (l : List Word) : List Column := l.map fun w => some ⟨w, 0, 1⟩
def scalars (l : List Expr) : List Column := l.map fun z => some ⟨[], 0, z⟩
def σ : Expr := inp 7
def base : List Column :=
  words [[], [1], [2], [1, 1], [3], [1, 2], [1, 1, 1]] ++
  [some ⟨[], 1, 1⟩, some ⟨[1], 1, 1⟩, some ⟨[], 2, 1⟩] ++
  words [[1, 1, 1, 1], [2, 2], [1, 3], [1, 1, 2], [4]] ++
  [some ⟨[1, 1], 1, 1⟩, some ⟨[2], 1, 1⟩, some ⟨[1], 2, 1⟩, some ⟨[], 3, 1⟩] ++
  scalars [W 2, u, H [1], H [2], P [1, 1], H [1, 1], W 3] ++ [none]
def rest : Fn → Expr
  | .P => .key .zp
  | .D => .key .zg
  | _ => sc .quad - .key .zp - .key .zg
def deletion (k : Fn) (a b : Column) : Expr :=
  match a with
  | none => match b with
    | none => rest k
    | some b => b.z * ef k b.w [] b.j * sel (Nat.beq b.j 0) 1 σ
  | some a => match b with
    | none => a.z * ef k a.w [] a.j * sel (Nat.beq a.j 0) 1 σ
    | some b => a.z * b.z * ed k (merge a.w b.w) [] (Nat.add a.j b.j) *
        sel (Nat.beq a.j 0) (sel (Nat.beq b.j 0) 1 σ) (sel (Nat.beq b.j 0) σ 1)
def pivots : List (Word × Nat) := [([], 0), ([1], 0), ([], 1)]
def pivotOf (f : Bool) (a b : Word × Nat) : Expr := .key (.pv f (merge a.1 b.1) (Nat.add a.2 b.2))
def cols (three : Bool) : List Col :=
  [(.R, []), (.H, []), (.H, [1]), (.H, [2]), (.H, [1, 1]), (.R, [1]), (.R, [2]), (.R, [3])] ++
    sel three [(.P, [1]), (.P, [1, 1]), (.P, [2])] []
def above (c d : Col) : Expr := sc .a2 * .key (sorted .tl c d) - .key (sorted .F c d)
def below (c d : Col) : Expr := sc .a3 * .key (sorted .tl c d) + .key (sorted .F c d)
def linear (a b : Col ⊕ Word) : Expr :=
  match a with
  | .inl c => match b with
    | .inl d => .key (sorted .G c d)
    | .inr v => .key (.pj v c)
  | .inr w => match b with
    | .inl d => .key (.pj w d)
    | .inr v => .key (sel (wordLe w v) (.pw w v) (.pw v w))
def opposite : Mat :=
  let ph : Expr := .key (.ds (.P, []) (.H, []))
  let pp : Expr := .key (.ds (.P, []) (.P, []))
  let a := sc .A + sc .rho * sc .tau
  let b := -(sc .rho * sc .lam)
  let d := -(sc .rho * sc .rho)
  let L₁ := L .P [] [] 0
  let S₁ := ef .P [] [] 0
  let L₂ := L .P [1] [] 0 - sc .mean * L₁
  let S₂ := ef .P [1] [] 0 - sc .mean * S₁
  let value := a * a * sc .p + b * b * L₂ + d * d * .key .zp + 2 * (a * b * L₁ + a * d * S₁ + b * d * S₂)
  let δ := frac 1 2 * (ph - pp)
  ⟨2, [sc .p, δ, value - (1 - sc .p - sc .s + ph)]⟩
def pattern (i : Nat) (w v : Word) : Expr :=
  let one : Expr := .key (.Sg .one [] v w)
  let a : Expr := .key (.Sg .P [] v w)
  let b : Expr := .key (.Sg .P [] w v)
  let c : Expr := .key (.Tr false w [] v)
  let ab : Expr := .key (.ds (.P, w) (.P, v))
  let ac : Expr := .key (.Tr true w [] v)
  let bc : Expr := .key (.Tr true v [] w)
  let abc : Expr := .key (.pt w v)
  match i with
  | 0 => bc - abc
  | 1 => ab - abc
  | 2 => abc
  | 3 => one - a - b + ab
  | _ => one - a - c + ac
def threeRows : List Mat :=
  opposite :: (List.range 5).map fun i => gram [([], []), ([1], []), ([], [1])]
    fun (a b : Word × Word) => pattern i (merge a.1 b.1) (merge a.2 b.2)
def scaledCols : List Expr → List Column → List (Column × Expr)
  | [], _ => []
  | z :: zs, l => l.map (fun c => (c, z)) ++ scaledCols zs l
def moments₈ : List Expr := [1, W 2, u, H [1], W 3, H [2], P [1, 1], H [1, 1]]
def moments₉ : List Expr := [1, W 2, W 3, W 4, u, P [1, 1], H [1, 1], H [1], H [2]]
def short : List Expr := [1, W 2, W 3, u]
def support : List (Word × Expr) := [([], 1), ([1], 1), ([2], 1), ([1, 1], 1), ([], W 2), ([], u)]
def localized (z : Expr) : List Mat :=
  squares z moments₈ ::
  [Fn.P, .D, .h].map (fun k => gram (words [[], [1], [2], [1, 1]] ++ [none] ++ scalars [W 3, H [1, 1]])
    fun a b => deletion k a b * z) ++
  [gram [1, 2, 3] fun i j => W (Nat.add i j) * z,
    ⟨1, [pivotOf true ([], 0) ([], 0) * z]⟩,
    gram [(Fn.R, []), (Fn.H, [])] fun a b => above a b * z,
    gram pivots fun a b => pivotOf false a b * z]
def powers : List Expr → List Nat → List (Nat × Expr)
  | _, [] => []
  | zs, i :: l => zs.map (fun z => (i, z)) ++ powers zs l
def upperW : Expr := frac 7 4 - frac 2 5 * x - y * frac 1 2
def lowU (far : Bool) : Expr := sel far (frac 13 100) 0
def highU (far : Bool) : Expr := sel far (frac 59 100) (frac 13 100)
def capped (far three : Bool) (i : Nat) : Expr :=
  sel far (.num true 21 100) (sel three (frac 1 2) 0) * W (Nat.succ i) - W (Nat.add i 2)
    - sel far (.num true 1441 1000) (sel three (.num true 1 2) (.num true 1 1)) * W i
def capSquare (far : Bool) : Expr := sel far (frac 17161 10000) 1
def cuts : Case → List Expr
  | .low => [1 - inp 5 - (2 * W 3 - W 5), 1 - (2 * W 2 - W 4)]
  | .high => [(1 - inp 5) * (2 * W 2 - W 4) - (2 * W 3 - W 5), 2 * W 2 - W 4 - 1]
  | .far => []
def swapCols : List Point :=
  ([([], 0), ([1], 0), ([], 1), ([1, 1], 0), ([2], 0), ([1], 1), ([], 2), ([1, 1, 1], 0), ([1, 2], 0),
    ([3], 0), ([2], 1), ([1, 1], 1), ([1], 2), ([], 3)] : List (Word × Nat)).map (fun a => ⟨a.1, a.2, 1⟩) ++
  [W 2, W 3, H [1], u].map fun z => ⟨[], 0, z⟩
def matrices (K : Case) (three : Bool) : List Mat :=
  let far := Case.eq K .far
  [Fn.P, .D, .h].map (fun k => gram base (deletion k)) ++
  [gram pivots (pivotOf true), gram (cols three) above, gram (cols three) below,
    gram ((cols three).tail.map .inl ++ [[1], [2], [3]].map .inr) linear] ++
  sel three threeRows [] ++
  [⟨1, [sc .ypos]⟩, ⟨1, [sc .gpos]⟩, ⟨1, [sc .cov]⟩,
    squares 1 (moments₈ ++ [W 2 * W 2, W 2 * u, u * u, H [1] * u, H [1] * W 2, W 4, W 2 * W 3, W 3 * u])] ++
  [Fn.P, .D, .h].map (fun k => gram (scaledCols [1, W 2, u] (words [[], [1], [2], [1, 1]] ++ [none]))
    fun a b => a.2 * b.2 * deletion k a.1 b.1) ++
  [Fn.D, .h].map (fun k => gram support fun a b => a.2 * b.2 * .key (.U k (merge a.1 b.1) [] 0)) ++
  [sc .vol, sc .ypos, sc .gpos, sc .var - sc .v1].map (fun z => squares z (moments₈.take 5)) ++
  localized (W 2 - sc .low) ++ localized (upperW - W 2) ++
  localized (u - lowU far) ++ localized (highU far - u) ++
  [squares 1 (moments₉ ++ [W 2 * W 2, W 2 * W 3, W 2 * u, u * u]),
    squares ((W 2 - sc .low) * (upperW - W 2)) short,
    squares ((u - lowU far) * (highU far - u)) short,
    squares (capSquare far * W 2 - W 4) short, squares (W 4) short,
    gram (powers short [1, 2, 3, 4]) fun a b => a.2 * b.2 * W (Nat.add a.1 b.1),
    gram (powers short [1, 2, 3]) fun a b => a.2 * b.2 * capped far three (Nat.add a.1 b.1)] ++
  (cuts K).map (fun z => squares z (moments₉.take 5)) ++ [⟨1, [sc .var - sc .v1]⟩] ++
  [Fn.P, .H].map fun k => gram swapCols fun a b =>
    a.z * b.z * .key (.sw k (merge a.w b.w) (Nat.add a.j b.j))
def entries (K : Case) (three : Bool) : List Expr := (matrices K three).flatMap (·.entries)
def Key.ofCode (a : Code) : Key :=
  let f := fun i => Fn.all.getD i .H
  match a.tag with
  | 0 => .inp a.i
  | 1 => .sc (Sc.all.getD a.k .n)
  | 2 => .W a.i
  | 3 => match a.i with | 0 => .u | 1 => .zp | _ => .zg
  | 4 => .P a.w
  | 5 => .H a.w
  | 6 => .pr a.k a.i
  | 7 => .Du a.w
  | 8 => .Mx a.w a.v
  | 9 => .ed (a.k == 1) (f a.l) a.w a.v a.i
  | 10 => .U (f a.k) a.w a.v a.i
  | 11 => .C a.w a.v
  | 12 => .Rs a.w a.v
  | 13 => .rP a.w
  | 14 => .rH a.w a.i
  | 15 => .G (f a.k, a.w) (f a.l, a.v)
  | 16 => .F (f a.k, a.w) (f a.l, a.v)
  | 17 => .tl (f a.k, a.w) (f a.l, a.v)
  | 18 => .ds (f a.k, a.w) (f a.l, a.v)
  | 19 => .inn (f a.k, a.w) (f a.l, a.v)
  | 20 => .pj a.w (f a.k, a.v)
  | 21 => .pw a.w a.v
  | 22 => .pv (a.k == 1) a.w a.i
  | 23 => .sp (f a.k) a.w a.v a.l a.i
  | 24 => .sw (f a.k) a.w a.i
  | 25 => .Of (f a.k) a.w a.v
  | 26 => .Sg (f a.k) a.w a.v a.z
  | 27 => .Tr (a.k == 1) a.w a.v a.z
  | _ => .pt a.w a.v
theorem Fn.num_get (k : Fn) : Fn.all.getD k.num .H = k := by cases k <;> rfl
theorem Sc.num_get (k : Sc) : Sc.all.getD k.num .n = k := by cases k <;> rfl
theorem bit_eq (b : Bool) : (bit b == 1) = b := by cases b <;> rfl
theorem Key.ofCode_toCode (k : Key) : ofCode k.toCode = k := by
  cases k <;> simp only [toCode, ofCode, Fn.num_get, Sc.num_get, bit_eq]
theorem wordEq_eq : ∀ {w v : Word}, wordEq w v = true → w = v := by
  intro w
  induction w with
  | nil => intro v h; cases v <;> first | rfl | cases h
  | cons a w ih =>
    intro v h
    cases v with
    | nil => cases h
    | cons b v =>
      rw [wordEq, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]
theorem Code.eq_eq {a b : Code} (h : a.eq b = true) : a = b := by
  simp only [Code.eq, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  obtain ⟨_, _, _, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _, _, _⟩ := b
  simp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [Nat.eq_of_beq_eq_true h₁, Nat.eq_of_beq_eq_true h₂, Nat.eq_of_beq_eq_true h₃,
    Nat.eq_of_beq_eq_true h₄, wordEq_eq h₅, wordEq_eq h₆, wordEq_eq h₇]
def names : Names Key where
  code k := k.toCode.hash
  same k l := k.toCode.eq l.toCode
  spec k l h := by rw [← Key.ofCode_toCode k, Code.eq_eq h, Key.ofCode_toCode]
end Checker.Moment
end
end

-- Checker.Radius
section
namespace Checker.Radius
open Moment
def cap (far : Bool) : ℚ := bif far then 131 / 100 else 1
def ones : Bool → List ℚ
  | false => [1, 1, 11/4, 8, 471/16, 1969/16, 37073/64, 96275/32, 4361025/256, 26659917/256, 698503171/1024]
  | true => [1, 1, 11/4, 3417/400, 1314427/40000, 585725137/4000000, 294884344147/400000000,
    164711449070457/40000000000, 100728830120093067/4000000000000,
    66758583932190930977/400000000000000, 47563837016490903293187/40000000000000000]
def twos : Bool → List ℚ
  | false => [1, 7/4, 77/16, 1043/64, 16569/256, 298879/1024, 5994821/4096, 131756107/16384, 3138570225/65536,
    80347176567/262144, 2195497400509/1048576]
  | true => [1, 7/4, 242627/40000, 10511916947/400000000, 546160061767467/4000000000000,
    32771611811743131187/40000000000000000, 2213496753840466075410107/400000000000000000000,
    165399871913570221204129016227/4000000000000000000000000,
    13501339474610630505257786340461547/40000000000000000000000000000,
    1192262315979290876502703494139832138067/400000000000000000000000000000000,
    113019429439089931826492254269828000830277787/4000000000000000000000000000000000000]
def root (q : ℚ) : ℚ :=
  let a : ℕ := [4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1].foldl
    (fun a b => bif decide (((a + b) ^ 2 : ℕ) < q) then a + b else a) 0
  bif decide (q ≤ ((a + 1) ^ 2 : ℕ)) then (a + 1 : ℕ) else |q| + 1
def one (far : Bool) (n : ℕ) : ℚ :=
  bif n % 2 == 0 then (ones far).getD n 0 else root ((ones far).getD (n - 1) 0 * (ones far).getD (n + 1) 0)
def two (far : Bool) (n : ℕ) : ℚ := (twos far).getD n 0
def count (w : Word) : ℕ := w.count 1
def cost (w : Word) : ℕ := (w.map (· - 2)).sum
def moment (far : Bool) (w : Word) : ℚ :=
  bif w.isEmpty then 1 else
    cap far ^ cost w * (count w * one far w.length + (w.length - count w : ℕ) * two far w.length) / w.length
def norm (far : Bool) (w : Word) : ℚ := root (moment far (w ++ w))
def radius (far : Bool) : Key → ℚ
  | .u => bif far then 59 / 100 else 13 / 100
  | .zp => 1 / 4
  | .zg => 1 / 4
  | .W j => 7 / 4 * cap far ^ (j - 2)
  | .P w => moment far w
  | .H w => moment far w
  | .rP w => norm far w / 2
  | .rH w j => bif j == 0 then norm far w / 2 else
      cap far ^ (j - 1) * (3 * norm far w + bif j == 1 then norm far (1 :: w) else 0)
  | .G a b => norm far a.2 * norm far b.2
  | .F a b => norm far a.2 * norm far b.2
  | _ => 0
def short (n : ℕ) (w : Word) : Bool := w.all (Nat.ble 1) && Nat.ble w.length n
def column (a : Col) : Bool := short 5 a.2 && match a.1 with
  | .H => true
  | .P => true
  | .R => true
  | _ => false
def known : Key → Bool
  | .u => true
  | .zp => true
  | .zg => true
  | .W j => Nat.ble 2 j
  | .P w => short 9 w
  | .H w => short 9 w
  | .rP w => short 5 w
  | .rH w _ => short 4 w
  | .G a b => column a && column b
  | .F a b => column a && column b
  | _ => false
def pair (q : ℚ) : ℕ × ℕ := (q.num.toNat, q.den)
def product (R : List (ℕ × ℕ)) (w : List ℕ) : ℕ × ℕ :=
  w.foldr (fun i p => let q := R.getD i (0, 1); (q.1 * p.1, q.2 * p.2)) (1, 1)
def check (far : Bool) (R : List (ℕ × ℕ)) (T : Table Key) (S : Sys) : Bool :=
  T.atoms.all known && (T.atoms.zip R).all (fun a => decide (radius far a.1 * a.2.2 ≤ a.2.1) && Nat.blt 0 a.2.2) &&
    Nat.beq T.atoms.length R.length && Nat.beq T.names.length S.mons.length &&
    (T.names.zip S.mons).all fun a => let p := product R a.1; Nat.ble (p.1 * S.unit) (a.2.bound * p.2) &&
      a.1.all fun i => Nat.blt i R.length
end Checker.Radius
end

-- Checker.Tiles
section
noncomputable section

namespace Checker
def T (K : Case) (m₁ m₂ r₁ r₂ p q g C : ℕ) : Tile :=
  ⟨K, ⟨m₁, m₂, r₁, r₂, p, q, (g, 1000), (C, 1000), 0⟩⟩
def plan (sys : Case → Bool → Sys) : Plan where
  sys := sys
  split := (13, 100)
  gaps := [(5, 5, 100), (0, 3, 60), (0, 4, 70), (0, 7, 80)]
  slope := none
  tiles := [T .low 2 2 3 3 57 100 60 0, T .low 2 2 4 4 50 100 70 0, T .low 2 2 5 6 40 100 100 0,
    T .low 2 2 7 12 28 100 100 0, T .low 2 2 13 24 20 100 100 0, T .low 2 2 25 0 0 0 100 0,
    T .low 3 3 3 3 57 100 60 0, T .low 3 3 4 5 44 100 70 0, T .low 3 3 6 10 31 100 100 0,
    T .low 3 3 11 22 21 100 100 0, T .low 3 3 23 0 0 0 100 0, T .low 4 4 3 3 57 100 60 0,
    T .low 4 4 4 5 44 100 70 0, T .low 4 4 6 10 31 100 100 0, T .low 4 4 11 22 21 100 100 0,
    T .low 4 4 23 0 0 0 100 0, T .low 5 5 3 3 57 100 60 0, T .low 5 5 4 5 44 100 70 0,
    T .low 5 5 6 10 31 100 100 0, T .low 5 5 11 22 21 100 100 0, T .low 5 5 23 0 0 0 100 0,
    T .low 6 6 3 3 57 100 60 0, T .low 6 6 4 5 44 100 70 0, T .low 6 6 6 10 31 100 70 0,
    T .low 6 6 11 22 21 100 80 0, T .low 6 6 23 0 0 0 80 0, T .low 7 9 7 10 31 100 80 0,
    T .low 7 9 11 15 25 100 80 0, T .low 7 9 16 28 18 100 80 0, T .low 7 9 29 0 0 0 80 0,
    T .low 7 10 3 3 57 100 60 0, T .low 7 10 4 4 50 100 70 0, T .low 7 10 5 5 44 100 70 0,
    T .low 7 10 6 6 40 100 70 0, T .low 10 14 7 10 31 100 80 0, T .low 10 14 11 15 25 100 80 0,
    T .low 10 14 16 28 18 100 80 0, T .low 10 14 29 0 0 0 80 0, T .low 11 18 3 3 57 100 60 0,
    T .low 11 18 4 4 50 100 70 0, T .low 11 18 5 5 44 100 70 0, T .low 11 18 6 6 40 100 70 0,
    T .low 15 24 7 10 31 100 80 0, T .low 15 24 11 15 25 100 80 0, T .low 15 24 16 28 18 100 80 0,
    T .low 15 24 29 0 0 0 80 0, T .low 19 40 3 3 57 100 60 0, T .low 19 40 4 4 50 100 70 0,
    T .low 19 40 5 5 44 100 70 0, T .low 19 40 6 6 40 100 70 0, T .low 25 45 7 10 31 100 80 0,
    T .low 25 45 11 15 25 100 80 0, T .low 25 45 16 28 18 100 80 0, T .low 25 45 29 0 0 0 80 0,
    T .low 41 0 3 3 57 100 60 0, T .low 41 0 4 4 50 100 70 0, T .low 41 0 5 5 44 100 70 0,
    T .low 41 82 6 6 40 100 70 0, T .low 46 95 7 10 31 100 80 0, T .low 46 95 11 15 25 100 80 0,
    T .low 46 95 16 28 18 100 80 0, T .low 46 95 29 58 0 0 80 0, T .low 46 95 59 0 0 0 80 0,
    T .low 83 0 6 6 40 100 70 0, T .low 96 0 7 10 31 100 80 0, T .low 96 0 11 15 25 100 80 0,
    T .low 96 0 16 28 18 100 80 0, T .low 96 192 29 58 0 0 80 0, T .low 96 192 59 0 0 0 80 0,
    T .low 193 0 29 58 0 0 80 0, T .low 193 0 59 118 0 0 80 0, T .low 193 0 119 0 0 0 80 0,
    T .high 2 2 3 3 57 100 60 0, T .high 2 2 4 4 50 100 70 0, T .high 2 2 5 6 40 100 100 0,
    T .high 2 2 7 12 28 100 100 0, T .high 2 2 13 24 20 100 100 0, T .high 2 2 25 50 0 0 100 0,
    T .high 2 2 51 0 0 0 100 0, T .high 3 3 3 3 57 100 60 0, T .high 3 3 4 5 44 100 70 0,
    T .high 3 3 6 10 31 100 100 0, T .high 3 3 11 14 26 100 100 0, T .high 3 3 15 22 21 100 100 0,
    T .high 3 3 23 30 0 0 100 0, T .high 3 3 31 46 0 0 100 0, T .high 3 3 47 94 0 0 100 0,
    T .high 3 3 95 0 0 0 100 0, T .high 4 4 3 3 57 100 60 0, T .high 4 4 4 5 44 100 70 0,
    T .high 4 4 6 10 31 100 100 0, T .high 4 4 11 14 26 100 100 0, T .high 4 4 15 22 21 100 100 0,
    T .high 4 4 23 46 0 0 100 0, T .high 4 4 47 0 0 0 100 0, T .high 5 5 3 3 57 100 60 0,
    T .high 5 5 4 5 44 100 70 0, T .high 5 5 6 10 31 100 100 0, T .high 5 5 11 22 21 100 100 0,
    T .high 5 5 23 46 0 0 100 0, T .high 5 5 47 0 0 0 100 0, T .high 6 6 3 3 57 100 60 0,
    T .high 6 6 4 5 44 100 70 0, T .high 6 6 6 10 31 100 70 0, T .high 6 6 11 14 26 100 80 0,
    T .high 6 6 15 22 21 100 80 0, T .high 6 6 23 46 0 0 80 0, T .high 6 6 47 0 0 0 80 0,
    T .high 7 7 11 16 25 100 80 0, T .high 7 7 17 33 0 0 80 0, T .high 7 7 34 0 0 0 80 0,
    T .high 7 9 7 10 31 100 80 0, T .high 7 10 3 3 57 100 60 0, T .high 7 10 4 4 50 100 70 0,
    T .high 7 10 5 5 44 100 70 0, T .high 7 10 6 6 40 100 70 0, T .high 8 9 11 16 25 100 80 0,
    T .high 8 9 17 33 0 0 80 0, T .high 8 9 34 0 0 0 80 0, T .high 10 11 34 0 0 0 80 0,
    T .high 10 14 7 10 31 100 80 0, T .high 10 14 11 16 25 100 80 0, T .high 10 14 17 33 0 0 80 0,
    T .high 11 19 3 3 57 100 60 0, T .high 11 19 4 4 50 100 70 0, T .high 11 19 5 5 44 100 70 0,
    T .high 11 19 6 6 40 100 70 0, T .high 12 14 34 0 0 0 80 0, T .high 15 18 34 0 0 0 80 0,
    T .high 15 23 7 10 31 100 80 0, T .high 15 23 11 16 25 100 80 0, T .high 15 23 17 33 0 0 80 0,
    T .high 19 23 34 0 0 0 80 0, T .high 20 40 3 3 57 100 60 0, T .high 20 40 4 4 50 100 70 0,
    T .high 20 40 5 5 44 100 70 0, T .high 20 40 6 6 40 100 70 0, T .high 24 32 17 33 0 0 80 0,
    T .high 24 32 34 0 0 0 80 0, T .high 24 50 7 10 31 100 80 0, T .high 24 50 11 16 25 100 80 0,
    T .high 33 50 17 33 0 0 80 0, T .high 33 50 34 0 0 0 80 0, T .high 41 0 3 3 57 100 60 0,
    T .high 41 0 4 4 50 100 70 0, T .high 41 0 5 5 44 100 70 0, T .high 41 82 6 6 40 100 70 0,
    T .high 51 102 7 8 35 100 80 0, T .high 51 102 9 10 31 100 80 0,
    T .high 51 102 11 16 25 100 80 0, T .high 51 102 17 33 0 0 80 0, T .high 51 102 34 68 0 0 80 0,
    T .high 51 102 69 0 0 0 80 0, T .high 83 0 6 6 40 100 70 0, T .high 103 0 7 8 35 100 80 0,
    T .high 103 0 9 10 31 100 80 0, T .high 103 0 17 22 21 100 80 0,
    T .high 103 206 11 13 27 100 80 0, T .high 103 206 14 16 25 100 80 0,
    T .high 103 206 23 33 0 0 80 0, T .high 103 206 34 68 0 0 80 0, T .high 103 206 69 0 0 0 80 0,
    T .high 207 0 11 13 27 100 80 0, T .high 207 0 14 16 25 100 80 0, T .high 207 0 23 33 0 0 80 0,
    T .high 207 0 34 45 0 0 80 0, T .high 207 0 46 68 0 0 80 0, T .high 207 0 69 138 0 0 80 0,
    T .high 207 0 139 0 0 0 80 0, T .far 2 2 3 3 57 100 60 0, T .far 2 2 4 4 50 100 70 0,
    T .far 2 2 5 6 40 100 100 0, T .far 2 2 7 12 28 100 100 0, T .far 2 2 13 24 20 100 100 0,
    T .far 2 2 25 0 0 0 100 0, T .far 3 3 3 3 57 100 60 0, T .far 3 3 4 5 44 100 70 0,
    T .far 3 3 6 10 31 100 100 0, T .far 3 3 11 22 21 100 100 0, T .far 3 3 23 0 0 0 100 0,
    T .far 4 4 3 3 57 100 60 0, T .far 4 4 4 5 44 100 70 0, T .far 4 4 6 10 31 100 100 0,
    T .far 4 4 11 22 21 100 100 0, T .far 4 4 23 0 0 0 100 0, T .far 5 5 3 3 57 100 60 0,
    T .far 5 5 4 5 44 100 70 0, T .far 5 5 6 10 31 100 100 0, T .far 5 5 11 22 21 100 100 0,
    T .far 5 5 23 0 0 0 100 0, T .far 6 6 3 3 57 100 60 0, T .far 6 6 4 5 44 100 70 0,
    T .far 6 6 6 10 31 100 70 0, T .far 6 6 11 22 21 100 80 0, T .far 6 6 23 0 0 0 80 0,
    T .far 7 9 7 10 31 100 80 0, T .far 7 9 11 16 25 100 80 0, T .far 7 9 17 33 0 0 80 0,
    T .far 7 9 34 0 0 0 80 0, T .far 7 10 3 3 57 100 60 0, T .far 7 10 4 4 50 100 70 0,
    T .far 7 10 5 5 44 100 70 0, T .far 7 10 6 6 40 100 70 0, T .far 10 14 7 10 31 100 80 0,
    T .far 10 14 11 16 25 100 80 0, T .far 10 14 17 33 0 0 80 0, T .far 10 14 34 0 0 0 80 0,
    T .far 11 19 3 3 57 100 60 0, T .far 11 19 4 4 50 100 70 0, T .far 11 19 5 5 44 100 70 0,
    T .far 11 19 6 6 40 100 70 0, T .far 15 23 7 10 31 100 80 0, T .far 15 23 11 16 25 100 80 0,
    T .far 15 23 17 33 0 0 80 0, T .far 15 23 34 0 0 0 80 0, T .far 20 0 3 3 57 100 60 0,
    T .far 20 0 4 4 50 100 70 0, T .far 20 0 5 5 44 100 70 0, T .far 20 0 6 6 40 100 70 0,
    T .far 24 50 7 10 31 100 80 0, T .far 24 50 11 16 25 100 80 0, T .far 24 50 17 33 0 0 80 0,
    T .far 24 50 34 0 0 0 80 0, T .far 51 0 7 10 31 100 80 0, T .far 51 0 11 16 25 100 80 0,
    T .far 51 0 17 33 0 0 80 0, T .far 51 102 34 0 0 0 80 0, T .far 103 0 34 68 0 0 80 0,
    T .far 103 0 69 0 0 0 80 0]
  cuts
  | .low => [3, 4, 5, 6, 7, 10, 11, 15, 19, 25, 41, 46, 83, 96, 193]
  | .high => [3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 19, 20, 24, 33, 41, 51, 83, 103, 207]
  | .far => [3, 4, 5, 6, 7, 10, 11, 15, 20, 24, 51, 103]
theorem plan_complete (sys : Case → Bool → Sys) : (plan sys).complete = true :=
  ((plan fun _ _ => ⟨[], [], .nil, [], [], [], 1⟩).complete_sys sys).trans (by decide +kernel)
end Checker
end
end

