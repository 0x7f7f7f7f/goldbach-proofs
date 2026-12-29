import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Pattern

-- Finite corner checks for the eleven-cut route after Mazzuoccolo and Steffen.
namespace FourShore
open Finset CanonicalFlowPartitionSwitchingAux

private structure Tile where
  u : M
  v : M
  l : M
  r : M
  p : M
  q : M

private def tiles (u v l r p q : M) : List Tile :=
  [⟨u,v,l,r,p,q⟩, ⟨p,q,r,l,u,v⟩]

private def e01 := tiles 0 2 5 4 1 3
private def e02 := tiles 0 4 3 2 1 5
private def e03 := tiles 2 4 1 0 3 5
private def e12 := tiles 2 5 1 0 3 4
private def e13 := tiles 0 5 3 2 1 4
private def e23 := tiles 0 3 5 4 1 2

private def rows : List (Finset M) :=
  [{0,1},{0,2},{0,3},{0,4},{0,5},{1,2},{1,3},{1,4},{1,5},
   {2,3},{2,4},{2,5},{3,4},{3,5},{4,5}]

private def has (a b : Finset M) (z : M) : Bool :=
  decide (z ∈ a) || decide (z ∈ b)

private def avail (a b : Finset M) (t : Tile) : Bool :=
  has a b t.u && has a b t.v

private structure Test where
  t : Tile
  ok : Bool
  uniq : Bool

private def assess (a b : Finset M) (t : Tile) : Test :=
  ⟨t, !(has a b t.l && decide (t.u ∈ b) && decide (t.v ∈ b)) &&
      !(has a b t.r && decide (t.u ∈ a) && decide (t.v ∈ a)),
      !(has a b t.p && has a b t.q)⟩

private def hit (e : Test) (z : M) : Bool :=
  (decide (z = e.t.u) || decide (z = e.t.v)) && e.ok

private def mixed (e : Test) (z : M) : Bool :=
  if z = e.t.l ∨ z = e.t.r then e.uniq else e.ok

private def win (a b c d e f : Test) : Bool :=
  ([0,1,2,3,4,5] : List M).any fun z =>
    hit a z && hit b z && mixed c z && mixed d z && mixed e z && mixed f z

private def wins (x y z u v w : Test) : Bool :=
  win x w y z u v || win y v x z u w || win z u x y v w

private def scan (a b : Finset M) (ps : List Tile) (k : Test → Bool) : Bool :=
  ps.all fun t => !avail a b t || k (assess a b t)

private def check (a : Finset M) : Bool :=
  rows.all fun b =>
  scan a b e01 fun x =>
  rows.all fun c =>
  scan a c e02 fun y =>
  scan b c e12 fun u =>
  rows.all fun d =>
  scan a d e03 fun z =>
  scan b d e13 fun v =>
  scan c d e23 fun w =>
  wins x y z u v w
private theorem checked : rows.all check = true := by decide +kernel

private theorem pad (s : Finset M) (hs : s.card ≤ 2) :
    ∃ a ∈ rows, s ⊆ a := by
  obtain ⟨a,ha,_,he⟩ := exists_subsuperset_card_eq (subset_univ s) hs
    (show 2 ≤ (univ : Finset M).card by decide)
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he
  exact ⟨_, (show ∀ i j : M, i ≠ j → ({i,j} : Finset M) ∈ rows by decide +kernel) x y hxy, ha⟩

private def specs (i j : C) (ts : List Tile) : Prop :=
  ∀ z : M, (group i j z).card = 2 →
    ∃ t ∈ ts, group i j z = {t.u,t.v} ∧ group j i z = {t.u,t.v} ∧
      left i j z = {t.l} ∧ left j i z = {t.r} ∧ anti i j z = {t.p,t.q} ∧
      ∀ w : M, (group i j w).card = if w = t.l ∨ w = t.r then 1 else 2

private theorem tables : specs 0 1 e01 ∧ specs 0 2 e02 ∧ specs 0 3 e03 ∧
    specs 1 2 e12 ∧ specs 1 3 e13 ∧ specs 2 3 e23 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals unfold specs; decide +kernel

private structure Fits (D : C → Finset M) (f : C → C → M) (i j : C) (e : Test) : Prop where
  selected : ∀ z, hit e z = true → z ∈ group i j (f i j) ∧ good D i j (f i j)
  cross : ∀ z, mixed e z = true → guardPair D f i j z

variable {D : C → Finset M} {f : C → C → M} {i j : C} {a b : Finset M}

private theorem has_of (ha : D i ⊆ a) (hb : D j ⊆ b) {z : M}
    (hz : z ∈ D i ∪ D j) : has a b z = true := by
  simp only [has, Bool.or_eq_true, decide_eq_true_eq]
  exact (mem_union.mp hz).imp (fun h => ha h) (fun h => hb h)

private theorem extract (hf : Choice D f) (ne : i ≠ j)
    (ha : D i ⊆ a) (hb : D j ⊆ b) {ts : List Tile} (hs : specs i j ts) :
    ∃ e : Test, Fits D f i j e ∧ ∀ k : Test → Bool, scan a b ts k = true → k e = true := by
  obtain ⟨t,ht,hg,hg',hl,hr,ho,hc⟩ := hs _ (hf.double i j ne)
  have hv := hf.valid i j ne
  unfold elig at hv
  rw [hg] at hv
  have hav : avail a b t = true := Bool.and_eq_true_iff.mpr
    ⟨has_of ha hb (hv (by simp)), has_of ha hb (hv (by simp))⟩
  have ok : (assess a b t).ok = true → good D i j (f i j) := by
    intro he
    simp only [assess, Bool.and_eq_true, Bool.not_eq_true'] at he
    unfold good safe elig
    rw [hg,hg',hl,hr]
    constructor
    · refine or_iff_not_imp_left.mpr fun h sub => ?_
      have h₁ := has_of ha hb (not_not.mp h (show t.l ∈ ({t.l} : Finset M) by simp))
      have h₂ : t.u ∈ b := hb (sub (by simp))
      have h₃ : t.v ∈ b := hb (sub (by simp))
      simpa [h₁,h₂,h₃] using he.1
    · refine or_iff_not_imp_left.mpr fun h sub => ?_
      have hm := not_not.mp h (show t.r ∈ ({t.r} : Finset M) by simp)
      rw [union_comm] at hm
      have h₁ := has_of ha hb hm
      have h₂ : t.u ∈ a := ha (sub (by simp))
      have h₃ : t.v ∈ a := ha (sub (by simp))
      simpa [h₁,h₂,h₃] using he.2
  refine ⟨assess a b t, ⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨hz,hok⟩ := Bool.and_eq_true_iff.mp hz
    refine ⟨?_, ok hok⟩
    rw [hg]
    simpa [assess] using hz
  · intro z hz
    change (if z = t.l ∨ z = t.r then (assess a b t).uniq else (assess a b t).ok) = true at hz
    split at hz
    next h =>
      refine Or.inr ⟨by simp [hc, h], ?_⟩
      unfold elig
      rw [ho]
      intro sub
      have hp : has a b t.p = true := has_of ha hb (sub (by simp))
      have hq : has a b t.q = true := has_of ha hb (sub (by simp))
      simp [assess,hp,hq] at hz
    next h => exact Or.inl ⟨by simp [hc, h], ok hz⟩
  · intro k hk
    have ht' := List.all_eq_true.mp hk t ht
    simpa [hav] using ht'

private theorem flipGuard (hf : Choice D f) {z : M} (h : guardPair D f i j z) :
    guardPair D f j i z := by
  have hg : group j i z = group i j z := by
    ext
    simp [group, and_comm]
  have ho : anti j i (f i j) = anti i j (f i j) := by
    ext
    simp [anti, and_comm]
  unfold guardPair good elig
  rw [hg, hf.symm j i, ho, union_comm]
  exact h.imp (fun v => ⟨v.1, v.2.symm⟩) id

private theorem readWin {p q r s t u : Test} (h : win p q r s t u = true) :
    ∃ z : M, hit p z = true ∧ hit q z = true ∧ mixed r z = true ∧
      mixed s z = true ∧ mixed t z = true ∧ mixed u z = true := by
  obtain ⟨z,_,hz⟩ := List.any_eq_true.mp h
  exact ⟨z, by simpa only [Bool.and_eq_true, and_assoc] using hz⟩

theorem enumeration (D : C → Finset M) (hD : ∀ i, (D i).card ≤ 2)
    (f : C → C → M) (hf : Choice D f) :
    ∃ (z : M) (a b c d : C),
      a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      z ∈ group a b (f a b) ∧ z ∈ group c d (f c d) ∧
      good D a b (f a b) ∧ good D c d (f c d) ∧
      guardPair D f a c z ∧ guardPair D f a d z ∧
      guardPair D f b c z ∧ guardPair D f b d z := by
  obtain ⟨a,ha,sa⟩ := pad _ (hD 0)
  obtain ⟨b,hb,sb⟩ := pad _ (hD 1)
  obtain ⟨c,hc,sc⟩ := pad _ (hD 2)
  obtain ⟨d,hd,sd⟩ := pad _ (hD 3)
  obtain ⟨tx,ty,tz,tu,tv,tw⟩ := tables
  obtain ⟨x,hx,kx⟩ := extract hf (by decide : (0:C) ≠ 1) sa sb tx
  obtain ⟨y,hy,ky⟩ := extract hf (by decide : (0:C) ≠ 2) sa sc ty
  obtain ⟨z,hz,kz⟩ := extract hf (by decide : (0:C) ≠ 3) sa sd tz
  obtain ⟨u,hu,ku⟩ := extract hf (by decide : (1:C) ≠ 2) sb sc tu
  obtain ⟨v,hv,kv⟩ := extract hf (by decide : (1:C) ≠ 3) sb sd tv
  obtain ⟨w,hw,kw⟩ := extract hf (by decide : (2:C) ≠ 3) sc sd tw
  have h₀ := List.all_eq_true.mp checked a ha
  unfold check at h₀
  have h₁ := kx _ (List.all_eq_true.mp h₀ b hb)
  have h₂ := ku _ (ky _ (List.all_eq_true.mp h₁ c hc))
  have h₃ : wins x y z u v w = true :=
    kw _ (kv _ (kz _ (List.all_eq_true.mp h₂ d hd)))
  simp only [wins, Bool.or_eq_true] at h₃
  rcases h₃ with (h | h) | h
  · obtain ⟨m,hm,hn,h1,h2,h3,h4⟩ := readWin h
    obtain ⟨p,q⟩ := hx.selected m hm
    obtain ⟨r,s⟩ := hw.selected m hn
    exact ⟨m,0,1,2,3,by decide,by decide,by decide,by decide,by decide,by decide,
      p,r,q,s,hy.cross m h1,hz.cross m h2,hu.cross m h3,hv.cross m h4⟩
  · obtain ⟨m,hm,hn,h1,h2,h3,h4⟩ := readWin h
    obtain ⟨p,q⟩ := hy.selected m hm
    obtain ⟨r,s⟩ := hv.selected m hn
    exact ⟨m,0,2,1,3,by decide,by decide,by decide,by decide,by decide,by decide,
      p,r,q,s,hx.cross m h1,hz.cross m h2,flipGuard hf (hu.cross m h3),hw.cross m h4⟩
  · obtain ⟨m,hm,hn,h1,h2,h3,h4⟩ := readWin h
    obtain ⟨p,q⟩ := hz.selected m hm
    obtain ⟨r,s⟩ := hu.selected m hn
    exact ⟨m,0,3,1,2,by decide,by decide,by decide,by decide,by decide,by decide,
      p,r,q,s,hx.cross m h1,hy.cross m h2,flipGuard hf (hv.cross m h3),flipGuard hf (hw.cross m h4)⟩

end FourShore
