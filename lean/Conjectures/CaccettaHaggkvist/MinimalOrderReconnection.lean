import Mathlib

import Conjectures.CaccettaHaggkvist.CycleExtraction
import Conjectures.CaccettaHaggkvist.TargetOutdegreeSevenWindow
import Conjectures.CaccettaHaggkvist.SinkSccAndBaseCases
import Conjectures.CaccettaHaggkvist.ReturningWalkMidGirthOrderBound
import Conjectures.CaccettaHaggkvist.WeightedHarmonicAndHighGirthOrderBound
import Conjectures.CaccettaHaggkvist.WaveSevenLosslessParentAssembly
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold

noncomputable section
namespace MinRecon
open Finset
open scoped Classical
def T : ℕ → ℝ := fun m => match m with
    | 4 => 2618 / 1000 | 5 => 3414 / 1000 | 6 => 434 / 100 | 7 => 5324 / 1000
    | 8 => 621 / 100 | 9 => 716 / 100 | 10 => 8 | 11 => 88 / 10
    | 12 => 96 / 10 | 13 => 1044 / 100 | 14 => 113 / 10 | 15 => 1215 / 100
    | 16 => 13 | 17 => 1374 / 100 | 18 => 1464 / 100 | 19 => 1555 / 100
    | 20 => 165 / 10 | 21 => 174 / 10 | 22 => 183 / 10 | 23 => 192 / 10
    | 24 => 201 / 10 | 25 => 21 | 26 => 22 | 27 => 2295 / 100
    | 28 => 238 / 10 | 29 => 2465 / 100 | 30 => 255 / 10 | 31 => 2635 / 100
    | _ => 17 / 20 * (m : ℝ)
def cycleOfLength {α : Type} (D : α → α → Prop) (period : ℕ) : Prop :=
    ∃ loop : Fin period → α, Function.Injective loop ∧
      ∀ slot, D (loop slot)
        (loop ⟨(slot.val + 1) % period, Nat.mod_lt _ (Nat.zero_lt_of_lt slot.isLt)⟩)
noncomputable def row {α : Type} [Fintype α] (D : α → α → Prop) (x : α) :=
    Finset.univ.filter (D x)
def walk {α : Type} (D : α → α → Prop) (t : ℕ) (a b : α) : Prop :=
    ∃ h : ℕ → α, h 0 = a ∧ h t = b ∧ ∀ j < t, D (h j) (h (j + 1))
def exactDistance {α : Type} (D : α → α → Prop) (t : ℕ) (a b : α) : Prop :=
    walk D t a b ∧ ∀ s < t, ¬ walk D s a b
def loopless {α : Type} (D : α → α → Prop) : Prop := ∀ x, ¬ D x x
def degreeFloor {α : Type} [Fintype α] (D : α → α → Prop) (r : ℕ) : Prop :=
    ∀ x, r ≤ (row D x).card
def premise {α : Type} [Fintype α] (D : α → α → Prop) (r : ℕ) : Prop :=
    0 < r ∧ loopless D ∧ degreeFloor D r
def ceilingRatio (n r : ℕ) := (n + r - 1) / r
def shortCycle {α : Type} [Fintype α] (D : α → α → Prop) (r : ℕ) : Prop :=
    ∃ m, 2 ≤ m ∧ m ≤ ceilingRatio (Fintype.card α) r ∧ cycleOfLength D m
def firstSubdiagonal : Prop := ∀ (α : Type) [Fintype α] [Nonempty α] (D : α → α → Prop) (k d : ℕ),
    1 ≤ k → 1 ≤ d → d ≤ k + 1 → loopless D → degreeFloor D d →
    (∀ m, 2 ≤ m → m ≤ k → ¬ cycleOfLength D m) → k * d + 1 ≤ Fintype.card α
def restrictedCase {α : Type} [Fintype α] (D : α → α → Prop) (r : ℕ) : Prop :=
    let n := Fintype.card α
    let q := ceilingRatio n r
    let precedingDegreeCost := q * (r - 1)
    let margin := n - precedingDegreeCost
    let layerEnd := q * r
    let nextLength := q + 1
    let costOfNextCycle : Prop := T nextLength * (r : ℝ) ≤ (n : ℝ)
    let someSmallIndegree : Prop := ∃ sink, (Finset.univ.filter (fun src => D src sink)).card < r
    let exits (part : Finset α) := Finset.univ.filter (fun y => y ∉ part ∧ ∃ x ∈ part, D x y)
    let alternateHeads (u v : α) := row D v \ row D u
    let blocksEveryReplacement (v u : α) : Prop :=
      D u v ∧ (alternateHeads u v).Nonempty ∧ ∀ w ∈ alternateHeads u v, exactDistance D (q - 1) w u
    let hitsTwice (Y : Finset α) (x : α) : Prop := 2 ≤ (row D x ∩ Y).card
    let unavoidableLoss : Prop :=
      ∀ Y : Finset α, margin ≤ Y.card → Y.card < n → ∃ x ∉ Y, hitsTwice Y x
    let constantRowSize : Prop := ∀ x, (row D x).card = r
    let mutuallyReachable : Prop := ∀ x y, x = y ∨ ∃ t, 0 < t ∧ walk D t x y
    let asymmetric : Prop := ∀ x y, D x y → ¬ D y x
    let sameOrbit (x y : α) : Prop :=
      ∃ symmetry : Equiv.Perm α, symmetry x = y ∧ ∀ a b, (D (symmetry a) (symmetry b) ↔ D a b)
    let admitsBipartition : Prop := ∃ f : α → Bool, ∀ x y, D x y → f x ≠ f y
    let largeStableSet : Prop :=
      ∃ stable : Finset α, (∀ x ∈ stable, ∀ y ∈ stable, x ≠ y → ¬ D x y) ∧ q + 2 ≤ 2 * stable.card
    let smallSeparator : Prop :=
      ∃ part : Finset α, part.Nonempty ∧ part ∪ exits part ≠ Finset.univ ∧ (exits part).card < r
    let fourthLayer : Prop := 3 * r < n → n ≤ 4 * r → 100000 * r < 28866 * n
    let thirdLayer : Prop :=
      n ≤ 3 * r → 10000 * r < 3465 * n ∧ someSmallIndegree
    premise D r → 8 ≤ r → constantRowSize → mutuallyReachable → asymmetric →
    (¬ ∀ x y, sameOrbit x y) → ¬ admitsBipartition → ¬ cycleOfLength D 3 → largeStableSet → smallSeparator →
    3 ≤ q → q ≤ r - 2 → precedingDegreeCost + 2 ≤ n → n ≤ layerEnd → fourthLayer → thirdLayer →
    cycleOfLength D nextLength → costOfNextCycle →
    (∀ v, ∃ u, blocksEveryReplacement v u) → unavoidableLoss → shortCycle D r
def residualClaim : Prop := ∀ (α : Type) [Fintype α] [Nonempty α] (D : α → α → Prop) (r : ℕ),
    restrictedCase D r
def Bad (r n : ℕ) := ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (D : α → α → Prop),
  Fintype.card α = n ∧ premise D r ∧ ¬shortCycle D r

end MinRecon
end

namespace MinRecon
open Conjectures.CaccettaHaggkvist
open scoped Classical

private theorem around {α : Type} [Fintype α] {D : α → α → Prop} {r : ℕ}
    (hp : premise D r) {v x y : α} (hv : D v y) (hx : D x v)
    {s : ℕ} (p : walk D s y x) :
    ∃ l, 2 ≤ l ∧ l ≤ s+2 ∧ cycleOfLength D l := by
  let _ : Nonempty α := ⟨v⟩
  obtain ⟨f,f0,fs,edges⟩ := p
  have extd : walk D (s+1) v x := by
    refine ⟨fun i => Nat.casesOn i v f,rfl,fs,?_⟩
    intro j hj
    cases j with
    | zero => change D v (f 0); rwa [f0]
    | succ i => exact edges i (by omega)
  obtain ⟨l,hl,hu,_,hc⟩ := (CycleExtraction 0 α D hp.2.1).2 x v (s+1) hx extd
  exact ⟨l,hl,hu,hc⟩

theorem redirectCycle {α : Type} [Fintype α] (D R : α → α → Prop) (r : ℕ)
    (hp : premise D r) (hb : ¬shortCycle D r) (v : α)
    (edges : ∀ x y, R x y → D x v ∧ D v y)
    (m : ℕ) (hm : 2 ≤ m) (up : m ≤ ceilingRatio (Fintype.card α) r)
    (cy : cycleOfLength (fun x y => D x y ∨ R x y) m) :
    ∃ x y, R x y ∧ exactDistance D (ceilingRatio (Fintype.card α) r - 1) y x := by
  let q := ceilingRatio (Fintype.card α) r
  change m ≤ q at up
  obtain ⟨f,hf,he⟩ := cy
  have pos : 0 < m := by omega
  let z (i : ℕ) := f ⟨i % m, Nat.mod_lt _ pos⟩
  have arc (i : ℕ) : D (z i) (z (i+1)) ∨ R (z i) (z (i+1)) := by
    have h := he ⟨i % m,Nat.mod_lt _ pos⟩
    simpa only [z, Nat.mod_add_mod] using h
  have ex : ∃ i : Fin m, R (z i.val) (z (i.val+1)) := by
    by_contra! no
    apply hb
    refine ⟨m,hm,up,f,hf,?_⟩
    intro j
    have h := (arc j.val).resolve_right (no j)
    simpa only [z,Nat.mod_eq_of_lt j.isLt,Fin.eta] using h
  obtain ⟨i,hi⟩ := ex
  obtain ⟨hx,hy⟩ := edges _ _ hi
  let w (j : ℕ) := z (i.val+1+j)
  have last : w (m-1) = z i.val := by
    unfold w
    rw [show i.val + 1 + (m-1) = i.val + m by omega]
    simp [z]
  have long {b : α} (h : D b v) (k : ℕ) (p : walk D k (z (i.val+1)) b) : q ≤ k+1 := by
    obtain ⟨l,hl,hu,hc⟩ := around hp hy h p
    have bad : ¬ l ≤ q := fun hle => hb ⟨l,hl,hle,hc⟩
    omega
  have old (j : ℕ) (hj : j < m-1) : D (w j) (w (j+1)) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases arc (i.val+1+j) with h|h
      · exact h
      have b : D (w j) v := (edges _ _ h).1
      have t := long b j ⟨w,rfl,rfl,fun k hk => ih k hk (by omega)⟩
      omega
  have p : walk D (m-1) (z (i.val+1)) (z i.val) := ⟨w,rfl,last,old⟩
  have hq := long hx (m-1) p
  have eq : q-1 = m-1 := by omega
  refine ⟨_,_,hi,?_⟩
  change exactDistance D (q-1) _ _
  rw [eq]
  exact ⟨p,fun k hk h => by have := long hx k h; omega⟩
end MinRecon

namespace MinRecon
open Finset Conjectures.CaccettaHaggkvist
open scoped Classical

-- Below the first subdiagonal the ceiling cannot exceed r-2.
private theorem numeric {α : Type} [Fintype α] [Nonempty α] (D : α → α → Prop)
    (r : ℕ) (base : firstSubdiagonal) (hr : 7 ≤ r) (hp : premise D r)
    (hb : ¬shortCycle D r) :
    let n := Fintype.card α
    let q := ceilingRatio n r
    8 ≤ r ∧ 3 ≤ q ∧ q ≤ r-2 ∧ n ≤ q*r := by
  let n := Fintype.card α
  let q := ceilingRatio n r
  have rp := hp.1
  have small : r < n := by
    obtain ⟨x⟩ := ‹Nonempty α›
    have h := card_le_univ (insert x (row D x))
    rw [card_insert_of_notMem (by simp [row,hp.2.1 x])] at h
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (hp.2.2 x)) h
  have lower : n ≤ q*r := by
    have b : n+r-1 < (q+1)*r := Nat.div_lt_iff_lt_mul rp |>.mp (Nat.lt_succ_self q)
    rw [add_mul,one_mul] at b
    omega
  have two : 2 ≤ q := (Nat.le_div_iff_mul_le rp).mpr (by omega)
  have dense : 2*r < n := by
    by_contra! t
    exact hb ⟨2,le_rfl,two,(SinkSccAndBaseCases α D r hp).2.2 t⟩
  have three : 3 ≤ q := (Nat.le_div_iff_mul_le rp).mpr (by omega)
  have thin : q ≤ r-2 := by
    by_contra! t
    have u := base α D q r (by omega) rp (by omega) hp.2.1 hp.2.2
      (fun m hm le h => hb ⟨m,hm,le,h⟩)
    change q*r+1 ≤ n at u
    omega
  refine ⟨?_,three,thin,lower⟩
  by_contra! h
  have er : r = 7 := by omega
  have bound : n ≤ 77 := by rw [er] at lower thin; omega
  have low : 15 ≤ n := by omega
  subst r
  exact hb (TargetOutdegreeSevenWindow α D hp low bound)

private theorem simple_arc {α : Type} [Fintype α] [Nonempty α] {D : α → α → Prop} {r : ℕ}
    (hp : premise D r) (hb : ¬shortCycle D r)
    (three : 3 ≤ ceilingRatio (Fintype.card α) r) : ∀ x y, D x y → ¬D y x := by
  intro x y h k
  have back : walk D 1 y x := by
    refine ⟨fun i => if i = 0 then y else x,rfl,rfl,?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    exact k
  obtain ⟨m,hl,hu,_,cy⟩ := (CycleExtraction 0 α D hp.2.1).2 _ _ _ h back
  exact hb ⟨m,hl,by omega,cy⟩

-- Apply the two verified girth estimates with constant vertex weight one.
private theorem nextCost {α : Type} [Fintype α] [Nonempty α] {D : α → α → Prop} {r : ℕ}
    (hp : premise D r) (hb : ¬shortCycle D r)
    (three : 3 ≤ ceilingRatio (Fintype.card α) r) :
    T (ceilingRatio (Fintype.card α) r + 1) * (r : ℝ) ≤ (Fintype.card α : ℝ) := by
  let m := ceilingRatio (Fintype.card α) r + 1
  have four : 4 ≤ m := Nat.succ_le_succ three
  have few : ∀ k, 2 ≤ k → k < m → ¬cycleOfLength D k :=
    fun k hk lt c => hb ⟨k,hk,Nat.le_of_lt_succ lt,c⟩
  have deg (x : α) : (r : ℝ) ≤ ∑ _ ∈ row D x, (1:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hp.2.2 x
  have pos : (0:ℝ) < r := by exact_mod_cast hp.1
  have bound : T m * (r : ℝ) ≤ ∑ _ : α, (1:ℝ) := by
    by_cases mid : 6 ≤ m ∧ m ≤ 16
    · exact ReturningWalkMidGirthOrderBound α D (fun _ => 1) r m hp.2.1
        (fun _ => zero_lt_one) pos deg mid.1 mid.2 few
    exact WeightedHarmonicAndHighGirthOrderBound.2.2 α D (fun _ => 1) r m hp.2.1
      (fun _ => zero_lt_one) pos deg (by omega) few
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using bound
end MinRecon

noncomputable section
namespace MinRecon
open Finset
open scoped Classical

variable {α : Type} [Fintype α]

private theorem memRedRow (D : α → α → Prop) (x y : α) : y ∈ row D x ↔ D x y := by
  simp [row]

private theorem noBackEdge (D : α → α → Prop) (r : ℕ) (hp : premise D r)
    (hb : ¬shortCycle D r) (h3 : 3 ≤ ceilingRatio (Fintype.card α) r)
    (x v : α) (hx : D x v) : ¬ D v x := by
  intro hv
  have hne : x ≠ v := by rintro rfl; exact hp.2.1 x hx
  let f : Fin 2 → α := fun i => if i = 0 then x else v
  apply hb
  refine ⟨2, le_rfl, by omega, f, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [f, hne, hne.symm]
  · intro i
    fin_cases i
    · exact hx
    · exact hv

private theorem deleteRedirect (D : α → α → Prop) (r : ℕ) (hp : premise D r)
    (hb : ¬shortCycle D r) (hs : ∀ x, (row D x).card = r)
    (hm : ∀ m < Fintype.card α, ¬Bad r m)
    (h3 : 3 ≤ ceilingRatio (Fintype.card α) r) (v : α)
    (R : α → α → Prop)
    (hne : ∀ x, D x v → ∃ y, R x y ∧ ¬D x y)
    (hvia : ∀ x y, R x y → D x v ∧ D v y) :
    ∃ m, 2 ≤ m ∧ m ≤ ceilingRatio (Fintype.card α) r ∧
      cycleOfLength (fun x y => D x y ∨ R x y) m := by
  let β := {x : α // x ≠ v}
  have hlt : Fintype.card β < Fintype.card α :=
    Fintype.card_subtype_lt (p := fun x => x ≠ v) (x := v) (fun h => h rfl)
  have : Nonempty β := by
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (row D v).card by rw [hs]; exact hp.1)
    refine ⟨⟨w, ?_⟩⟩
    rintro rfl
    exact hp.2.1 _ (mem_filter.mp hw).2
  let E : β → β → Prop := fun x y => D x y ∨ R x y
  have hl : loopless E := by
    rintro x (hx | hx)
    · exact hp.2.1 x hx
    · obtain ⟨a, b⟩ := hvia x x hx
      exact noBackEdge D r hp hb h3 x v a b
  have hf : degreeFloor E r := by
    intro x
    let S := (row E x).image (fun y : β => (y : α))
    have incl (y : α) (hy : y ≠ v) (hy' : D x y ∨ R x y) : y ∈ S :=
      mem_image.mpr ⟨⟨y, hy⟩, (memRedRow E x _).mpr hy', rfl⟩
    have old (y : α) (hy : y ∈ row D x) (hv : y ≠ v) : y ∈ S :=
      incl y hv (Or.inl (mem_filter.mp hy).2)
    have cardS : S.card ≤ (row E x).card := card_image_le
    apply le_trans _ cardS
    by_cases hx : D x v
    · obtain ⟨w, hw, hn⟩ := hne x hx
      have wn : w ≠ v := by rintro rfl; exact hn hx
      have ww : w ∉ (row D x).erase v := fun h => hn (mem_filter.mp (mem_erase.mp h).2).2
      have hv : v ∈ row D x := mem_filter.mpr ⟨mem_univ _, hx⟩
      have sub : insert w ((row D x).erase v) ⊆ S := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact incl _ wn (Or.inr hw)
        · exact old _ (mem_erase.mp hy).2 (mem_erase.mp hy).1
      have t := card_le_card sub
      rwa [card_insert_of_notMem ww, card_erase_add_one hv, hs] at t
    · have sub : row D x ⊆ S := by
        intro y hy
        apply old y hy
        rintro rfl
        exact hx (mem_filter.mp hy).2
      have t := card_le_card sub
      rwa [hs] at t
  have sc : shortCycle E r := by
    by_contra hn
    exact hm _ hlt ⟨β, inferInstance, inferInstance, E, rfl, ⟨hp.1, hl, hf⟩, hn⟩
  obtain ⟨m, h2, hq, f, inj, hstep⟩ := sc
  have hq' : ceilingRatio (Fintype.card β) r ≤ ceilingRatio (Fintype.card α) r :=
    Nat.div_le_div_right (by omega)
  exact ⟨m, h2, hq.trans hq', (fun i => (f i : α)), Subtype.val_injective.comp inj, hstep⟩

theorem blocksEvery [Nonempty α] (D : α → α → Prop) (r : ℕ) (hp : premise D r)
    (hb : ¬shortCycle D r) (hs : ∀ x, (row D x).card = r)
    (hm : ∀ m < Fintype.card α, ¬Bad r m)
    (h3 : 3 ≤ ceilingRatio (Fintype.card α) r) (v : α) :
    ∃ u, D u v ∧ (row D v \ row D u).Nonempty ∧
      ∀ w ∈ row D v \ row D u, exactDistance D (ceilingRatio (Fintype.card α) r - 1) w u := by
  by_contra h
  let R := fun x y => D x v ∧ y ∈ row D v \ row D x ∧
    ¬exactDistance D (ceilingRatio (Fintype.card α) r - 1) y x
  have via : ∀ x y, R x y → D x v ∧ D v y := fun _ _ t =>
    ⟨t.1, (mem_filter.mp (mem_sdiff.mp t.2.1).1).2⟩
  have extra (x : α) (hx : D x v) : ∃ y, R x y ∧ ¬D x y := by
    have hne : (row D v \ row D x).Nonempty := by
      apply sdiff_nonempty.mpr
      intro sub
      have e := eq_of_subset_of_card_le sub (by rw [hs, hs])
      have hv : v ∈ row D x := mem_filter.mpr ⟨mem_univ _, hx⟩
      rw [← e] at hv
      exact hp.2.1 v (mem_filter.mp hv).2
    by_contra hn
    refine h ⟨x, hx, hne, fun w hw => ?_⟩
    by_contra hd
    exact hn ⟨w, ⟨hx, hw, hd⟩, fun hxw =>
      (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _, hxw⟩)⟩
  obtain ⟨m, lo, up, cy⟩ := deleteRedirect D r hp hb hs hm h3 v R extra via
  obtain ⟨x, y, hR, hd⟩ := redirectCycle D R r hp hb v via m lo up cy
  exact hR.2.2 hd

end MinRecon
end

namespace MinRecon
open Finset
open scoped Classical

theorem strongly {α : Type} [Fintype α] [Nonempty α] (D : α → α → Prop) (r : ℕ)
    (hp : premise D r) (hb : ¬shortCycle D r) (hm : ∀ m < Fintype.card α, ¬ Bad r m) :
    ∀ x y, x = y ∨ ∃ t, 0 < t ∧ walk D t x y := by
  obtain ⟨S, ⟨w, hw⟩, closed, reach⟩ :=
    (Conjectures.CaccettaHaggkvist.SinkSccAndBaseCases α D r hp).1
  have hall : S = univ := by
    apply S.eq_univ_of_card
    refine (card_le_univ S).eq_or_lt.resolve_right ?_
    intro hlt
    let E (x y : S) := D x y
    apply hm S.card hlt
    refine ⟨S, inferInstance, ⟨⟨w, hw⟩⟩, E, Fintype.card_coe S,
      ⟨hp.1, fun x => hp.2.1 x, ?_⟩, ?_⟩
    · intro x
      have sub : row D x ⊆ (row E x).image Subtype.val := by
        intro y hy
        have hxy := (mem_filter.mp hy).2
        exact mem_image.mpr ⟨⟨y, closed x x.property y hxy⟩,
          mem_filter.mpr ⟨mem_univ _, hxy⟩, rfl⟩
      exact (hp.2.2 x).trans ((card_le_card sub).trans card_image_le)
    · rintro ⟨m, hm', hq, f, hf, he⟩
      have hle : ceilingRatio (Fintype.card S) r ≤ ceilingRatio (Fintype.card α) r := by
        unfold ceilingRatio
        rw [Fintype.card_coe]
        exact Nat.div_le_div_right (by omega)
      exact hb ⟨m, hm', hq.trans hle, Subtype.val ∘ f, Subtype.val_injective.comp hf, he⟩
  intro x y
  exact reach x (hall.symm ▸ mem_univ x) y (hall.symm ▸ mem_univ y)

theorem thin {α : Type} [Fintype α] [Nonempty α] (D : α → α → Prop) (r : ℕ)
    (hp : premise D r) (hb : ¬shortCycle D r) :
    ∃ E : α → α → Prop, premise E r ∧ ¬shortCycle E r ∧ ∀ x, (row E x).card = r := by
  choose S hsub hc using fun x => Finset.exists_subset_card_eq (hp.2.2 x)
  let E (x y : α) := y ∈ S x
  have sub (x y : α) (h : E x y) : D x y := (mem_filter.mp (hsub x h)).2
  have he (x : α) : (row E x).card = r := by
    rw [show row E x = S x by ext y; simp [row, E], hc]
  refine ⟨E, ⟨hp.1, fun x h => hp.2.1 x (sub x x h), fun x => (he x).ge⟩, ?_, he⟩
  rintro ⟨m, hm, hq, f, hf, h⟩
  exact hb ⟨m, hm, hq, f, hf, fun i => sub _ _ (h i)⟩

end MinRecon

namespace MinRecon
open Finset
open scoped Classical

theorem loss {α : Type} [Fintype α] [Nonempty α] (D : α → α → Prop) (r : ℕ)
    (hr : 8 ≤ r) (hp : premise D r) (hb : ¬shortCycle D r)
    (hprev : ∀ m, ¬ Bad (r-1) m) :
    let n := Fintype.card α
    let q := ceilingRatio n r
    q*(r-1)+2 ≤ n ∧ ∀ Y : Finset α, n-q*(r-1) ≤ Y.card → Y.card < n →
      ∃ x ∉ Y, 2 ≤ (row D x ∩ Y).card := by
  let n := Fintype.card α
  let q := ceilingRatio n r
  have hits : ∀ Y : Finset α, n-q*(r-1) ≤ Y.card → Y.card < n →
      ∃ x ∉ Y, 2 ≤ (row D x ∩ Y).card := by
    intro Y hm hy
    by_contra! h
    let S := Yᶜ
    let E (x y : S) := D x y
    have cs : Fintype.card S = n - Y.card := by
      rw [Fintype.card_coe, card_compl]
    have hs : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    apply hprev (Fintype.card S)
    refine ⟨S, inferInstance, hs, E, rfl, ⟨by omega, fun x => hp.2.1 x, ?_⟩, ?_⟩
    · intro x
      have sub : row D x \ Y ⊆ (row E x).image Subtype.val := by
        intro y hy'
        obtain ⟨he, hn⟩ := mem_sdiff.mp hy'
        refine mem_image.mpr ⟨⟨y, mem_compl.mpr hn⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        exact (mem_filter.mp he).2
      have hl := (card_le_card sub).trans card_image_le
      have hu := h x (mem_compl.mp x.property)
      have hd := hp.2.2 x
      have he := card_sdiff_add_card_inter (row D x) Y
      omega
    · rintro ⟨m, hm', hq, f, hf, hf'⟩
      have hle : ceilingRatio (Fintype.card S) (r-1) ≤ q := by
        rw [ceilingRatio, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
        omega
      exact hb ⟨m, hm', hq.trans hle, Subtype.val ∘ f, Subtype.val_injective.comp hf, hf'⟩
  refine ⟨?_, hits⟩
  change q*(r-1)+2 ≤ n
  by_contra! h
  obtain ⟨v⟩ := ‹Nonempty α›
  have hv : r ≤ n := (hp.2.2 v).trans (card_le_univ _)
  obtain ⟨x, _, hx⟩ := hits {v} (by rw [card_singleton]; omega) (by rw [card_singleton]; omega)
  have he := card_le_card (inter_subset_right (s₁ := row D x) (s₂ := ({v} : Finset α)))
  rw [card_singleton] at he
  omega

end MinRecon

namespace MinRecon
open scoped Classical
open Conjectures.CaccettaHaggkvist

private theorem structural {α : Type} [Fintype α] [Nonempty α]
    (D : α → α → Prop) (r : ℕ) (hr : 8 ≤ r) (hp : premise D r)
    (hb : ¬shortCycle D r) (h3 : 3 ≤ ceilingRatio (Fintype.card α) r) :
    let n := Fintype.card α
    let q := ceilingRatio n r
    let someSmallIndegree : Prop := ∃ sink, (Finset.univ.filter (fun src => D src sink)).card < r
    let exits (part : Finset α) := Finset.univ.filter (fun y => y ∉ part ∧ ∃ x ∈ part, D x y)
    let sameOrbit (x y : α) : Prop :=
      ∃ symmetry : Equiv.Perm α, symmetry x = y ∧ ∀ a b, (D (symmetry a) (symmetry b) ↔ D a b)
    let admitsBipartition : Prop := ∃ f : α → Bool, ∀ x y, D x y → f x ≠ f y
    let largeStableSet : Prop :=
      ∃ stable : Finset α, (∀ x ∈ stable, ∀ y ∈ stable, x ≠ y → ¬ D x y) ∧ q + 2 ≤ 2 * stable.card
    let smallSeparator : Prop :=
      ∃ part : Finset α, part.Nonempty ∧ part ∪ exits part ≠ Finset.univ ∧ (exits part).card < r
    let fourthLayer : Prop := 3 * r < n → n ≤ 4 * r → 100000 * r < 28866 * n
    let thirdLayer : Prop :=
      n ≤ 3 * r → 10000 * r < 3465 * n ∧ someSmallIndegree
    (¬ ∀ x y, sameOrbit x y) ∧ ¬ admitsBipartition ∧ largeStableSet ∧ smallSeparator ∧
      fourthLayer ∧ thirdLayer := by
  dsimp only
  have h2 : ¬ cycleOfLength D 2 := fun hc => hb ⟨2, le_rfl, le_trans (by decide) h3, hc⟩
  have ht : ¬ cycleOfLength D 3 := fun hc => hb ⟨3, by decide, h3, hc⟩
  refine ⟨fun horb => hb (VertexTransitiveElimination α D r hp horb), ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    obtain ⟨m, hm, _, hmr, hcy⟩ :=
      (FullBipartiteGirthAndSeymourSpirkl.2.1 α D f r hp.2.1 hf hp.1 hp.2.2).1
    exact hb ⟨m, hm, (Nat.le_div_iff_mul_le hp.1).mpr (by omega), hcy⟩
  · by_contra hsmall
    let q := ceilingRatio (Fintype.card α) r
    apply hb
    apply TopHompe.finish (A := D) (a := (q+1)/2) (r := r) (fun H => MidHompe.critical H)
      hp.1 hp.2.1 hp.2.2
    · intro S hs
      have h : ¬ q + 2 ≤ 2 * S.card := fun hl => hsmall ⟨S, hs, hl⟩
      omega
    · change 2 * ((q+1)/2) ≤ q+1
      omega
  · by_contra! hconn
    exact hb (HighOutConnectivityElimination α D r hp hconn)
  · intro hbig _
    have h4 : 4 ≤ ceilingRatio (Fintype.card α) r :=
      (Nat.le_div_iff_mul_le hp.1).mpr (by omega)
    by_contra! hd
    rcases FourCycleDensityThreshold α D r hp hd with hc | hc | hc
    · exact h2 hc
    · exact ht hc
    · exact hb ⟨4, by decide, h4, hc⟩
  · intro hn
    constructor
    · by_contra! hd
      exact (HknFlagAlgebraTriangleThreshold α D r hp hd).elim h2 ht
    · by_contra! hall
      exact (WaveSevenLosslessParentAssembly.1 α D r hp hall hn).elim h2 ht

end MinRecon

namespace MinRecon
open Finset
open scoped Classical

private theorem consequence (base : firstSubdiagonal) (res : residualClaim)
    (V : Type) [Fintype V] [Nonempty V] (G : V → V → Prop) (d : ℕ)
    (d8 : 8 ≤ d) (prem : premise G d) : shortCycle G d := by
  by_contra fail
  -- Minimize degree first, then order. The degree seven case serves as a base.
  have someBad : ∃ r : ℕ, 7 ≤ r ∧ ∃ n, Bad r n :=
    ⟨d,by omega,Fintype.card V,V,inferInstance,inferInstance,G,rfl,prem,fail⟩
  let r := Nat.find someBad
  have h7 : 7 ≤ r := (Nat.find_spec someBad).1
  have atR : ∃ n, Bad r n := (Nat.find_spec someBad).2
  obtain ⟨α,fi,ne,A,sz,pa,ba⟩ := Nat.find_spec atR
  have minimal : ∀ m < Fintype.card α, ¬ Bad r m := by
    intro m hm
    rw [sz] at hm
    exact Nat.find_min atR hm
  obtain ⟨D,hp,hb,reg⟩ := thin A r pa ba
  obtain ⟨hr,h3,band,upper⟩ := numeric D r base h7 hp hb
  have previous : ∀ m, ¬ Bad (r-1) m := by
    intro m h
    exact Nat.find_min someBad (show r-1 < r by omega) ⟨by omega,m,h⟩
  obtain ⟨margin,losses⟩ := loss D r hr hp hb previous
  have connected := strongly D r hp hb minimal
  have orient := simple_arc hp hb h3
  have noTriangle : ¬cycleOfLength D 3 := fun c => hb ⟨3,by decide,h3,c⟩
  obtain ⟨orbit,bip,stable,cut,dense4,dense3⟩ := structural D r hr hp hb h3
  let q := ceilingRatio (Fintype.card α) r
  have block := blocksEvery D r hp hb reg minimal h3
  -- One blocked replacement supplies the missing cycle at the next length.
  have next : cycleOfLength D (q+1) := by
    obtain ⟨v⟩ := ne
    obtain ⟨u,hu,⟨w,hw⟩,dist⟩ := block v
    have hstep : D v w := (mem_filter.mp (mem_sdiff.mp hw).1).2
    obtain ⟨m,hm,bl,cy⟩ := around hp hstep hu (dist w hw).1
    have above : ¬m ≤ q := fun le => hb ⟨m,hm,le,cy⟩
    change m ≤ q-1+2 at bl
    have e : m = q+1 := by omega
    exact e ▸ cy
  exact hb (res α D r hp hr reg connected orient orbit bip noTriangle stable cut
    h3 band margin upper dense4 dense3 next (nextCost hp hb h3) block losses)
end MinRecon

theorem Conjectures.CaccettaHaggkvist.MinimalOrderReconnection : (by
  classical
  let T : ℕ → ℝ := fun m => match m with
    | 4 => 2618 / 1000 | 5 => 3414 / 1000 | 6 => 434 / 100 | 7 => 5324 / 1000
    | 8 => 621 / 100 | 9 => 716 / 100 | 10 => 8 | 11 => 88 / 10
    | 12 => 96 / 10 | 13 => 1044 / 100 | 14 => 113 / 10 | 15 => 1215 / 100
    | 16 => 13 | 17 => 1374 / 100 | 18 => 1464 / 100 | 19 => 1555 / 100
    | 20 => 165 / 10 | 21 => 174 / 10 | 22 => 183 / 10 | 23 => 192 / 10
    | 24 => 201 / 10 | 25 => 21 | 26 => 22 | 27 => 2295 / 100
    | 28 => 238 / 10 | 29 => 2465 / 100 | 30 => 255 / 10 | 31 => 2635 / 100
    | _ => 17 / 20 * (m : ℝ)
  let cycleOfLength {α : Type} (D : α → α → Prop) (period : ℕ) : Prop :=
    ∃ loop : Fin period → α, Function.Injective loop ∧
      ∀ slot, D (loop slot)
        (loop ⟨(slot.val + 1) % period, Nat.mod_lt _ (Nat.zero_lt_of_lt slot.isLt)⟩)
  let row {α : Type} [Fintype α] (D : α → α → Prop) (x : α) :=
    Finset.univ.filter (D x)
  let walk {α : Type} (D : α → α → Prop) (t : ℕ) (a b : α) : Prop :=
    ∃ h : ℕ → α, h 0 = a ∧ h t = b ∧ ∀ j < t, D (h j) (h (j + 1))
  let exactDistance {α : Type} (D : α → α → Prop) (t : ℕ) (a b : α) : Prop :=
    walk D t a b ∧ ∀ s < t, ¬ walk D s a b
  let loopless {α : Type} (D : α → α → Prop) : Prop := ∀ x, ¬ D x x
  let degreeFloor {α : Type} [Fintype α] (D : α → α → Prop) (r : ℕ) : Prop :=
    ∀ x, r ≤ (row D x).card
  let premise {α : Type} [Fintype α] (D : α → α → Prop) (r : ℕ) : Prop :=
    0 < r ∧ loopless D ∧ degreeFloor D r
  let ceilingRatio (n r : ℕ) := (n + r - 1) / r
  let shortCycle {α : Type} [Fintype α] (D : α → α → Prop) (r : ℕ) : Prop :=
    ∃ m, 2 ≤ m ∧ m ≤ ceilingRatio (Fintype.card α) r ∧ cycleOfLength D m
  let firstSubdiagonal : Prop := ∀ (α : Type) [Fintype α] [Nonempty α] (D : α → α → Prop) (k d : ℕ),
    1 ≤ k → 1 ≤ d → d ≤ k + 1 → loopless D → degreeFloor D d →
    (∀ m, 2 ≤ m → m ≤ k → ¬ cycleOfLength D m) → k * d + 1 ≤ Fintype.card α
  let restrictedCase {α : Type} [Fintype α] (D : α → α → Prop) (r : ℕ) : Prop :=
    let n := Fintype.card α
    let q := ceilingRatio n r
    let precedingDegreeCost := q * (r - 1)
    let margin := n - precedingDegreeCost
    let layerEnd := q * r
    let nextLength := q + 1
    let costOfNextCycle : Prop := T nextLength * (r : ℝ) ≤ (n : ℝ)
    let someSmallIndegree : Prop := ∃ sink, (Finset.univ.filter (fun src => D src sink)).card < r
    let exits (part : Finset α) := Finset.univ.filter (fun y => y ∉ part ∧ ∃ x ∈ part, D x y)
    let alternateHeads (u v : α) := row D v \ row D u
    let blocksEveryReplacement (v u : α) : Prop :=
      D u v ∧ (alternateHeads u v).Nonempty ∧ ∀ w ∈ alternateHeads u v, exactDistance D (q - 1) w u
    let hitsTwice (Y : Finset α) (x : α) : Prop := 2 ≤ (row D x ∩ Y).card
    let unavoidableLoss : Prop :=
      ∀ Y : Finset α, margin ≤ Y.card → Y.card < n → ∃ x ∉ Y, hitsTwice Y x
    let constantRowSize : Prop := ∀ x, (row D x).card = r
    let mutuallyReachable : Prop := ∀ x y, x = y ∨ ∃ t, 0 < t ∧ walk D t x y
    let asymmetric : Prop := ∀ x y, D x y → ¬ D y x
    let sameOrbit (x y : α) : Prop :=
      ∃ symmetry : Equiv.Perm α, symmetry x = y ∧ ∀ a b, (D (symmetry a) (symmetry b) ↔ D a b)
    let admitsBipartition : Prop := ∃ f : α → Bool, ∀ x y, D x y → f x ≠ f y
    let largeStableSet : Prop :=
      ∃ stable : Finset α, (∀ x ∈ stable, ∀ y ∈ stable, x ≠ y → ¬ D x y) ∧ q + 2 ≤ 2 * stable.card
    let smallSeparator : Prop :=
      ∃ part : Finset α, part.Nonempty ∧ part ∪ exits part ≠ Finset.univ ∧ (exits part).card < r
    let fourthLayer : Prop := 3 * r < n → n ≤ 4 * r → 100000 * r < 28866 * n
    let thirdLayer : Prop :=
      n ≤ 3 * r → 10000 * r < 3465 * n ∧ someSmallIndegree
    premise D r → 8 ≤ r → constantRowSize → mutuallyReachable → asymmetric →
    (¬ ∀ x y, sameOrbit x y) → ¬ admitsBipartition → ¬ cycleOfLength D 3 → largeStableSet → smallSeparator →
    3 ≤ q → q ≤ r - 2 → precedingDegreeCost + 2 ≤ n → n ≤ layerEnd → fourthLayer → thirdLayer →
    cycleOfLength D nextLength → costOfNextCycle →
    (∀ v, ∃ u, blocksEveryReplacement v u) → unavoidableLoss → shortCycle D r
  let residualClaim : Prop := ∀ (α : Type) [Fintype α] [Nonempty α] (D : α → α → Prop) (r : ℕ),
    restrictedCase D r
  exact firstSubdiagonal → residualClaim →
    ∀ (α : Type) [Fintype α] [Nonempty α] (D : α → α → Prop) (r : ℕ),
      8 ≤ r → premise D r → shortCycle D r) := by
  exact MinRecon.consequence
