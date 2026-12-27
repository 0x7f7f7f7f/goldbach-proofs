import Conjectures.SampleCompression.QuadraticBound.Voting
import Conjectures.SampleCompression.QuadraticBound.Compactness
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.Menu

open SampleCompression.Compactness

variable {X : Type} {H : Set (X → Bool)} {S : Sample X} {p b : ℕ}

def Accurate (M : Finset (X → Bool)) (S : Sample X) : Prop :=
  ∃ q : (X → Bool) → ℝ, (∀ f ∈ M, 0 ≤ q f) ∧ (∑ f ∈ M, q f) = 1 ∧
    ∀ a ∈ S, (3 : ℝ) / 4 ≤ ∑ f ∈ M, if f a.1 = a.2 then q f else 0

theorem Accurate.empirical {M : Finset (X → Bool)} (h : Accurate M S) :
    Voting.Empirical id M.toList S.toList := by
  obtain ⟨q, hq, htotal, point⟩ := h
  intro U sub
  have avg : (3 : ℝ) / 4 * U.length ≤
      ∑ f ∈ M, q f * (Voting.hits id U f : ℝ) := by
    induction U with
    | nil => simp [Voting.hits, Voting.mass]
    | cons a U ih =>
      have ha : a ∈ S := Finset.mem_toList.mp (sub List.mem_cons_self)
      have hu := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have expand (f : X → Bool) :
          q f * (Voting.hits id (a :: U) f : ℝ) =
          (if f a.1 = a.2 then q f else 0) + q f * (Voting.hits id U f : ℝ) := by
        by_cases he : f a.1 = a.2 <;>
          simp [Voting.hits, Voting.mass, Voting.hit, he, mul_add]
      simp only [expand, Finset.sum_add_distrib, List.length_cons, Nat.cast_add,
        Nat.cast_one, mul_add, mul_one]
      rw [add_comm ((3 : ℝ) / 4 * _)]
      exact add_le_add (point a ha) hu
  by_contra bad

  have upper :
      (∑ f ∈ M, q f * (4 * (Voting.hits id U f : ℝ) + 1)) ≤
        ∑ f ∈ M, q f * (3 * (U.length : ℝ)) := by
    apply Finset.sum_le_sum
    intro f hf
    have gap : 4 * Voting.hits id U f + 1 ≤ 3 * U.length :=
      Nat.succ_le_of_lt (lt_of_not_ge (fun hg =>
        bad ⟨f, Finset.mem_toList.mpr hf, hg⟩))
    apply mul_le_mul_of_nonneg_left _ (hq f hf)
    exact_mod_cast gap
  simp only [mul_add, mul_one, mul_left_comm (q _) (4 : ℝ),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htotal, one_mul] at upper
  linarith only [avg, upper]

noncomputable section

def carrier : Voting.Records X ≃ Sample X where
  toFun A := ⟨A.order, A.nodup⟩
  invFun T := Voting.Records.ofList T.toList
  left_inv A := by
    apply Voting.Records.ext
    intro z
    change z ∈ (⟨A.order, A.nodup⟩ : Sample X).toList ↔ A.contains z
    rw [Finset.mem_toList]
    exact A.mem_order z
  right_inv T := by
    apply Finset.ext
    intro z
    exact (Voting.Records.mem_ofList T.toList z).trans Finset.mem_toList

theorem mem_carrier (A : Voting.Records X) (z : X × Bool) :
    z ∈ carrier A ↔ A.contains z :=
  A.mem_order z

theorem card_carrier (A : Voting.Records X) : (carrier A).card = A.order.length := rfl

def word (b : ℕ) : {w : List Bool // w.length = b} ≃ Bits b where
  toFun w i := w.val.get (Fin.cast w.property.symm i)
  invFun z := ⟨List.ofFn z, List.length_ofFn⟩
  left_inv := by
    rintro ⟨w, rfl⟩
    apply Subtype.ext
    exact List.ofFn_get w
  right_inv z := by
    funext i
    exact List.get_ofFn z (Fin.cast List.length_ofFn.symm i)

def transmit (m : Voting.Message X) (hb : m.bits.length = b) : Message X b :=
  (carrier m.kept, word b ⟨m.bits, hb⟩)

def receive (m : Message X b) : Voting.Message X :=
  ⟨carrier.symm m.1, ((word b).symm m.2).val⟩

theorem receive_transmit (m : Voting.Message X) (hb : m.bits.length = b) :
    receive (transmit m hb) = m := by
  unfold transmit receive
  simp only [Equiv.symm_apply_apply]

abbrev Rule (X : Type) := Set X → Finset (X → Bool)

def rows (M : Rule X) (P : X → Prop) : List (X → Bool) := (M {x | P x}).toList

def decoder (M : Rule X) (b : ℕ) : Decoder X b :=
  fun m => Voting.decode id (rows M) (receive m)

theorem valid_transmit {M : Rule X} {m : Voting.Message X}
    (fit : Voting.Fits S.toList p p m)
    (correct : ∀ a ∈ S.toList, Voting.decode id (rows M) m a.1 = a.2) :
    Valid (p + 8 * p) (decoder M (Voting.width p p)) S (transmit m fit.2.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact Finset.mem_toList.mp (fit.1 a ((mem_carrier _ _).mp ha))
  · exact (card_carrier _).le.trans fit.2.1
  · intro a ha
    unfold decoder
    rw [receive_transmit]
    exact correct a (Finset.mem_toList.mpr ha)

def HasMenus (H : Set (X → Bool)) (p : ℕ) : Prop :=
  ∃ M : Rule X, ∀ S : Sample X, Realizable H S → S.Nonempty →
    ∃ P : Finset X, (∀ x ∈ P, ∃ y, (x, y) ∈ S) ∧ P.card ≤ p ∧
      (M P).card ≤ 2 ^ p ∧ Accurate (M P) S

private theorem label_seed {P : Finset X} (hr : Realizable H S)
    (sub : ∀ x ∈ P, ∃ y, (x, y) ∈ S) :
    ∃ L : List (Voting.Record X), L ⊆ S.toList ∧ L.length = P.card ∧
      Voting.domain L = (fun x => x ∈ P) := by
  obtain ⟨f, _, hf⟩ := hr
  refine ⟨P.toList.map (fun x => (x, f x)), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy⟩ := sub x (Finset.mem_toList.mp hx)
    have eq : f x = y := hf (x, y) hy
    exact Finset.mem_toList.mpr (eq.symm ▸ hy)
  · rw [List.length_map, Finset.length_toList]
  · funext x
    apply propext
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz, he⟩ := List.mem_map.mp hy
      have eq : z = x := congrArg (fun t : X × Bool => t.1) he
      exact eq ▸ Finset.mem_toList.mp hz
    · intro hx
      exact ⟨f x, List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩⟩

theorem HasMenus.compressible (h : HasMenus H p) :
    Compressible H (9 * p) (26 * p) := by
  have hk : 9 * p = p + 8 * p := by omega
  have hb : 26 * p = Voting.width p p := by unfold Voting.width; omega
  rw [hk, hb]
  obtain ⟨M, hm⟩ := h
  refine compressible_iff_decoder.mpr ⟨decoder M _, ?_⟩
  intro S hr
  by_cases hn : S.Nonempty
  · obtain ⟨P, sub, hp, size, law⟩ := hm S hr hn
    obtain ⟨L, hL, len, dom⟩ := label_seed hr sub
    have ok : Voting.Empirical id (rows M (Voting.domain L)) S.toList := by
      rw [dom]
      exact law.empirical
    have cap : (rows M (Voting.domain L)).length ≤ 2 ^ p := by
      rw [dom, rows, Finset.length_toList]
      exact size
    obtain ⟨m, fit, correct⟩ :=
      Voting.unordered_compression id (rows M) hL (len.le.trans hp) ok cap
    exact ⟨_, valid_transmit fit correct⟩
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hn
    exact ⟨(∅, fun _ => false), by simp [Valid]⟩

section FiniteDomain

variable [Finite X]

def firstRows (H : Set (X → Bool)) (rank : (X → Bool) → ℕ) : Rule X := by
  classical
  exact fun P => H.toFinite.toFinset.filter fun f =>
    ∀ g ∈ H, (∀ x ∈ P, f x = g x) → rank f ≤ rank g

theorem mem_firstRows {rank : (X → Bool) → ℕ} {P : Set X} {f : X → Bool} :
    f ∈ firstRows H rank P ↔
      f ∈ H ∧ ∀ g ∈ H, (∀ x ∈ P, f x = g x) → rank f ≤ rank g := by
  simp only [firstRows, Finset.mem_filter, Set.Finite.mem_toFinset]

theorem firstRows_unique {rank : (X → Bool) → ℕ} (inj : Set.InjOn rank H)
    (P : Set X) {h : X → Bool} (hh : h ∈ H) :
    ∃! f, f ∈ firstRows H rank P ∧ ∀ x ∈ P, f x = h x := by
  classical
  let cell := H.toFinite.toFinset.filter fun g => ∀ x ∈ P, g x = h x
  have mem (g : X → Bool) : g ∈ cell ↔ g ∈ H ∧ ∀ x ∈ P, g x = h x := by
    simp only [cell, Finset.mem_filter, Set.Finite.mem_toFinset]
  have hn : cell.Nonempty := ⟨h, (mem h).mpr ⟨hh, fun _ _ => rfl⟩⟩
  obtain ⟨f, hf, low⟩ := Finset.exists_min_image cell rank hn
  obtain ⟨hfH, agree⟩ := (mem f).mp hf
  refine ⟨f, ⟨mem_firstRows.mpr ⟨hfH, ?_⟩, agree⟩, ?_⟩
  · intro g hg eq
    exact low g ((mem g).mpr ⟨hg, fun x hx => (eq x hx).symm.trans (agree x hx)⟩)
  · rintro g ⟨hgm, hg⟩
    obtain ⟨hgH, hi⟩ := mem_firstRows.mp hgm
    exact inj hgH hfH (le_antisymm
      (hi f hfH fun x hx => (hg x hx).trans (agree x hx).symm)
      (low g ((mem g).mpr ⟨hgH, hg⟩)))

theorem firstRows_card {rank : (X → Bool) → ℕ} (inj : Set.InjOn rank H) (P : Finset X) :
    (firstRows H rank P).card ≤ 2 ^ P.card := by
  classical
  let M := firstRows H rank P
  let trace : ↥M → (↥P → Bool) := fun f x => f.val x.val
  have uniq : Function.Injective trace := by
    intro f g he
    obtain ⟨hf, lf⟩ := mem_firstRows.mp f.property
    obtain ⟨hg, lg⟩ := mem_firstRows.mp g.property
    have agree (x : X) (hx : x ∈ P) : f.val x = g.val x := congrFun he ⟨x, hx⟩
    apply Subtype.ext
    apply inj hf hg
    exact le_antisymm (lf _ hg agree) (lg _ hf fun x hx => (agree x hx).symm)
  have bound := Fintype.card_le_of_injective trace uniq
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at bound
  exact bound

def HasSeeds (H : Set (X → Bool)) (p : ℕ) : Prop :=
  ∃ rank : (X → Bool) → ℕ, Set.InjOn rank H ∧
    ∀ S : Sample X, Realizable H S → S.Nonempty →
      ∃ P : Finset X, (∀ x ∈ P, ∃ y, (x, y) ∈ S) ∧ P.card ≤ p ∧
        Accurate (firstRows H rank P) S

theorem HasSeeds.menus (h : HasSeeds H p) : HasMenus H p := by
  obtain ⟨rank, inj, seed⟩ := h
  refine ⟨firstRows H rank, ?_⟩
  intro S hr hn
  obtain ⟨P, sub, hp, law⟩ := seed S hr hn
  exact ⟨P, sub, hp, (firstRows_card inj P).trans (Nat.pow_le_pow_right (by decide) hp), law⟩

end FiniteDomain

theorem of_local_menus
    (h : ∀ A : Finset X, HasMenus (restrict H A) p) :
    Compressible H (9 * p) (26 * p) :=
  of_finite_restrictions fun A => (h A).compressible

def VCAtMost (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ S, Shattered H S → S.card ≤ d

theorem VCAtMost.on_finite {d : ℕ} (hv : VCAtMost H d) (A : Finset X) :
    VCAtMost (restrict H A) d := by
  intro S hs
  let e : ↥A ↪ X := Function.Embedding.subtype (· ∈ A)
  have hs' : Shattered H (S.map e) := by
    intro lab
    obtain ⟨g, ⟨h, hh, rfl⟩, agree⟩ := hs (fun x => lab x.1)
    refine ⟨h, hh, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact agree y hy
  exact (Finset.card_map e).ge.trans (hv _ hs')

def FiniteMenuBound (C : ℕ) : Prop :=
  ∀ (X : Type) [Finite X] (H : Set (X → Bool)) (d : ℕ),
    H.Nonempty → 1 ≤ d → VCAtMost H d → HasMenus H (d ^ 2 * C)

def FiniteSeedBound (C : ℕ) : Prop :=
  ∀ (X : Type) [Finite X] (H : Set (X → Bool)) (d : ℕ),
    H.Nonempty → 1 ≤ d → VCAtMost H d → HasSeeds H (d ^ 2 * C)

theorem FiniteSeedBound.menus {C : ℕ} (h : FiniteSeedBound C) : FiniteMenuBound C :=
  fun Y _ G d hg hd hv => (h Y G d hg hd hv).menus

theorem of_finite_menus {C d : ℕ} (h : FiniteMenuBound C)
    (hh : H.Nonempty) (hd : 1 ≤ d) (hv : VCAtMost H d) :
    Compressible H (9 * (d ^ 2 * C)) (26 * (d ^ 2 * C)) := by
  apply of_local_menus
  intro A
  exact h ↥A (restrict H A) d (restrict_nonempty hh A) hd (hv.on_finite A)

theorem of_exact_dimension {d : ℕ} (hv : VC H d) (hh : H.Nonempty)
    (h : ∀ (Y : Type) [Finite Y] (G : Set (Y → Bool)),
      G.Nonempty → VC G d → HasMenus G p) :
    Compressible H (9 * p) (26 * p) := by
  classical
  obtain ⟨A, ha, hc⟩ := hv.2
  apply of_cofinal_restrictions
  intro D
  let B := D ∪ A
  have vB : VC (restrict H B) d := vc_restrict hv ha hc Finset.subset_union_right
  exact ⟨B, Finset.subset_union_left,
    (h ↥B (restrict H B) (restrict_nonempty hh B) vB).compressible⟩

theorem total_budget (d C : ℕ) :
    9 * (d ^ 2 * C) + 26 * (d ^ 2 * C) = (35 * C) * d ^ 2 := by
  rw [← Nat.add_mul, Nat.mul_comm (d ^ 2), ← Nat.mul_assoc]

theorem quadratic_of_menus
    (hyp : ∃ C : ℕ, 1 ≤ C ∧ FiniteMenuBound C) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (X : Type) (H : Set (X → Bool)) (d : ℕ),
      H.Nonempty → 1 ≤ d → VCAtMost H d →
      ∃ k b, k + b ≤ C * d ^ 2 ∧
        ∃ (compress : Finset (X × Bool) → Finset (X × Bool) × (Fin b → Bool))
          (decode : Finset (X × Bool) × (Fin b → Bool) → X → Bool),
          ∀ S, (∃ h ∈ H, ∀ z ∈ S, h z.1 = z.2) →
            (compress S).1 ⊆ S ∧ (compress S).1.card ≤ k ∧
              ∀ z ∈ S, decode (compress S) z.1 = z.2 := by
  obtain ⟨C, hc, h⟩ := hyp
  refine ⟨35 * C, by omega, ?_⟩
  intro X H d hh hd hv
  exact ⟨_, _, (total_budget d C).le, of_finite_menus h hh hd hv⟩

theorem quadratic_of_seeds {C : ℕ} (h : FiniteSeedBound C)
    (X : Type) (H : Set (X → Bool)) (d : ℕ)
    (hh : H.Nonempty) (hd : 1 ≤ d) (hv : VCAtMost H d) :
    ∃ k b, k + b ≤ (35 * C) * d ^ 2 ∧ Compressible H k b :=
  ⟨_, _, (total_budget d C).le, of_finite_menus h.menus hh hd hv⟩

end
end SampleCompression.Menu
