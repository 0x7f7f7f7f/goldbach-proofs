import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.Compactness

open Filter
universe u

abbrev Sample (X : Type u) := Finset (X × Bool)
abbrev Bits (b : ℕ) := Fin b → Bool
abbrev Message (X : Type u) (b : ℕ) := Sample X × Bits b

abbrev Encoder (X : Type u) (b : ℕ) := Sample X → Message X b

abbrev Decoder (X : Type u) (b : ℕ) := Message X b → X → Bool

variable {X : Type u} {H : Set (X → Bool)} {k b : ℕ}

def Realizable (H : Set (X → Bool)) (S : Sample X) : Prop :=
  ∃ h ∈ H, ∀ z ∈ S, h z.1 = z.2

def Valid (k : ℕ) (dec : Decoder X b) (S : Sample X) (m : Message X b) : Prop :=
  m.1 ⊆ S ∧ m.1.card ≤ k ∧ ∀ z ∈ S, dec m z.1 = z.2

def Compressible (H : Set (X → Bool)) (k b : ℕ) : Prop :=
  ∃ (enc : Encoder X b) (dec : Decoder X b),
    ∀ S, Realizable H S → Valid k dec S (enc S)

theorem compressible_iff_decoder :
    Compressible H k b ↔
      ∃ dec : Decoder X b, ∀ S, Realizable H S → ∃ m, Valid k dec S m := by
  constructor
  · rintro ⟨enc, dec, h⟩
    exact ⟨dec, fun S hs => ⟨enc S, h S hs⟩⟩
  · rintro ⟨dec, h⟩
    classical
    have pick : ∀ S, ∃ m, Realizable H S → Valid k dec S m := by
      intro S
      by_cases hs : Realizable H S
      · obtain ⟨m, hm⟩ := h S hs
        exact ⟨m, fun _ => hm⟩
      · exact ⟨(∅, fun _ => false), fun hr => (hs hr).elim⟩
    exact ⟨fun S => (pick S).choose, dec, fun S => (pick S).choose_spec⟩

theorem of_local_decoders
    (h : ∀ A : Finset X, ∃ dec : Decoder X b, ∀ S : Sample X,
      (∀ z ∈ S, z.1 ∈ A) → Realizable H S → ∃ m, Valid k dec S m) :
    Compressible H k b := by
  classical
  let dec : Finset X → Decoder X b := fun A => (h A).choose
  let U := Ultrafilter.of (atTop : Filter (Finset X))

  have entry (m : Message X b) (x : X) :
      ∃ v : Bool, ∀ᶠ A in U.toFilter, dec A m x = v := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall fun A => ⟨dec A m x, rfl⟩
  let out : Decoder X b := fun m x => (entry m x).choose
  refine compressible_iff_decoder.mpr ⟨out, ?_⟩
  intro S hs

  have agree : ∀ᶠ A in U.toFilter, ∀ T ∈ S.powerset, ∀ w : Bits b, ∀ z ∈ S,
      dec A (T, w) z.1 = out (T, w) z.1 := by
    apply (eventually_all_finset _).mpr
    intro T _
    apply eventually_all.mpr
    intro w
    apply (eventually_all_finset _).mpr
    intro z _
    exact (entry (T, w) z.1).choose_spec
  have large : ∀ᶠ A in U.toFilter, S.image Prod.fst ≤ A :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨A, ha, heq⟩ := (large.and agree).exists
  have supp : ∀ z ∈ S, z.1 ∈ A :=
    fun z hz => ha (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
  obtain ⟨⟨T, w⟩, hT, hk, hrec⟩ := (h A).choose_spec S supp hs
  refine ⟨(T, w), hT, hk, ?_⟩
  intro z hz
  exact (heq T (Finset.mem_powerset.mpr hT) w z hz).symm.trans (hrec z hz)

def restrict (H : Set (X → Bool)) (A : Finset X) : Set (↥A → Bool) :=
  {g | ∃ h ∈ H, (fun x : ↥A => h x.1) = g}

private def incl (A : Finset X) : (↥A × Bool) ↪ (X × Bool) where
  toFun p := (p.1.1, p.2)
  inj' := by
    intro a b hab
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (congrArg (fun p : X × Bool => p.2) hab)

private theorem lift_decoder (A : Finset X) (hc : Compressible (restrict H A) k b) :
    ∃ dec : Decoder X b, ∀ S : Sample X, (∀ z ∈ S, z.1 ∈ A) →
      Realizable H S → ∃ m, Valid k dec S m := by
  classical
  obtain ⟨dec, hdec⟩ := compressible_iff_decoder.mp hc
  let pull : Sample X → Sample ↥A := fun T =>
    T.preimage (incl A) (incl A).injective.injOn
  let lift : Decoder X b := fun m x =>
    if hx : x ∈ A then dec (pull m.1, m.2) ⟨x, hx⟩ else false
  refine ⟨lift, ?_⟩
  rintro S supp ⟨h, hh, hs⟩
  have hr : Realizable (restrict H A) (pull S) := by
    refine ⟨fun x => h x.1, ⟨h, hh, rfl⟩, ?_⟩
    intro z hz
    exact hs (incl A z) (Finset.mem_preimage.mp hz)
  obtain ⟨⟨T, w⟩, hT, hk, hrec⟩ := hdec (pull S) hr
  refine ⟨(T.map (incl A), w), Finset.map_subset_iff_subset_preimage.mpr hT, ?_, ?_⟩
  · exact (Finset.card_map (incl A)).le.trans hk
  · intro z hz
    let p : ↥A × Bool := (⟨z.1, supp z hz⟩, z.2)
    have hp : p ∈ pull S := Finset.mem_preimage.mpr hz
    have back : pull (T.map (incl A)) = T := Finset.preimage_map _ _
    change (if hx : z.1 ∈ A then dec (pull (T.map (incl A)), w) ⟨z.1, hx⟩ else false) = z.2
    rw [dite_eq_left (supp z hz), back]
    exact hrec p hp

theorem of_cofinal_restrictions
    (h : ∀ A : Finset X, ∃ D : Finset X, A ⊆ D ∧ Compressible (restrict H D) k b) :
    Compressible H k b := by
  apply of_local_decoders
  intro A
  obtain ⟨D, hAD, hD⟩ := h A
  obtain ⟨dec, hd⟩ := lift_decoder D hD
  exact ⟨dec, fun S hs => hd S (fun z hz => hAD (hs z hz))⟩

theorem of_finite_restrictions
    (h : ∀ A : Finset X, Compressible (restrict H A) k b) :
    Compressible H k b :=
  of_cofinal_restrictions fun A => ⟨A, Finset.Subset.refl _, h A⟩

theorem of_finite_budget {N : ℕ} (A₀ : Finset X)
    (h : ∀ D : Finset X, A₀ ⊆ D →
      ∃ k b, k + b ≤ N ∧ Compressible (restrict H D) k b) :
    ∃ k b, k + b ≤ N ∧ Compressible H k b := by
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  have large (A : Finset X) : ∀ᶠ D in U.toFilter, A ⊆ D :=
    (eventually_ge_atTop A).filter_mono (Ultrafilter.of_le _)
  have pairs : ∀ᶠ D in U.toFilter, ∃ p : Fin (N+1) × Fin (N+1),
      p.1.val + p.2.val ≤ N ∧ Compressible (restrict H D) p.1.val p.2.val := by
    apply (large A₀).mono
    intro D hD
    obtain ⟨k, b, hkb, hc⟩ := h D hD
    have hk := (Nat.le_add_right k b).trans hkb
    have hb := (Nat.le_add_left b k).trans hkb
    exact ⟨(⟨k, Nat.lt_succ_of_le hk⟩, ⟨b, Nat.lt_succ_of_le hb⟩), hkb, hc⟩
  obtain ⟨p, hp⟩ := Ultrafilter.eventually_exists_iff.mp pairs
  have bound : p.1.val + p.2.val ≤ N := hp.exists.choose_spec.1
  refine ⟨p.1.val, p.2.val, bound, of_cofinal_restrictions ?_⟩
  intro A
  obtain ⟨D, hAD, _, hc⟩ := ((large A).and hp).exists
  exact ⟨D, hAD, hc⟩

def Shattered (H : Set (X → Bool)) (S : Finset X) : Prop :=
  ∀ lab : X → Bool, ∃ h ∈ H, ∀ x ∈ S, h x = lab x

def VC (H : Set (X → Bool)) (d : ℕ) : Prop :=
  (∀ S, Shattered H S → S.card ≤ d) ∧ ∃ S, Shattered H S ∧ S.card = d

theorem restrict_nonempty (hh : H.Nonempty) (D : Finset X) :
    (restrict H D).Nonempty := by
  obtain ⟨h, hh⟩ := hh
  exact ⟨fun x => h x.1, h, hh, rfl⟩

theorem vc_restrict {d : ℕ} (hv : VC H d) {A D : Finset X}
    (ha : Shattered H A) (hc : A.card = d) (had : A ⊆ D) :
    VC (restrict H D) d := by
  classical
  let e : ↥D ↪ X := Function.Embedding.subtype (· ∈ D)
  constructor
  · intro S hs
    have hs' : Shattered H (S.map e) := by
      intro lab
      obtain ⟨g, ⟨h, hh, rfl⟩, hrec⟩ := hs (fun x => lab x.1)
      refine ⟨h, hh, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact hrec y hy
    exact (Finset.card_map e).ge.trans (hv.1 _ hs')
  · let S : Finset ↥D := A.subtype (· ∈ D)
    have hs : S.map e = A := Finset.subtype_map_of_mem (fun _ hx => had hx)
    refine ⟨S, ?_, (Finset.card_map e).symm.trans (hs ▸ hc)⟩
    intro lab
    let ext : X → Bool := fun x => if hx : x ∈ D then lab ⟨x, hx⟩ else false
    obtain ⟨h, hh, hrec⟩ := ha ext
    refine ⟨fun x => h x.1, ⟨h, hh, rfl⟩, ?_⟩
    intro x hx
    have hxa : x.1 ∈ A := Finset.mem_subtype.mp hx
    exact (hrec x.1 hxa).trans (dite_eq_left x.property)

theorem budget_of_finite {d N : ℕ}
    (hf : ∀ (Y : Type u) [Finite Y] (G : Set (Y → Bool)),
      G.Nonempty → VC G d → ∃ k b, k + b ≤ N ∧ Compressible G k b)
    (hh : H.Nonempty) (hv : VC H d) :
    ∃ k b, k + b ≤ N ∧ Compressible H k b := by
  obtain ⟨A, ha, hc⟩ := hv.2
  apply of_finite_budget A
  intro D had
  exact hf ↥D (restrict H D) (restrict_nonempty hh D) (vc_restrict hv ha hc had)

theorem quadratic_of_finite (C : ℕ)
    (hf : ∀ (Y : Type u) [Finite Y] (G : Set (Y → Bool)) (d : ℕ),
      G.Nonempty → 1 ≤ d → VC G d → ∃ k b, k + b ≤ C * d ^ 2 ∧ Compressible G k b)
    (X : Type u) (H : Set (X → Bool)) (d : ℕ)
    (hh : H.Nonempty) (hd : 1 ≤ d) (hv : VC H d) :
    ∃ k b, k + b ≤ C * d ^ 2 ∧
      ∃ (compress : Finset (X × Bool) → Finset (X × Bool) × (Fin b → Bool))
        (decode : Finset (X × Bool) × (Fin b → Bool) → X → Bool),
        ∀ S, (∃ h ∈ H, ∀ z ∈ S, h z.1 = z.2) →
          (compress S).1 ⊆ S ∧ (compress S).1.card ≤ k ∧
            ∀ z ∈ S, decode (compress S) z.1 = z.2 := by
  exact budget_of_finite (N := C * d ^ 2) (fun Y _ G hg => hf Y G d hg hd) hh hv

end SampleCompression.Compactness
