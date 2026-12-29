import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Index
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Group.TypeTags.Hom

/- 有限指数与连通分支。用取值于 ℚ/ℤ 的特征检验有界指数的交换商，得到连通分支判据。 -/

section
noncomputable section
namespace WeilNormalization
variable {J : Type} [Group J]

def fi (G H : Subgroup J) : Prop :=
  ∃ C : Finset J, ∀ g ∈ G, ∃ c ∈ C, g*c⁻¹ ∈ H
def conn (G : Subgroup J) : Subgroup J :=
  G ⊓ ⨅ H : {H : Subgroup J // fi G H}, H.val
def cen (G : Subgroup J) : Subgroup J :=
  G ⊓ Subgroup.centralizer (G : Set J)
def der (G : Subgroup J) : Subgroup J :=
  Subgroup.closure {x : J | ∃ a ∈ G, ∃ b ∈ G, x = a*b*a⁻¹*b⁻¹}

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization

variable {J : Type} [Group J] {G H K : Subgroup J}

theorem fi_of_finite_range {A : Type} (f : G → A) (h : Set.Finite (Set.range f))
    (hf : ∀ x y : G, f x = f y → (x : J) * (y : J)⁻¹ ∈ H) : fi G H := by
  classical
  have : Finite (Set.range f) := h.to_subtype
  choose r hr using (fun z : Set.range f => show ∃ y : G, f y = z.1 from z.2)
  have hs := Set.finite_range (fun z => (r z : J))
  refine ⟨hs.toFinset, fun x hx => ?_⟩
  let z : Set.range f := ⟨f ⟨x, hx⟩, Set.mem_range_self _⟩
  exact ⟨r z, hs.mem_toFinset.mpr ⟨z, rfl⟩, hf ⟨x, hx⟩ (r z) (hr z).symm⟩

theorem fi_iff_relIndex : fi G H ↔ H.relIndex G ≠ 0 := by
  rw [Subgroup.relIndex, Subgroup.index_ne_zero_iff_finite]
  constructor
  · rintro ⟨B, hB⟩
    have h : ∀ q : G ⧸ H.subgroupOf G, ∃ c : B, (q.out : J)⁻¹ * (c : J)⁻¹ ∈ H := by
      intro q
      obtain ⟨c, hc, h⟩ := hB _ (G.inv_mem q.out.2)
      exact ⟨⟨c, hc⟩, h⟩
    choose c hc using h
    apply Finite.of_injective c
    intro q r he
    have hq := hc q
    rw [he] at hq
    have hh : (q.out : J)⁻¹ * (r.out : J) ∈ H := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using
        H.mul_mem hq (H.inv_mem (hc r))
    have hqr : q.out⁻¹ * r.out ∈ H.subgroupOf G := hh
    exact (QuotientGroup.out_eq' q).symm.trans
      ((QuotientGroup.eq.mpr hqr).trans (QuotientGroup.out_eq' r))
  · intro h
    apply fi_of_finite_range (fun g : G => (QuotientGroup.mk g⁻¹ : G ⧸ H.subgroupOf G))
      (Set.toFinite _)
    intro x y he
    have hh := QuotientGroup.eq.mp he
    rw [inv_inv] at hh
    exact hh

theorem fi_trans (h₁ : fi G H) (h₂ : fi H K) : fi G K :=
  fi_iff_relIndex.mpr (Subgroup.relIndex_ne_zero_trans
    (fi_iff_relIndex.mp h₂) (fi_iff_relIndex.mp h₁))

theorem fi_pow (h : fi G H) : ∃ m : ℕ, 0 < m ∧ ∀ x ∈ G, x ^ m ∈ H := by
  refine ⟨(H.relIndex G).factorial, Nat.factorial_pos _, fun x hx => ?_⟩
  exact (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (fi_iff_relIndex.mp h) hx
    (fun _ h₁ h₂ => Nat.dvd_factorial h₁ h₂)).1

theorem fi_restrict (h : fi G H) (hKG : K ≤ G) : fi K H :=
  let ⟨B, hB⟩ := h
  ⟨B, fun x hx => hB x (hKG hx)⟩

theorem fi_inf_self (h : fi G H) : fi G (G ⊓ H) := by
  rw [fi_iff_relIndex, inf_comm, Subgroup.inf_relIndex_right]
  exact fi_iff_relIndex.mp h

theorem conn_sub (G : Subgroup J) : conn G ≤ G := inf_le_left

theorem conn_le (G H : Subgroup J) (h : fi G H) : conn G ≤ H :=
  inf_le_right.trans (iInf_le (fun K : {K : Subgroup J // fi G K} => K.val) ⟨H, h⟩)

theorem conn_mono (h : G ≤ H) : conn G ≤ conn H :=
  le_inf ((conn_sub G).trans h) (le_iInf fun K => conn_le G K.val (fi_restrict K.2 h))

theorem finite_of_fi (h : fi G H) (hs : Set.Finite ((H ⊓ G : Subgroup J) : Set J)) :
    Set.Finite (G : Set J) := by
  have : Finite (H ⊓ G : Subgroup J) := hs.to_subtype
  have hcard : Nat.card G ≠ 0 := by
    rw [← H.relIndex_mul_card G]
    exact mul_ne_zero (fi_iff_relIndex.mp h) Nat.card_pos.ne'
  have : Finite G := Nat.finite_of_card_ne_zero hcard
  exact Set.finite_coe_iff.mp this

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization

variable {J : Type} [Group J] {C D S N : Subgroup J}

theorem finite_S_inter_N (hfi : fi N D)
    (hfin : Set.Finite ((D ⊓ S : Subgroup J) : Set J)) :
    Set.Finite ((S ⊓ N : Subgroup J) : Set J) :=
  finite_of_fi (fi_restrict hfi inf_le_right) (hfin.subset fun _ hx => ⟨hx.1, hx.2.1⟩)

theorem cen_comm (C : Subgroup J) :
    ∀ a ∈ conn (cen C), ∀ x ∈ conn (cen C), Commute a x := by
  intro a ha x hx
  exact Subgroup.mem_centralizer_iff.mp (conn_sub (cen C) hx).2 a (conn_sub (cen C) ha).1

theorem cen_der_le (hd : D ≤ C)
    (hdec : ∀ x ∈ C, ∃ a ∈ conn (cen C), x*a⁻¹ ∈ D) : cen D ≤ cen C := by
  intro y hy
  refine ⟨hd hy.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro x hx
  obtain ⟨a, ha, hxa⟩ := hdec x hx
  have h₁ : Commute (x * a⁻¹) y := Subgroup.mem_centralizer_iff.mp hy.2 _ hxa
  have h₂ : Commute y a :=
    Subgroup.mem_centralizer_iff.mp (conn_sub (cen C) ha).2 _ (hd hy.1)
  simpa only [inv_mul_cancel_right] using (h₁.mul_left h₂.symm).eq

theorem finite_cen_D (hd : D ≤ C)
    (hdec : ∀ x ∈ C, ∃ a ∈ conn (cen C), x*a⁻¹ ∈ D)
    (hfin : Set.Finite ((D ⊓ conn (cen C) : Subgroup J) : Set J))
    (hfi : fi (cen D) (conn (cen D))) : Set.Finite (cen D : Set J) := by
  apply finite_of_fi hfi
  exact hfin.subset fun _ hx => ⟨hx.2.1, conn_mono (cen_der_le hd hdec) hx.1⟩

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization
open scoped commutatorElement

variable {J : Type} [Group J] {C D K : Subgroup J}

theorem der_eq_commutator (C : Subgroup J) : der C = ⁅C, C⁆ := by
  rw [der, Subgroup.commutator_def]
  exact congrArg Subgroup.closure (Set.ext fun x => by
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩)

theorem mem_der_iff (g : C) : (g : J) ∈ der C ↔ Group.Abelianization.of g = 1 := by
  rw [der_eq_commutator, ← C.map_subtype_commutator, ← Group.Abelianization.ker_of]
  exact Subgroup.mem_map_iff_mem C.subtype_injective

theorem conn_le_of_fi (h : fi K C) : conn K ≤ conn C :=
  le_inf (conn_le K C h) (le_iInf fun H => conn_le K H.val (fi_trans h H.2))

theorem conn_annihilates_finite {A : Type} [Group A] (f : K →* A)
    (h : Set.Finite (Set.range f)) (x : K) (hx : (x : J) ∈ conn K) : f x = 1 := by
  have hfi : fi K (f.ker.map K.subtype) := by
    apply fi_of_finite_range f h
    intro u v huv
    refine ⟨u * v⁻¹, ?_, rfl⟩
    change f (u * v⁻¹) = 1
    rw [map_mul, map_inv, huv, mul_inv_cancel]
  obtain ⟨y, hy, he⟩ := conn_le _ _ hfi hx
  exact (K.subtype_injective (show K.subtype y = K.subtype x from he)) ▸
    (MonoidHom.mem_ker.mp hy)

theorem conn_annihilates_bounded {A : Type} [CommGroup A] (f : K →* A)
    {m : ℕ} (hm : 0 < m) (hpow : ∀ g, f g ^ m = 1)
    (x : K) (hx : (x : J) ∈ conn K) : f x = 1 := by
  change Additive.ofMul (f x) = 0
  apply CharacterModule.eq_zero_of_character_apply
  intro χ
  let w := AddMonoidHom.toMultiplicativeRight
    (show Additive A →+ AddCircle (1 : ℚ) from χ)
  have hfin : Set.Finite (Set.range (w.comp f)) := by
    apply ((AddCircle.finite_torsion (1 : ℚ) hm).image Multiplicative.ofAdd).subset
    rintro _ ⟨g, rfl⟩
    refine ⟨(w (f g)).toAdd, ?_, rfl⟩
    change m • (w (f g)).toAdd = 0
    rw [← toAdd_pow, ← map_pow, hpow, map_one, toAdd_one]
  exact conn_annihilates_finite (w.comp f) hfin x hx

theorem component_eq (hc : fi ⊤ C) (hd : D = der C) (hconn : conn D = D)
    (hDK : D ≤ K) (hpow : ∃ m : ℕ, 0 < m ∧ ∀ x ∈ K, x ^ m ∈ D) :
    conn K = D := by
  refine le_antisymm ?_ (hconn.ge.trans (conn_mono hDK))
  subst D
  obtain ⟨m, hm, hp⟩ := hpow
  let R := K ⊓ C
  have hR : fi K R := fi_inf_self (fi_restrict hc le_top)
  let r : R →* C := Subgroup.inclusion inf_le_right
  let f : R →* Group.Abelianization C := Group.Abelianization.of.comp r
  have hf : ∀ g, f g ^ m = 1 := by
    intro g
    rw [← map_pow]
    exact (mem_der_iff (r (g ^ m))).mp (hp g g.2.1)
  intro x hx
  let y : R := ⟨x, conn_le K R hR hx⟩
  exact (mem_der_iff (r y)).mpr
    (conn_annihilates_bounded f hm hf y (conn_le_of_fi hR hx))

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization

variable {J W Q : Type} [Group J] [Group W] [Group Q]

theorem fi_iff_finite (η : W →* J) (q : J →* Q) :
    fi η.range q.ker ↔ Set.Finite (Set.range fun w => q (η w)) := by
  constructor
  · rintro ⟨B, hB⟩
    refine (B.finite_toSet.image q).subset ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨b, hb, he⟩ := hB _ (show η w ∈ η.range from ⟨w, rfl⟩)
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at he
    exact ⟨b, hb, he.symm⟩
  · intro h
    apply fi_of_finite_range (fun x : η.range => q x)
    · apply h.subset
      rintro _ ⟨⟨x, w, rfl⟩, rfl⟩
      exact ⟨w, rfl⟩
    · intro x y he
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      exact he

theorem comm_quotient (N : Subgroup J) [N.Normal] (hc : der ⊤ ≤ N) :
    ∀ a b : J ⧸ N, a * b = b * a := by
  rw [der_eq_commutator] at hc
  exact isMulCommutative_iff.mp
    (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hc)

end WeilNormalization
end
end
