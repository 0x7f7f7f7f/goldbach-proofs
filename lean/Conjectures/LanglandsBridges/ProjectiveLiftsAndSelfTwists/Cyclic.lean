import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/- 循环商上的提升与紧性。可分闭包和代数闭包上的自同构群使用同一 Krull 拓扑。 -/

section
noncomputable section
namespace PL

variable {G D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem locally_constant_uniform (f : G → D) (hl : IsLocallyConstant f) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ ∀ x u : G, u ∈ V → f (x*u) = f x := by
  let W : Set (G × G) := {p | f (p.1 * p.2) = f p.1}
  have hW : IsOpen W := by
    have hf : IsLocallyConstant (fun p : G × G => (f (p.1 * p.2), f p.1)) :=
      (hl.comp_continuous continuous_mul).prodMk (hl.comp_continuous continuous_fst)
    exact hf {p : D × D | p.1 = p.2}
  have hsub : Set.univ ×ˢ {(1 : G)} ⊆ W := by
    rintro ⟨x, u⟩ ⟨_, hu⟩
    change u = 1 at hu
    change f (x*u) = f x
    rw [hu, mul_one]
  obtain ⟨V, U, _, hU, hV, h₁, h⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hsub
  refine ⟨U, hU, h₁ rfl, fun x u hu => ?_⟩
  exact h (show (x,u) ∈ V ×ˢ U from ⟨hV trivial, hu⟩)

variable [TotallyDisconnectedSpace G] [T2Space G]

theorem locally_constant_factor (c : G → G → D)
    (hl : IsLocallyConstant (Function.uncurry c)) :
    ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧
      ∀ x y u v : G, u ∈ U → v ∈ U → c (x*u) (y*v) = c x y := by
  obtain ⟨V, hV, h₁, hf⟩ := locally_constant_uniform _ hl
  let W := (fun u : G => (u, (1 : G))) ⁻¹' V ∩ (fun u : G => ((1 : G), u)) ⁻¹' V
  have hW : IsOpen W :=
    (hV.preimage (continuous_id.prodMk continuous_const)).inter
      (hV.preimage (continuous_const.prodMk continuous_id))
  obtain ⟨U, hU⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW ⟨h₁, h₁⟩
  refine ⟨U.toSubgroup, U.isNormal', U.toOpenSubgroup.isOpen, ?_⟩
  intro x y u v hu hv
  have h₂ : c (x*u) (y*v) = c (x*u) y := by
    have h : c (x*u*1) (y*v) = c (x*u) y := hf (x*u,y) (1,v) (hU hv).2
    rwa [mul_one] at h
  have h₃ : c (x*u) (y*1) = c x y := hf (x,y) (u,1) (hU hu).1
  rw [h₂, ← h₃, mul_one]

theorem locally_constant_pair {E : Type} (H : Subgroup G) (hH : IsClosed (H : Set G))
    (c : G → G → D) (hl : IsLocallyConstant (Function.uncurry c))
    (b : H → E) (hlb : IsLocallyConstant b) :
    ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧
      (∀ x y u v : G, u ∈ U → v ∈ U → c (x*u) (y*v) = c x y) ∧
      (∀ x u : H, (u : G) ∈ U → b (x*u) = b x) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨U, _, hU, hc⟩ := locally_constant_factor _ hl
  obtain ⟨V, hV, h₁, hb⟩ := locally_constant_uniform _ hlb
  obtain ⟨W, hW, he⟩ := isOpen_induced_iff.mp hV
  have hw : (1 : G) ∈ W := by rw [← he] at h₁; exact h₁
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.inter hW) ⟨U.one_mem, hw⟩
  refine ⟨N.toSubgroup, N.isNormal', N.toOpenSubgroup.isOpen, ?_, ?_⟩
  · exact fun x y u v hu hv => hc x y u v (hN hu).1 (hN hv).1
  · intro x u hu
    apply hb
    rw [← he]
    exact (hN hu).2

end PL
end
end

section
noncomputable section
namespace PL.Cyclic

variable {G k : Type} [Group G] [Field k] {H : Subgroup G}
  {c : G → G → kˣ} {b : H → kˣ}

theorem correction [IsAlgClosed k] {e : ℕ} (he : 0 < e) (u : kˣ) :
    ∃ z : kˣ, z ^ e = u := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u : k) he
  have hr' : r ≠ 0 := by
    intro h
    rw [h, zero_pow he.ne'] at hr
    exact u.ne_zero hr.symm
  exact ⟨Units.mk0 r hr', Units.ext hr⟩

theorem power_sequence (t : G)
    (hc : ∀ x y z, c x y * c (x*y) z = c y z * c x (y*z))
    (hb : ∀ x y : H, b (x*y) = b x * b y * c x y) :
    ∃ q : ℕ → kˣ, q 0 = b 1 ∧
      ∀ m n : ℕ, q (m+n) = q m * q n * c (t^m) (t^n) := by
  have h₁ (x : G) : c x 1 = c 1 1 := by
    have h := hc x 1 1
    simp only [mul_one] at h
    exact mul_right_cancel h
  have hb₁ : b 1 * c 1 1 = 1 := by
    have h := hb 1 1
    rw [mul_one, Subgroup.coe_one, mul_assoc] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  let q (n : ℕ) : kˣ := Nat.rec (b 1) (fun i z => z * c (t^i) t) n
  have hs (n : ℕ) : q (n+1) = q n * c (t^n) t := rfl
  have hz : q 0 = b 1 := rfl
  refine ⟨q, hz, ?_⟩
  intro m n
  induction n with
  | zero => rw [Nat.add_zero, hz, pow_zero, h₁, mul_assoc, hb₁, mul_one]
  | succ n ih =>
    rw [← Nat.add_assoc, hs (m+n), ih, pow_add, mul_assoc (q m * q n), hc, hs n, pow_succ]
    ac_rfl

theorem compatible_powers [Finite G] [IsAlgClosed k] (t : G)
    (hc : ∀ x y z, c x y * c (x*y) z = c y z * c x (y*z))
    (hb : ∀ x y : H, b (x*y) = b x * b y * c x y) :
    ∃ q : ℕ → kˣ, (∀ m n : ℕ, q (m+n) = q m * q n * c (t^m) (t^n)) ∧
      ∀ (m : ℕ) (hm : t ^ m ∈ H), q m = b ⟨t ^ m, hm⟩ := by
  classical
  have hpos : ∃ i : ℕ, 0 < i ∧ t ^ i ∈ H :=
    ⟨orderOf t, orderOf_pos t, by rw [pow_orderOf_eq_one]; exact H.one_mem⟩
  let e := Nat.find hpos
  have he : 0 < e ∧ t ^ e ∈ H := Nat.find_spec hpos
  obtain ⟨p, hp₀, hp⟩ := power_sequence t hc hb
  obtain ⟨z, hz⟩ := correction he.1 (b ⟨t ^ e, he.2⟩ / p e)
  let q (m : ℕ) := z ^ m * p m
  have hq (m n : ℕ) : q (m+n) = q m * q n * c (t^m) (t^n) := by
    dsimp only [q]
    rw [pow_add, hp]
    ac_rfl
  have hqe : q e = b ⟨t ^ e, he.2⟩ := by
    dsimp only [q]
    rw [hz, div_mul_cancel]
  refine ⟨q, hq, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst m
      have hsub : (⟨t ^ 0, hm⟩ : H) = 1 := Subtype.ext (pow_zero t)
      rw [hsub]
      dsimp only [q]
      rw [pow_zero, one_mul, hp₀]
    have hem : e ≤ m := Nat.find_min' hpos ⟨Nat.pos_of_ne_zero hm0, hm⟩
    have hpow : t ^ e * t ^ (m-e) = t ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hem]
    have hrem : t ^ (m-e) ∈ H := (H.mul_mem_cancel_left he.2).mp (hpow.symm ▸ hm)
    have hlt : m - e < m := Nat.sub_lt (Nat.pos_of_ne_zero hm0) he.1
    calc
      q m = q (e + (m-e)) := congrArg q (Nat.add_sub_of_le hem).symm
      _ = b ⟨t ^ e, he.2⟩ * b ⟨t ^ (m-e), hrem⟩ * c (t^e) (t^(m-e)) := by
        rw [hq, hqe, ih (m-e) hlt hrem]
      _ = b (⟨t ^ e, he.2⟩ * ⟨t ^ (m-e), hrem⟩) := (hb _ _).symm
      _ = b ⟨t ^ m, hm⟩ := congrArg b (Subtype.ext hpow)

end PL.Cyclic
end
end

section
noncomputable section
namespace PL

variable {G k : Type} [Group G] [Field k]

namespace Cyclic

variable {H : Subgroup G} {t : G} {c : G → G → kˣ} {b : H → kˣ} {q : ℕ → kˣ}

def times (c : G → G → kˣ) (x y : G × kˣ) : G × kˣ :=
  (x.1 * y.1, x.2 * y.2 * c x.1 y.1)

def inH (b : H → kˣ) (x : H) : G × kˣ := (x, b x)

def inP (t : G) (q : ℕ → kˣ) (m : ℕ) : G × kˣ := (t ^ m, q m)

theorem times_assoc (hc : ∀ x y z, c x y * c (x*y) z = c y z * c x (y*z))
    (x y z : G × kˣ) :
    times c (times c x y) z = times c x (times c y z) := by
  refine Prod.ext (mul_assoc x.1 y.1 z.1) ?_
  dsimp only [times]
  calc
    _ = x.2 * y.2 * z.2 * (c x.1 y.1 * c (x.1*y.1) z.1) := by ac_rfl
    _ = _ := by rw [hc]; ac_rfl

theorem inH_mul (hb : ∀ x y : H, b (x*y) = b x * b y * c x y) (x y : H) :
    inH b (x*y) = times c (inH b x) (inH b y) :=
  Prod.ext rfl (hb x y)

theorem inP_add (hq : ∀ m n : ℕ, q (m+n) = q m * q n * c (t^m) (t^n)) (m n : ℕ) :
    inP t q (m+n) = times c (inP t q m) (inP t q n) :=
  Prod.ext (pow_add t m n) (hq m n)

theorem agree_le (hc : ∀ x y z, c x y * c (x*y) z = c y z * c x (y*z))
    (hb : ∀ x y : H, b (x*y) = b x * b y * c x y)
    (hq : ∀ m n : ℕ, q (m+n) = q m * q n * c (t^m) (t^n))
    (hmatch : ∀ (m : ℕ) (hm : t ^ m ∈ H), q m = b ⟨t ^ m, hm⟩)
    (x y : H) (m n : ℕ) (hmn : n ≤ m) (he : (x:G) * t ^ m = (y:G) * t ^ n) :
    times c (inH b x) (inP t q m) = times c (inH b y) (inP t q n) := by
  have hxy : (x:G) * t ^ (m-n) = (y:G) := by
    apply mul_right_cancel (b := t ^ n)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]
    exact he
  have hr : t ^ (m-n) ∈ H := (H.mul_mem_cancel_left x.property).mp (hxy.symm ▸ y.property)
  have hp : inP t q (m-n) = inH b ⟨t ^ (m-n), hr⟩ := Prod.ext rfl (hmatch _ hr)
  have hy : x * (⟨t ^ (m-n), hr⟩ : H) = y := Subtype.ext hxy
  have hw : inP t q m = times c (inP t q (m-n)) (inP t q n) := by
    rw [← inP_add hq, Nat.sub_add_cancel hmn]
  rw [hw, hp, ← times_assoc hc, ← inH_mul hb, hy]

theorem normal_section (hc : ∀ x y z, c x y * c (x*y) z = c y z * c x (y*z))
    (hb : ∀ x y : H, b (x*y) = b x * b y * c x y)
    (hq : ∀ m n : ℕ, q (m+n) = q m * q n * c (t^m) (t^n))
    (hmatch : ∀ (m : ℕ) (hm : t ^ m ∈ H), q m = b ⟨t ^ m, hm⟩)
    (ht : ∀ g : G, ∃ h : H, ∃ m : ℕ, g = (h:G) * t ^ m) :
    ∃ R : G → G × kˣ, (∀ g, (R g).1 = g) ∧
      ∀ (h : H) (m : ℕ), R ((h:G) * t ^ m) = times c (inH b h) (inP t q m) := by
  choose a j hj using ht
  let R (g : G) := times c (inH b (a g)) (inP t q (j g))
  refine ⟨R, fun g => (hj g).symm, ?_⟩
  intro h m
  let g := (h:G) * t ^ m
  rcases le_total m (j g) with hm | hm
  · exact agree_le hc hb hq hmatch _ _ _ _ hm (hj g).symm
  · exact (agree_le hc hb hq hmatch _ _ _ _ hm (hj g)).symm

theorem section_mul (hc : ∀ x y z, c x y * c (x*y) z = c y z * c x (y*z))
    (hb : ∀ x y : H, b (x*y) = b x * b y * c x y)
    (hq : ∀ m n : ℕ, q (m+n) = q m * q n * c (t^m) (t^n))
    (hmatch : ∀ (m : ℕ) (hm : t ^ m ∈ H), q m = b ⟨t ^ m, hm⟩)
    (ht : ∀ g : G, ∃ h : H, ∃ m : ℕ, g = (h:G) * t ^ m)
    (hn : H.Normal)
    (hcon : ∀ h h' : H, t * (h:G) = (h':G) * t → b h * c t h = b h' * c h' t)
    (R : G → G × kˣ)
    (hr : ∀ (h : H) (m : ℕ), R ((h:G) * t ^ m) = times c (inH b h) (inP t q m))
    (x y : G) : R (x*y) = times c (R x) (R y) := by
  have hh (h : H) (g : G) : R ((h:G) * g) = times c (inH b h) (R g) := by
    obtain ⟨h', m, rfl⟩ := ht g
    rw [← mul_assoc, ← Subgroup.coe_mul, hr, hr, inH_mul hb, times_assoc hc]
  have h₁ (g : G) : R (t * g) = times c (inP t q 1) (R g) := by
    obtain ⟨h, m, rfl⟩ := ht g
    let h' : H := ⟨t * (h:G) * t⁻¹, hn.conj_mem _ h.property t⟩
    have he : t * (h:G) = (h':G) * t := (inv_mul_cancel_right _ _).symm
    have hc' : times c (inP t q 1) (inH b h) = times c (inH b h') (inP t q 1) := by
      apply Prod.ext
      · simpa only [times, inP, inH, pow_one] using he
      · dsimp only [times, inP, inH]
        rw [pow_one, mul_assoc, hcon h h' he, ← mul_assoc, mul_comm (q 1)]
    have hpow : t * t ^ m = t ^ (1 + m) := by rw [pow_add, pow_one]
    rw [← mul_assoc, he, mul_assoc, hpow, hr, hr, inP_add hq,
      ← times_assoc hc (inP t q 1), hc', times_assoc hc]
  have hp (m : ℕ) (g : G) : R (t ^ m * g) = times c (inP t q m) (R g) := by
    induction m with
    | zero =>
      have hzero : t ^ (0:ℕ) ∈ H := by rw [pow_zero]; exact H.one_mem
      have he : inP t q 0 = inH b ⟨t ^ 0, hzero⟩ := Prod.ext rfl (hmatch _ hzero)
      rw [he]
      exact hh ⟨t ^ 0, hzero⟩ g
    | succ m ih =>
      rw [Nat.add_comm m, pow_add, pow_one, mul_assoc,
        h₁, ih, inP_add hq, times_assoc hc]
  obtain ⟨h, m, rfl⟩ := ht x
  rw [mul_assoc, hh, hp, hr, times_assoc hc]

end Cyclic

theorem finite_cyclic_split [Finite G] [IsAlgClosed k] (H : Subgroup G) (t : G)
    (ht : ∀ g, ∃ h : H, ∃ m : ℤ, g = (h:G) * t ^ m) (hn : H.Normal)
    (c : G → G → kˣ) (hc : ∀ x y z, c x y * c (x*y) z = c y z * c x (y*z))
    (b : H → kˣ) (hb : ∀ x y : H, b (x*y) = b x * b y * c x y)
    (hcon : ∀ h h' : H, t * (h:G) = (h':G) * t → b h * c t h = b h' * c h' t) :
    ∃ B : G → kˣ, ∀ x y, B (x*y) = B x * B y * c x y := by
  have ht' : ∀ g : G, ∃ h : H, ∃ m : ℕ, g = (h:G) * t ^ m := by
    intro g
    obtain ⟨h, m, rfl⟩ := ht g
    have hm : t ^ m ∈ Subgroup.zpowers t := ⟨m, rfl⟩
    obtain ⟨n, htn⟩ := (isOfFinOrder_of_finite t).mem_powers_iff_mem_zpowers.mpr hm
    exact ⟨h, n, congrArg (fun u => (h:G) * u) htn.symm⟩
  obtain ⟨q, hq, hmatch⟩ := Cyclic.compatible_powers t hc hb
  obtain ⟨R, hR, hr⟩ := Cyclic.normal_section hc hb hq hmatch ht'
  refine ⟨fun g => (R g).2, fun x y => ?_⟩
  change (R (x*y)).2 = (R x).2 * (R y).2 * c x y
  rw [Cyclic.section_mul hc hb hq hmatch ht' hn hcon R hr]
  dsimp only [Cyclic.times]
  rw [hR, hR]

end PL
end
end

section
noncomputable section
namespace PL

variable {G Q k : Type} [Group G] [Group Q] [Field k] [IsAlgClosed k]

theorem quotient_cyclic_split [Finite Q] (π : G →* Q) (hp : Function.Surjective π)
    (H : Subgroup G) (t : G) (hn : H.Normal)
    (ht : ∀ g : Q, ∃ h : H, ∃ m : ℤ, g = π (h:G) * π t ^ m)
    (c : G → G → kˣ) (hc : ∀ x y z, c x y * c (x*y) z = c y z * c x (y*z))
    (hfc : ∀ x y u v : G, π x = π u → π y = π v → c x y = c u v)
    (b : H → kˣ) (hb : ∀ x y : H, b (x*y) = b x * b y * c x y)
    (hfb : ∀ x y : H, π (x:G) = π (y:G) → b x = b y)
    (hcon : ∀ h h' : H, t * (h:G) = (h':G) * t → b h * c t h = b h' * c h' t) :
    ∃ B : Q → kˣ, ∀ x y, B (π (x*y)) = B (π x) * B (π y) * c x y := by
  choose r hr using (fun y => hp y)
  let d (x y : Q) := c (r x) (r y)
  have hd (x y : G) : d (π x) (π y) = c x y :=
    hfc _ _ _ _ (hr _) (hr _)
  let p := π.subgroupMap H
  have hsurj : Function.Surjective p := π.subgroupMap_surjective H
  choose s hs using (fun y => hsurj y)
  let b' (x : H.map π) := b (s x)
  have hb' (x : H) : b' (p x) = b x :=
    hfb _ _ (congrArg Subtype.val (hs (p x)))
  have ht' (g : Q) : ∃ h : H.map π, ∃ m : ℤ, g = (h:Q) * π t ^ m := by
    obtain ⟨h, m, hgm⟩ := ht g
    exact ⟨p h, m, hgm⟩
  have hd' (x y z : Q) : d x y * d (x*y) z = d y z * d x (y*z) := by
    obtain ⟨a, rfl⟩ := hp x
    obtain ⟨a', rfl⟩ := hp y
    obtain ⟨a'', rfl⟩ := hp z
    rw [← map_mul, ← map_mul, hd, hd, hd, hd, hc]
  have hmul (x y : H.map π) : b' (x*y) = b' x * b' y * d x y := by
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨a', rfl⟩ := hsurj y
    rw [← map_mul, hb', hb', hb', hb]
    exact congrArg (fun z => b a * b a' * z) (hd a a').symm
  have htcon (x y : H.map π) (he : π t * (x:Q) = (y:Q) * π t) :
      b' x * d (π t) x = b' y * d y (π t) := by
    obtain ⟨a, rfl⟩ := hsurj x
    let a' : H := ⟨t * (a:G) * t⁻¹, hn.conj_mem _ a.property t⟩
    have he' : t * (a:G) = (a':G) * t := (inv_mul_cancel_right _ _).symm
    have hy : p a' = y := by
      apply Subtype.ext
      change π (a':G) = (y:Q)
      apply mul_right_cancel (b := π t)
      rw [← map_mul, ← he', map_mul]
      exact he
    rw [← hy, hb', hb']
    change b a * d (π t) (π (a:G)) = b a' * d (π (a':G)) (π t)
    rw [hd, hd, hcon a a' he']
  obtain ⟨B, hB⟩ := finite_cyclic_split (H.map π) (π t) ht' (hn.map π hp) d hd' b' hmul htcon
  refine ⟨B, fun x y => ?_⟩
  rw [map_mul, hB, hd]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G]

theorem profinite_cyclic_split (H : Subgroup G) (t : G)
    (ht : Dense {g : G | ∃ h : H, ∃ m : ℤ, g = (h:G) * t ^ m})
    (hn : H.Normal) (hH : IsClosed (H : Set G))
    (c : G → G → kˣ) (hl : IsLocallyConstant (Function.uncurry c))
    (hc : ∀ x y z, c x y * c (x*y) z = c y z * c x (y*z))
    (b : H → kˣ) (hlb : IsLocallyConstant b)
    (hb : ∀ x y : H, b (x*y) = b x * b y * c x y)
    (hcon : ∀ h h' : H, t * (h:G) = (h':G) * t → b h * c t h = b h' * c h' t) :
    ∃ B : G → kˣ, IsLocallyConstant B ∧ ∀ x y, B (x*y) = B x * B y * c x y := by
  obtain ⟨U, hU, ho, hfc, hfb⟩ := locally_constant_pair H hH c hl b hlb
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen ho
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology ho
  let π := QuotientGroup.mk' U
  have hp : Function.Surjective π := QuotientGroup.mk'_surjective U
  have hcont : Continuous π := QuotientGroup.continuous_mk
  have ht' (g : G ⧸ U) : ∃ h : H, ∃ m : ℤ, g = π (h:G) * π t ^ m := by
    obtain ⟨x, rfl⟩ := hp g
    have he : IsOpen (π ⁻¹' {π x}) := (isOpen_discrete _).preimage hcont
    obtain ⟨y, hy, h, m, rfl⟩ := mem_closure_iff.mp (ht x) _ he rfl
    refine ⟨h, m, ?_⟩
    change π ((h:G) * t ^ m) = π x at hy
    rw [← hy, map_mul, map_zpow]
  have hc' (x y u v : G) (hx : π x = π u) (hy : π y = π v) : c x y = c u v := by
    obtain ⟨a, ha, rfl⟩ := (QuotientGroup.mk'_eq_mk' U).mp hx
    obtain ⟨a', ha', rfl⟩ := (QuotientGroup.mk'_eq_mk' U).mp hy
    exact (hfc x y a a' ha ha').symm
  have hb' (x y : H) (hx : π (x:G) = π (y:G)) : b x = b y := by
    have hm : ↑(x⁻¹ * y) ∈ U := QuotientGroup.eq.mp hx
    simpa only [mul_inv_cancel_left] using (hfb x (x⁻¹ * y) hm).symm
  obtain ⟨B, hB⟩ := quotient_cyclic_split π hp H t hn ht' c hc hc' b hb hb' hcon
  refine ⟨B ∘ π, ?_, hB⟩
  exact (IsLocallyConstant.iff_continuous π).mpr hcont |>.comp B

end PL
end
end

section
noncomputable section
namespace PL
open scoped Topology

variable (F E : Type) [Field F] [Field E] [Algebra F E]

section
variable [Normal F E]

theorem sep_test (x : E) :
    ∃ y : separableClosure F E, ∀ σ τ : Gal(E/F),
      AlgEquiv.restrictNormalHom (separableClosure F E) σ y =
      AlgEquiv.restrictNormalHom (separableClosure F E) τ y → σ x = τ x := by
  let S := separableClosure F E
  let q := ringExpChar S
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem S q x
  refine ⟨y, fun σ τ h => ?_⟩
  have hxy := congrArg (fun z : S => (z : E)) h
  change (AlgEquiv.restrictNormalHom S σ y : E) = (AlgEquiv.restrictNormalHom S τ y : E) at hxy
  rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply] at hxy
  change (y : E) = x ^ (q ^ n) at hy
  rw [hy, map_pow, map_pow] at hxy
  have := expChar_of_injective_algebraMap (algebraMap S E).injective q
  exact iterateFrobenius_inj E q n hxy

def sep_mul : Gal(E/F) ≃* Gal((separableClosure F E)/F) :=
  MulEquiv.ofBijective (AlgEquiv.restrictNormalHom (separableClosure F E)) (by
    refine ⟨?_, AlgEquiv.restrictNormalHom_surjective E⟩
    intro σ τ h
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, hy⟩ := sep_test F E x
    exact hy σ τ (DFunLike.congr_fun h y))

theorem sep_mul_symm_continuous : Continuous (sep_mul F E).symm := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro N hN
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨L, hfin, hsub⟩ := hN
  let v := Module.finBasis F L
  choose y hy using fun i => sep_test F E (v i : E)
  let V := fun i => (MulAction.stabilizer Gal((separableClosure F E)/F) (y i) :
    Set Gal((separableClosure F E)/F))
  have hV : IsOpen (⋂ i, V i) :=
    isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral (K := F) (y i)
  have h1 : (1 : Gal((separableClosure F E)/F)) ∈ ⋂ i, V i :=
    Set.mem_iInter.mpr fun i => Subgroup.one_mem _
  refine Filter.mem_of_superset (hV.mem_nhds h1) ?_
  intro σ hσ
  apply hsub
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let u : L →ₗ[F] E := L.val.toLinearMap
  have hu : ((sep_mul F E).symm σ).toLinearMap.comp u = u := by
    apply v.ext
    intro i
    change ((sep_mul F E).symm σ) (v i : E) = (v i : E)
    apply hy i ((sep_mul F E).symm σ) 1
    change (sep_mul F E ((sep_mul F E).symm σ)) (y i) = (sep_mul F E 1) (y i)
    rw [MulEquiv.apply_symm_apply, map_one]
    exact Set.mem_iInter.mp hσ i
  exact DFunLike.congr_fun hu (⟨x, hx⟩ : L)

end

theorem aut_td [Algebra.IsAlgebraic F E] : TotallyDisconnectedSpace Gal(E/F) := by
  infer_instance

theorem sep_closed [IsAlgClosed E] : IsSepClosed (separableClosure F E) :=
  (inferInstance : IsSepClosure F (separableClosure F E)).sep_closed

variable [Algebra.IsAlgebraic F E] [IsAlgClosed E]

def sep_equiv : Gal(E/F) ≃ₜ* Gal((separableClosure F E)/F) := by
  have : IsAlgClosure F E := ⟨inferInstance, inferInstance⟩
  exact {
    toMulEquiv := sep_mul F E
    continuous_toFun := InfiniteGalois.restrictNormalHom_continuous (separableClosure F E)
    continuous_invFun := sep_mul_symm_continuous F E }

theorem sep_equiv_apply (σ : Gal(E/F)) (x : separableClosure F E) :
    (sep_equiv F E σ x : E) = σ (x : E) := by
  have : IsAlgClosure F E := ⟨inferInstance, inferInstance⟩
  exact AlgEquiv.restrictNormalHom_apply (separableClosure F E) σ x

theorem aut_compact : CompactSpace Gal(E/F) := by
  have : IsAlgClosure F E := ⟨inferInstance, inferInstance⟩
  exact (sep_equiv F E).symm.compactSpace

end PL
end
end

section
noncomputable section
namespace PL

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem continuous_gal_of_stabilizers {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (f : G →* Gal(E/F)) (h : ∀ x : E, IsOpen {g : G | f g x = x}) :
    Continuous f := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro N hN
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨K, hfin, hsub⟩ := hN
  let v := Module.finBasis F K
  let V := fun i => {g : G | f g (v i : E) = (v i : E)}
  have hV : IsOpen (⋂ i, V i) := isOpen_iInter_of_finite fun i => h (v i : E)
  have h1 : (1 : G) ∈ ⋂ i, V i :=
    Set.mem_iInter.mpr fun i => by change f 1 (v i : E) = (v i : E); rw [map_one]; rfl
  refine Filter.mem_of_superset (hV.mem_nhds h1) ?_
  intro g hg
  apply hsub
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let u : K →ₗ[F] E := K.val.toLinearMap
  have hu : (f g).toLinearMap.comp u = u := by
    apply v.ext
    intro i
    exact Set.mem_iInter.mp hg i
  exact DFunLike.congr_fun hu (⟨x, hx⟩ : K)

variable [Algebra.IsAlgebraic F E] (L : IntermediateField F E)

def fixing_equiv : L.fixingSubgroup ≃ₜ* Gal(E/L) where
  toMulEquiv := L.fixingSubgroupEquiv
  continuous_toFun := by
    apply continuous_gal_of_stabilizers L.fixingSubgroupEquiv.toMonoidHom
    intro x
    exact (stabilizer_isOpen_of_isIntegral (K := F) x).preimage
      (continuous_subtype_val (p := fun g => g ∈ L.fixingSubgroup))
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_gal_of_stabilizers
      (L.fixingSubgroup.subtype.comp L.fixingSubgroupEquiv.symm.toMonoidHom)
    intro x
    exact stabilizer_isOpen_of_isIntegral (K := L) x

theorem fixing_equiv_apply (g : L.fixingSubgroup) (x : E) :
    fixing_equiv L g x = g.1 x := rfl

theorem fixing_equiv_symm_apply (g : Gal(E/L)) (x : E) :
    ((fixing_equiv L).symm g).1 x = g x := rfl

end PL
end
end
