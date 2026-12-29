import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPOperators
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPExpansion

/-! The root coordinates produced by a single Cartan test. -/
noncomputable section
open scoped Classical
namespace IP.Detect

variable {L : Type} [CommRing L] {n : ℕ}

def shift (n : ℕ) (f : D → L) (g : D × L) (s : D) : L :=
  if pos n (s-g.1) ∨ pos n (g.1-s) then g.2 * f (s-g.1) else 0

def single (j : N) (s : D) (g : D × L) : L :=
  if s = g.1 then g.2 * (g.1 j : L) else 0

def response (n : ℕ) (j : N) (w : List (D × L)) : D → L :=
  w.foldl (fun f g s => f s + shift n f g s + single j s g) 0

def terms (j : N) (s : D) (w : List (D × L)) : L :=
  (w.map (single j s)).sum

theorem response_step (n : ℕ) (j : N) (s : D) (w : List (D × L)) (g : D × L) :
    response n j (w ++ [g]) s =
      response n j w s + shift n (response n j w) g s + single j s g := by
  simp [response]

theorem terms_step (j : N) (s : D) (w : List (D × L)) (g : D × L) :
    terms j s (w ++ [g]) = terms j s w + single j s g := by
  simp [terms]

theorem height_sub (r s : D) : EIC.ht (r-s) = EIC.ht r - EIC.ht s := by
  rw [sub_eq_add_neg, EIC.ht_add, EIC.ht_neg, sub_eq_add_neg]

theorem negative (j : N) (w : List (D × L)) (hw : ∀ g ∈ w, pos n g.1)
    (s : D) (hs : EIC.ht s < 0) : response n j w s = 0 := by
  induction w using List.reverseRecOn generalizing s with
  | nil => rfl
  | append_singleton w g ih =>
    have h := pos_height (hw g (by simp))
    have hw' : ∀ b ∈ w, pos n b.1 := fun b hb => hw b (List.mem_append_left _ hb)
    have hne : s ≠ g.1 := by intro he; rw [he] at hs; omega
    have hlt : EIC.ht (s-g.1) < 0 := by rw [height_sub]; omega
    rw [response_step, ih hw' s hs]
    simp [shift, single, hne, ih hw' _ hlt]

theorem terms_zero (j : N) (s : D) (w : List (D × L)) (hs : s ∉ w.map Prod.fst) :
    terms j s w = 0 := by
  unfold terms
  refine List.sum_eq_zero fun t ht => ?_
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
  exact ite_eq_right (fun he => hs (List.mem_map.mpr ⟨g,hg,he.symm⟩))

theorem terms_one (j : N) (w : List (D × L)) (hu : (w.map Prod.fst).Nodup)
    {g : D × L} (hg : g ∈ w) : terms j g.1 w = g.2 * (g.1 j : L) := by
  induction w with
  | nil => exact (List.not_mem_nil hg).elim
  | cons a w ih =>
    rw [List.map_cons, List.nodup_cons] at hu
    change single j g.1 a + terms j g.1 w = _
    rcases List.mem_cons.mp hg with rfl | h
    · rw [terms_zero j _ w hu.1, add_zero, single, ite_eq_left rfl]
    · have hne : g.1 ≠ a.1 := fun he => hu.1 (List.mem_map.mpr ⟨g,h,he⟩)
      rw [single, ite_eq_right hne, zero_add, ih hu.2 h]

end IP.Detect
end

/-! The first height at which divisibility can fail has only direct contributions. -/
noncomputable section
open scoped Classical
namespace IP.Detect

variable {L : Type} [CommRing L] {n : ℕ}

theorem comparison (S : Finset N) (u : L) (j : N) (d : ℤ) (w : List (D × L))
    (hw : ∀ g ∈ w, pos n g.1)
    (hd : ∀ g ∈ w, cross S g.1 → EIC.ht g.1 < d → u ∣ g.2) :
    ∀ s, pos n s → cross S s → EIC.ht s ≤ d →
      u ∣ response n j w s - terms j s w ∧ (EIC.ht s < d → u ∣ response n j w s) := by
  induction w using List.reverseRecOn with
  | nil => simp [response, terms]
  | append_singleton w g ih =>
    have hw' : ∀ b ∈ w, pos n b.1 := fun b hb => hw b (List.mem_append_left _ hb)
    have ih' := ih hw' (fun b hb => hd b (List.mem_append_left _ hb))
    have hg : g ∈ w ++ [g] := by simp
    have hpos := pos_height (hw g hg)
    intro s hs hc hle
    have hh := ih' s hs hc hle
    have hshift : u ∣ shift n (response n j w) g s := by
      unfold shift
      split
      · rename_i h
        rcases h with hp | hn
        · by_cases hgc : cross S g.1
          · have ht := pos_height hp
            rw [height_sub] at ht
            exact dvd_mul_of_dvd_left (hd g hg hgc (by omega)) _
          · have hc' : cross S (s-g.1) := by
              obtain ⟨i, hi, hne⟩ := hc
              have he : g.1 i = 0 := by
                by_contra h'
                exact hgc ⟨i,hi,h'⟩
              exact ⟨i,hi,by rw [Pi.sub_apply, he, sub_zero]; exact hne⟩
            have ht : EIC.ht (s-g.1) < d := by rw [height_sub]; omega
            exact dvd_mul_of_dvd_right ((ih' _ hp hc' ht.le).2 ht) _
        · have ht := pos_height hn
          rw [height_sub] at ht
          rw [negative _ _ hw' _ (by rw [height_sub]; omega), mul_zero]
          exact dvd_zero _
      · exact dvd_zero _
    rw [response_step, terms_step]
    constructor
    · rw [add_sub_add_right_eq_sub, add_sub_right_comm]
      exact dvd_add hh.1 hshift
    · intro hlt
      refine dvd_add (dvd_add (hh.2 hlt) hshift) ?_
      unfold single
      split
      · rename_i he
        subst s
        exact dvd_mul_of_dvd_left (hd g hg hc hlt) _
      · exact dvd_zero _

theorem odd_coordinate {a : D} (ha : IPMX8.root a) :
    ∃ i : N, ∃ z : ℤ, a i = 2*z+1 := by
  by_contra hn
  let r : D := fun i => a i / 2
  have he : a = (2:ℤ) • r := by
    funext i
    have hne : a i ≠ 2*(a i / 2)+1 := fun h => hn ⟨i,_,h⟩
    change a i = 2 * (a i / 2)
    omega
  rw [IPMX8.root, he, IPMX8.b_smul_left, IPMX8.b_smul_right] at ha
  omega

theorem detect (h2 : (2:L) = 0) (S : Finset N) (u : L) (w : List (D × L))
    (hw : ∀ g ∈ w, pos n g.1)
    (hu : (w.map Prod.fst).Nodup)
    (hz : ∀ j : N, ∀ g ∈ w, cross S g.1 → u ∣ response n j w g.1) :
    ∀ g ∈ w, cross S g.1 → u ∣ g.2 := by
  suffices aux : ∀ m : ℕ, ∀ g ∈ w, cross S g.1 → EIC.ht g.1 < m → u ∣ g.2 by
    intro g hg hc
    exact aux ((EIC.ht g.1).toNat + 1) g hg hc (by omega)
  intro m
  induction m with
  | zero =>
    intro g hg _ hlt
    have := pos_height (hw g hg)
    omega
  | succ m ih =>
    intro g hg hc hlt
    have hm : ∀ b ∈ w, cross S b.1 → EIC.ht b.1 < EIC.ht g.1 → u ∣ b.2 :=
      fun b hb hbc hb' => ih b hb hbc (by omega)
    obtain ⟨j,z,hj⟩ := odd_coordinate (pos_root (hw g hg))
    have hj' : (g.1 j : L) = 1 := by
      rw [hj, Int.cast_add, Int.cast_mul, Int.cast_ofNat, h2, zero_mul, Int.cast_one, zero_add]
    have h := (comparison S u j _ w hw hm _ (hw g hg) hc le_rfl).1
    rw [terms_one j w hu hg, hj', mul_one] at h
    exact (dvd_sub_right (hz j g hg hc)).mp h

end IP.Detect
end

/-! The recurrence computes both the power series tests and the Cartan
coordinates of the operator over a field of characteristic two. -/
noncomputable section
open scoped Classical
namespace IP

variable {k K : Type} [Field k] [Field K] {n : ℕ}

def torTest (j : N) : Rows k := (0, fun i => if j = i then 1 else 0)

namespace Detect

theorem row_formula (j : N) (w : Word k) (hw : good n w) :
    (w.foldl (act n) (torTest (k := k) j)).2 = (torTest (k := k) j).2 ∧
    (w.foldl (act n) (torTest (k := k) j)).1 = response n j w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton w g ih =>
    have hw' : good n w := fun b hb => hw b (List.mem_append_left _ hb)
    obtain ⟨ih₂,ih₁⟩ := ih hw'
    have hg := (hw g (by simp)).1
    have hn := negative j w (fun b hb => (hw' b hb).1) (-g.1)
      (by rw [EIC.ht_neg]; exact neg_neg_of_pos (pos_height hg))
    have ht : (∑ i, (g.1 i : R k) * (torTest (k := k) j).2 i) = (g.1 j : R k) := by
      simp [torTest]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    constructor
    · funext i
      simp only [act, ih₁, ih₂, hn, mul_zero, add_zero]
    · funext s
      rw [response_step]
      simp only [act, ih₁, ih₂, ht, hn, mul_zero, add_zero, shift, single]

theorem field_formula [CharP K 2] (j : N) (w : List (D × K)) (hw : ∀ g ∈ w, pos n g.1) :
    (∀ v : D, ((Op w) (IPMX8.H v)).1 j = (v j : K)) ∧
    ∀ s : D, signed n s → ((Op w) (IPMX8.E (-s))).1 j = response n j w s := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  | append_singleton w g ih =>
    have hw' : ∀ b ∈ w, pos n b.1 := fun b hb => hw b (List.mem_append_left _ hb)
    obtain ⟨ihH,ihE⟩ := ih hw'
    have hg := hw g (by simp)
    let χ := (IPMX8.hc (k := K) j).comp (Op w)
    have hv (v : D) : χ (IPMX8.H v) = (v j : K) := ihH v
    have he (s) (hs : signed n s) : χ (IPMX8.E (-s)) = response n j w s := ihE s hs
    have hn : χ (IPMX8.E g.1) = 0 := by
      have hs : signed n (-g.1) := Or.inr (by rwa [neg_neg])
      have h := he _ hs
      rw [neg_neg, negative j w hw' _ (by rw [EIC.ht_neg]; exact neg_neg_of_pos (pos_height hg))] at h
      exact h
    rw [Op_append, Op_cons]
    have ho : Op (K := K) [] = 1 := rfl
    rw [ho, mul_one]
    constructor
    · intro v
      change χ (IPAffO.T g.1 g.2 (IPMX8.H v)) = _
      rw [testH χ hg, hn, mul_zero, add_zero, hv]
    · intro s hs
      change χ (IPAffO.T g.1 g.2 (IPMX8.E (-s))) = _
      rw [testE χ hg hs, hn, mul_zero, add_zero, hv, he s hs, response_step, shift, single]
      split
      · rename_i hd
        rw [he _ (show signed n (s-g.1) from by
          unfold signed
          rw [neg_sub]
          exact hd)]
      · rfl

end Detect
end IP
end

/-! Cartan tests detect the parameters on crossing roots. -/
namespace IP

open Detect

theorem detect_field {K : Type} [Field K] [CharP K 2] {n : ℕ}
    (w : List (D × K)) (hr : ∀ g ∈ w, pos n g.1) (hu : (w.map Prod.fst).Nodup)
    (hz : ∀ g ∈ w, ((Op w) (IPMX8.E (-g.1))).1 = 0) :
    ∀ g ∈ w, g.2 = 0 := by
  have ht (j : N) (g) (hg : g ∈ w) (_ : cross Finset.univ g.1) :
      (0 : K) ∣ response n j w g.1 := by
    rw [← (field_formula j w hr).2 _ (Or.inl (hr g hg)), hz g hg, Pi.zero_apply]
  intro g hg
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (pos_nonzero (hr g hg))
  exact zero_dvd_iff.mp (detect CharTwo.two_eq_zero Finset.univ 0 w hr hu ht g hg
    ⟨i, Finset.mem_univ _, hi⟩)

theorem detect_row {k : Type} [Field k] [CharP k 2] {n p : ℕ} (S : Finset N)
    (w : Word k) (hw : good n w) (hu : (w.map Prod.fst).Nodup)
    (hz : ∀ j : N, ∀ r, pos n r → cross S r →
      PowerSeries.X ^ p ∣ (w.foldl (act n) (torTest (k := k) j)).1 r) :
    ∀ g ∈ w, cross S g.1 → PowerSeries.X ^ p ∣ g.2 := by
  have h2 : (2 : R k) = 0 := by
    simpa only [map_ofNat,map_zero] using
      congrArg (PowerSeries.C (R := k)) (CharTwo.two_eq_zero (R := k))
  apply detect h2 S (PowerSeries.X ^ p) w (fun g hg => (hw g hg).1) hu
  intro j g hg hc
  rw [← (row_formula j w hw).2]
  exact hz j g.1 (hw g hg).1 hc

theorem levi_test {k : Type} [Field k] {n : ℕ} (S : Finset N) (w : Word k)
    (hw : good n w) (hlevi : ∀ g ∈ w, ¬ cross S g.1) (j : N) (s : D)
    (hs : pos n s) (hc : cross S s) :
    (w.foldl (act n) (torTest (k := k) j)).1 s = 0 := by
  rw [(row_formula j w hw).2]
  have he := comparison S (0 : R k) j (EIC.ht s + 1) w (fun g hg => (hw g hg).1)
    (fun g hg h => (hlevi g hg h).elim) s hs hc (by omega)
  exact zero_dvd_iff.mp (he.2 (by omega))

end IP

/-! The expanded tail has no effect on the Cartan tests modulo X to the p-th power. -/
namespace IP
open PowerSeries

theorem no_active {k : Type} [Field k] [CharP k 2] {n p : ℕ} {v w : Word k} {S : Finset N}
    (hp : p ≠ 0) (hv : good n v) (hu : (v.map Prod.fst).Nodup) (hw : good n w)
    (hd : Drops n p S (v.reverse ++ wide p hp w)) :
    ∀ g ∈ v, cross S g.1 → X ^ p ∣ g.2 := by
  have hgood := hv.rev.append (wide_good hp hw)
  have hu' : (v.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse]
    exact List.nodup_reverse.mpr hu
  have hz (j : N) (r : D) (hr : pos n r) (hc : cross S r) :
      X ^ p ∣ (v.reverse.foldl (act n) (torTest (k := k) j)).1 r := by
    have h := hd (torTest j) r hr
    rw [levi_test S _ (hgood.levi S) (non_cross S _) j r hr hc,
      sub_zero, List.foldl_append] at h
    have h₁ := dvd_trans (pow_dvd_pow (X : R k) (Nat.le_succ p)) h
    exact (dvd_sub_right h₁).mp (dvd_run (n := n) (wide_dvd hp hw) _ r)
  intro g hg
  exact detect_row S v.reverse hv.rev hu' hz g (List.mem_reverse.mpr hg)

end IP
