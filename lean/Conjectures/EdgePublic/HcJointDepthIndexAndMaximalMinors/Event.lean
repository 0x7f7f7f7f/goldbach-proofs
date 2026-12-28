import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace JumpMax

private theorem count_image {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (H : AddSubgroup X) (φ : X →+ Y) (hs : Function.Surjective φ)
    (P : Y → Prop) (hp : ∀ x, x ∈ H ↔ P (φ x)) :
    Nat.card {y // P y} * H.index = Nat.card Y := by
  have hi (y : Y) : P y ↔ y ∈ H.map φ := by
    rw [AddSubgroup.mem_map]
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, (hp x).mpr h, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hp x).mp hx
  have he : (H.map φ).comap φ = H := by
    ext x
    exact (hi (φ x)).symm.trans (hp x).symm
  have hidx := (H.map φ).index_comap_of_surjective hs
  rw [he] at hidx
  rw [Nat.card_congr (Equiv.subtypeEquivRight hi), hidx]
  exact (H.map φ).card_mul_index

private theorem count_pi {I Y : Type} [Fintype I] (P : I → Y → Prop) (b : I → ℕ)
    (hc : ∀ i, Nat.card {y // P i y} * b i = Nat.card Y) :
    Nat.card {x : I → Y // ∀ i, P i (x i)} * (∏ i, b i) = Nat.card (I → Y) := by
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := P)), Nat.card_pi,
    ← Finset.prod_mul_distrib, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => hc i

variable {p : ℕ} [Fact p.Prime]

private theorem reduce_dvd (N k : ℕ) (hk : k ≤ N) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ k ∣ x ↔ (p : ZMod (p^N)) ^ k ∣ PadicInt.toZModPow N x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨PadicInt.toZModPow N y, by rw [map_mul, map_pow, map_natCast]⟩
  · rintro ⟨y, hy⟩
    have hm : x - (p : ℤ_[p]) ^ k * y.val ∈ RingHom.ker (PadicInt.toZModPow N) := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_natCast, map_natCast,
        ZMod.natCast_zmod_val, hy, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hm
    have hd := dvd_add ((pow_dvd_pow (p : ℤ_[p]) hk).trans hm)
      (dvd_mul_right ((p : ℤ_[p]) ^ k) (y.val : ℤ_[p]))
    rwa [sub_add_cancel] at hd

private theorem line_iff {r : ℕ} (a : Fin r → ℤ) (x : Fin r → ℤ_[p])
    (N k : ℕ) (hk : k ≤ N) :
    (∃ u : ℤ_[p], (u : ℚ_[p]) = ((p : ℚ_[p]) ^ k)⁻¹ *
      ∑ j, (a j : ℚ_[p]) * (x j : ℚ_[p])) ↔
    (p : ZMod (p^N)) ^ k ∣ ∑ j, (a j : ZMod (p^N)) * PadicInt.toZModPow N (x j) := by
  let z : ℤ_[p] := ∑ j, (a j : ℤ_[p]) * x j
  have hz : (z : ℚ_[p]) = ∑ j, (a j : ℚ_[p]) * (x j : ℚ_[p]) := by
    simp only [z, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_intCast]
  have hm : PadicInt.toZModPow N z =
      ∑ j, (a j : ZMod (p^N)) * PadicInt.toZModPow N (x j) := by
    simp only [z, map_sum, map_mul, map_intCast]
  rw [← hz, ← hm, ← reduce_dvd N k hk]
  have hne : (p : ℚ_[p]) ^ k ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, PadicInt.coe_inj.mp ?_⟩
    rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, hu, mul_inv_cancel_left₀ hne]
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [hu, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, inv_mul_cancel_left₀ hne]

private theorem one_count {r h : ℕ} (a : Fin h → Fin r → ℤ)
    (Z : Submodule ℤ_[p] (Fin r → ℚ_[p]))
    (hZ : ∀ x, x ∈ Z ↔ ∀ j, ∃ u : ℤ_[p], (u : ℚ_[p]) = x j)
    (N : ℕ) (k : Fin h → ℕ) (hk : ∀ i, k i ≤ N)
    (H : Submodule ℤ_[p] Z)
    (hH : ∀ x : Z, x ∈ H ↔ ∀ i, ∃ u : ℤ_[p], (u : ℚ_[p]) =
      ((p : ℚ_[p]) ^ k i)⁻¹ * ∑ j, (a i j : ℚ_[p]) * x.val j) :
    Nat.card {y : Fin r → ZMod (p^N) // ∀ i, (p : ZMod (p^N)) ^ k i ∣
      ∑ j, (a i j : ZMod (p^N)) * y j} * Nat.card (Z ⧸ H) =
      Nat.card (Fin r → ZMod (p^N)) := by
  choose t ht using fun (x : Z) => (hZ x.val).mp x.property
  let φ : Z →+ (Fin r → ZMod (p^N)) :=
    { toFun := fun x j => PadicInt.toZModPow N (t x j)
      map_zero' := by
        funext j
        have he : t 0 j = 0 := PadicInt.coe_inj.mp (by rw [ht]; rfl)
        exact (congrArg (PadicInt.toZModPow N) he).trans (map_zero _)
      map_add' := by
        intro x y
        funext j
        have he : t (x+y) j = t x j + t y j := PadicInt.coe_inj.mp (by
          rw [PadicInt.coe_add, ht, ht, ht]; rfl)
        exact (congrArg (PadicInt.toZModPow N) he).trans (map_add _ _ _) }
  have hs : Function.Surjective φ := by
    intro y
    let x : Z := ⟨fun j => ((y j).val : ℚ_[p]), (hZ _).mpr fun j =>
      ⟨(y j).val, PadicInt.coe_natCast _⟩⟩
    refine ⟨x, ?_⟩
    funext j
    have he : t x j = (y j).val := PadicInt.coe_inj.mp (by rw [ht, PadicInt.coe_natCast])
    change PadicInt.toZModPow N (t x j) = y j
    rw [he, map_natCast, ZMod.natCast_zmod_val]
  apply count_image H.toAddSubgroup φ hs
  intro x
  change x ∈ H ↔ _
  rw [hH]
  apply forall_congr'
  intro i
  have hl := line_iff (a i) (t x) N (k i) (hk i)
  simp only [ht] at hl
  exact hl

theorem event : ∀ (p : ℕ) [Fact p.Prime] (h r : ℕ) (a : Fin h → Fin r → ℤ),
    let v := fun i j => (a i j : ℚ_[p])
    let E := Fin r → ℚ_[p]
    let Z : Submodule ℤ_[p] E := Submodule.span ℤ_[p]
      (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : E))
    let _mul := fun (u : ℕ) (S : Submodule ℤ_[p] E) =>
      S.map ((u : ℤ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    let Q := fun (S T : Submodule ℤ_[p] E) => ↥S ⧸ (T.comap S.subtype)
    let L := fun k : Fin h → ℕ =>
      Z ⊔ Submodule.span ℤ_[p] (Set.range fun i => ((p : ℚ_[p]) ^ k i)⁻¹ • v i)
    let M := fun k => Nat.log p (Nat.card (Q (L k) Z))
    let integral := fun x : ℚ_[p] => ∃ u : ℤ_[p], (u : ℚ_[p]) = x
    let dot := fun x y : E => ∑ j, x j * y j
    let good := fun (k : Fin h → ℕ) (x : E) => x ∈ Z ∧
      ∀ i, integral (((p : ℚ_[p]) ^ k i)⁻¹ * dot (v i) x)
    let dual := fun k => Submodule.span ℤ_[p] {x : E | good k x}
    (∀ x : E, x ∈ Z ↔ ∀ j, integral (x j)) →
    (∀ k, (∀ x : E, x ∈ dual k ↔ good k x) ∧
       Nat.card (Q Z (dual k)) = p ^ M k) →
    (∀ (f N : ℕ) (n : Fin h → ℕ) (kd : ℕ → Fin h → ℕ),
      0 < f → (∀ i, 1 ≤ n i ∧ n i ≤ N) →
      (∀ d : ℕ, 0 < d → ∀ i, n i ≤ d * p ^ kd d i ∧
        ∀ u : ℕ, u < kd d i → d * p ^ u < n i) →
      let A := (Finset.Icc 1 N).filter (fun d => ¬p ∣ d)
      let Ω := ↥A → Fin f → Fin r → ZMod (p^N)
      let event := fun x : Ω => ∀ d e i, (p : ZMod (p^N)) ^ kd d.val i ∣
        (∑ j, (a i j : ZMod (p^N)) * x d e j)
      (∀ d, N < d → M (kd d) = 0) ∧
      Nat.card {x : Ω // event x} * (p^f) ^ (∑ d ∈ A, M (kd d)) = Nat.card Ω) := by
  intro p hp h r a v E Z mul Q L M integral dot good dual hZ hdual f N n kd _hf hn hkd A Ω ev
  clear mul
  let Y := Fin r → ZMod (p^N)
  let P : ℕ → Y → Prop := fun d y =>
    ∀ i, (p : ZMod (p^N)) ^ kd d i ∣ ∑ j, (a i j : ZMod (p^N)) * y j
  have hc (d : ℕ) (hd : 0 < d) :
      Nat.card {y // P d y} * p ^ M (kd d) = Nat.card Y := by
    have hk (i : Fin h) : kd d i ≤ N := by
      by_contra! hlt
      have hb := (hkd d hd i).2 N hlt
      have hu : N < p ^ N := Nat.lt_pow_self hp.out.one_lt
      have hw : p ^ N ≤ d * p ^ N := Nat.le_mul_of_pos_left _ hd
      exact (not_lt_of_ge (hn i).2) (hu.trans (hw.trans_lt hb))
    rw [← (hdual (kd d)).2]
    apply one_count a Z hZ N (kd d) hk ((dual (kd d)).comap Z.subtype)
    intro x
    change x.val ∈ dual (kd d) ↔ _
    rw [(hdual (kd d)).1]
    exact and_iff_right x.property
  constructor
  · intro d hd
    have hh : 0 < d := Nat.zero_le N |>.trans_lt hd
    have hzero (i : Fin h) : kd d i = 0 := by
      by_contra hne
      have hu := (hkd d hh i).2 0 (Nat.pos_of_ne_zero hne)
      rw [pow_zero, mul_one] at hu
      exact (not_lt_of_ge (hn i).2) (hd.trans hu)
    have hall : ∀ y, P d y := by
      intro y i
      rw [hzero, pow_zero]
      exact one_dvd _
    have he := hc d hh
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)] at he
    apply Nat.pow_right_injective hp.out.two_le
    change p ^ M (kd d) = p ^ 0
    rw [pow_zero]
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Y)) (he.trans (mul_one _).symm)
  · have he (d : ↥A) :
        Nat.card {y : Fin f → Y // ∀ e, P d.val (y e)} *
          (p^f) ^ M (kd d.val) = Nat.card (Fin f → Y) := by
      have hd : 0 < d.val := (mem_Icc.mp (mem_filter.mp d.property).1).1
      have ht := count_pi (fun _ : Fin f => P d.val)
        (fun _ => p ^ M (kd d.val)) (fun _ => hc d.val hd)
      rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm (M (kd d.val)),
        pow_mul] at ht
      exact ht
    have ht := count_pi (fun d : ↥A => fun y : Fin f → Y => ∀ e, P d.val (y e))
      (fun d => (p^f) ^ M (kd d.val)) he
    rw [prod_pow_eq_pow_sum] at ht
    rw [← sum_attach A (fun d => M (kd d))]
    exact ht

end JumpMax
