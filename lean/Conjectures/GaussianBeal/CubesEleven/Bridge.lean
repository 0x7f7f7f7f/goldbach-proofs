import Conjectures.GaussianBeal.CubesEleven.Local
/-
Specialization of the square-root family bound to dyadic tickets.
Adapted from Conjectures.Erdos.Oai14Beal.CyclicPart01, OpenAI/math
d8a83e95f2784780115951f4e26343f0de305676.
SPDX-License-Identifier: Apache-2.0
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
private lemma sum_loss :
    HasPrimeSum (fun p => six.loss p.val) six.totalLoss := by
  simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
      (HasPrimeSum.three.div_const 2).add HasPrimeSum.two

variable {ι : Type}

variable {κ : Type} [Fintype κ]
variable {X Y : ι → Qbar} {w : Qbar}

-- Choose opposite orientations over the two conjugates of the hexagonal root.
structure PolarPair (w : Qbar) (X Y : ι → Qbar) : Prop where
  x : ∀ i, X i ≠ 0
  y : ∀ i, Y i ≠ 0
  xy : ∀ i, X i ≠ Y i
  map : ∀ (σ : Qbar →+* Qbar) i,
    (σ w = w → ∃ j, σ (X i / Y i) = X j / Y j) ∧
    (σ w ≠ w → ∃ j, (σ (X i / Y i))⁻¹ = X j / Y j)


private def OK (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

private lemma OK.inv {r : Qbar} (h : OK r) : OK r⁻¹ := by
  simp [OK, inv_eq_iff_eq_inv] at *
  exact h

private lemma avoids (fam : PolarPair w X Y) (i : ι)
    {r : Qbar} (h : r ^ six.k = X i / Y i) : OK r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by rwa [zero_pow six.k_pos.ne', zero_mul] at eq)
  · exact fam.xy i (by simpa using eq)
  · exact fam.xy i (by simpa [k] using eq)

private lemma envelope [Fintype ι] (fam : PolarPair w X Y) (rep : κ → ι)
    (covers : ∀ i, ∃ j, X i / Y i = X (rep j) / Y (rep j)) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ six.k = X i / Y i → r ∈ R) ∧
      R.card ≤ Fintype.card κ * six.k ∧
      (∀ r ∈ R, OK r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun j => Polynomial.nthRootsFinset six.k (X (rep j) / Y (rep j))
  have card : S.card ≤ Fintype.card κ * six.k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ six.k = X i / Y i := by
    simp only [S,Finset.mem_biUnion,Finset.mem_univ,true_and,Polynomial.mem_nthRootsFinset six.k_pos]
    constructor
    · rintro ⟨j,h⟩
      exact ⟨rep j,h⟩
    · rintro ⟨i,h⟩
      obtain ⟨j,e⟩ := covers i
      exact ⟨j,h.trans e⟩
  have ok (r : Qbar) (hr : r ∈ S) : OK r := by
    obtain ⟨i,eq⟩ := (mem r).mp hr
    exact avoids fam i eq
  refine ⟨S,fun i r h => (mem r).mpr ⟨i,h⟩,card,ok,?_⟩
  intro r hr σ
  obtain ⟨i,eq⟩ := (mem r).mp hr
  constructor
  · intro h
    rw [mem,← map_pow,eq]
    exact (fam.map σ i).1 h
  · intro h
    rw [mem,inv_pow,← map_pow,eq]
    exact (fam.map σ i).2 h

private lemma arch_pow (z : ℂ) :
    ‖z‖ ^ ((2:ℝ)/six.s.n) = ‖z ^ six.k‖ ^ (2 / six.d) := by
  have kn : (six.k : ℝ) ≠ 0 := by exact_mod_cast six.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]

private structure Roots (X Y : Qbar) where
  a : Bool → Qbar
  b : Bool → Qbar
  ha : ∀ i, (a i)^six.k = X
  hb : ∀ i, (b i)^six.k = Y
  mate : a false / b false = six.mate (a true / b true)

private lemma roots (X Y : Qbar) : Nonempty (Roots X Y) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq X six.k_pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq Y six.k_pos
  refine ⟨⟨fun i => bif i then a else six.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_|_) <;> simp [mate_pow, ha]
  · simp [mate,neg_div]

private lemma localPair (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : Roots X Y) {g : ℝ}
    (inp : CubesEleven.Ticket p (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, six.s.Local p six.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        six.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - six.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i))^six.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i))^six.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a,b,ha,hb,ge⟩ :=
    inp.gain _ (show (σ (rt.a true) / σ (rt.b true))^six.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, inp.pad _ _ (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (six.mate z) = six.mate (σ z) := by
        simp [mate]

      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge

theorem polarBound [Fintype ι] [Nonempty ι]
    (hw : Shape.hex.Root w) (n : ℕ) (rep : κ → ι)
    (num : Fintype.card κ = 2*n)
    (covers : ∀ i, ∃ j, X i / Y i = X (rep j) / Y (rep j))
    (global : Global Shape.Local) (fam : PolarPair w X Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, six.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, CubesEleven.Ticket p (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + six.expense n := by
  let t (i : ι) := (roots (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨R,mem,card,avoid,stable⟩ := envelope fam rep covers
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, Roots.ha, Roots.hb]
  have net := sum.sub sum_loss
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global six.s w R a b six.q A _ _ hw stable avoid ab six.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [arch_pow, arch_pow, ← map_pow, ← map_pow, Roots.ha, Roots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i => localPair p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : ι × Bool) : six.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linarith only [ge]
  · have n_pos := six.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    have hnp : 0 < n := by
      by_contra! hh
      rw [num,show n = 0 by omega,mul_zero,zero_mul] at card
      have he : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
      omega
    gcongr
    rw [d, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    rw [num] at card
    have le : (R.card : ℝ) ≤ 2 * (n:ℝ) * (six.k:ℝ) := by exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg six.s.n)]


end OAI.NumberTheory.Beal.Cyclic.Fiber
