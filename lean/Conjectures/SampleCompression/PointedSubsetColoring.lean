import Mathlib
open Finset
noncomputable section
namespace SesamePalette
open scoped Classical
lemma half (q : ℕ) (h : 0 < q) : 2 * (q-1)^q ≤ q^q := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp only [Nat.succ_sub_one]
  have grow (n : ℕ) : (a+n+1) * a^n ≤ (a+1)^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ _ (n+1),pow_succ a]
      apply le_trans _ (Nat.mul_le_mul_right (a+1) ih)
      rw [mul_assoc (a+n+1),mul_comm (a^n),← mul_assoc, mul_comm (a^n), ← mul_assoc]
      apply Nat.mul_le_mul_right
      nlinarith
  rw [pow_succ a]
  apply le_trans _ (grow a)
  rw [mul_comm (a^a),← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)
lemma drop (q m r : ℕ) (hp : 0 < q) (h : q*m ≤ r) :
    2^m * (q-1)^r ≤ q^r := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add,pow_mul,pow_mul,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (half q hp) m)
    (Nat.pow_le_pow_left (Nat.sub_le ..) t)
lemma miss_bound {A : Type} [Fintype A] {q m : ℕ} (D : Finset A)
    (f : A → Fin q) (hp : 0 < q) (hs : q*m ≤ D.card) :
    2^m * (univ.filter fun c : A → Fin q => ∀ a ∈ D, c a ≠ f a).card ≤
      Fintype.card (A → Fin q) := by
  let E := univ.filter fun c : A → Fin q => ∀ a ∈ D, c a ≠ f a
  let K (a : A) := (univ : Finset (Fin q)).erase (f a)
  have hK (a : A) : Fintype.card ↥(K a) = q-1 := by simp [K]
  let enc (a : A) := Fintype.equivFinOfCardEq (hK a)
  let left (c : E) (a : D) : Fin (q-1) :=
    enc a ⟨c.val a, mem_erase.mpr ⟨(mem_filter.mp c.property).2 a a.property,mem_univ _⟩⟩
  let right (c : E) (a : ↥Dᶜ) := c.val a.val
  have hinj : Function.Injective (fun c : E => (left c,right c)) := by
    intro c c' hh
    have he := Prod.mk.inj hh
    apply Subtype.ext
    funext i
    by_cases h : i ∈ D
    · have hl := congrFun he.1 ⟨i,h⟩
      exact congrArg Subtype.val ((enc i).injective hl)
    · exact congrFun he.2 ⟨i,mem_compl.mpr h⟩
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at h
  rw [Fintype.card_fun,Fintype.card_fin,← card_add_card_compl D,pow_add]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (drop q m _ hp hs)
theorem color {A E : Type} [Fintype A] {q m : ℕ}
    (events : Finset E) (D : E → Finset A) (f : E → A → Fin q)
    (hp : 0 < q) (hE : events.card < 2^m)
    (hs : ∀ e ∈ events, q*m ≤ (D e).card) :
    ∃ c : A → Fin q, ∀ e ∈ events, ∃ a ∈ D e, c a = f e a := by
  let B (e : E) := univ.filter fun c : A → Fin q => ∀ a ∈ D e, c a ≠ f e a
  let n := Fintype.card (A → Fin q)
  let _ : NeZero q := ⟨hp.ne'⟩
  have hn : 0 < n := Fintype.card_pos
  have hb : 2^m * (events.biUnion B).card < 2^m * n := calc
    _ ≤ 2^m * ∑ e ∈ events, (B e).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ events.card * n := by
      rw [mul_sum]
      simpa using sum_le_card_nsmul events (fun e => 2^m * (B e).card) n
        (fun e he => miss_bound (D e) (f e) hp (hs e he))
    _ < _ := Nat.mul_lt_mul_of_pos_right hE hn
  by_contra! h
  have eq : events.biUnion B = univ := eq_univ_iff_forall.mpr fun c => by
    obtain ⟨e,he,he'⟩ := h c
    exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,he'⟩⟩
  rw [eq,card_univ] at hb
  exact lt_irrefl _ hb
def number {A : Type} {d : ℕ} (S : Finset A) (h : S.card ≤ d) : ↥S ↪ Fin d :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe,Fintype.card_fin]; exact h)).some
def addr {A : Type} (d : ℕ) (hd : 0 < d) (S : Finset A) (a : A) : Fin d :=
  if h : S.card ≤ d ∧ a ∈ S then number S h.1 ⟨a,h.2⟩ else ⟨0,hd⟩
theorem addr_inj {A : Type} {d : ℕ} (hd : 0 < d) {S : Finset A} (hS : S.card ≤ d) :
    Set.InjOn (addr d hd S) ↑S := by
  intro i hi j hj h
  change i ∈ S at hi
  change j ∈ S at hj
  unfold addr at h
  rw [dite_eq_left ⟨hS,hi⟩,dite_eq_left ⟨hS,hj⟩] at h
  exact congrArg Subtype.val ((number S hS).injective h)
lemma halfCube {A : Type} (D : Finset A) (a : A) (ha : a ∈ D) :
    (D.powerset.filter fun U => a ∈ U).card ≥ 2^(D.card-1) := by
  rw [← card_erase_of_mem ha,← card_powerset]
  apply card_le_card_of_injOn (fun s => insert a s)
  · exact fun s hs => mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset ha ((mem_powerset.mp hs).trans (erase_subset ..))),mem_insert_self ..⟩
  · intro s hs t ht he
    have n1 : a ∉ s := fun h => notMem_erase _ _ (mem_powerset.mp hs h)
    have n2 : a ∉ t := fun h => notMem_erase _ _ (mem_powerset.mp ht h)
    simpa [erase_insert n1,erase_insert n2] using congrArg (fun U : Finset A => U.erase a) he
end SesamePalette
end
open SesamePalette
set_option maxHeartbeats 1800000 in

theorem Conjectures.SampleCompression.PointedSubsetColoring : (by
  classical
  exact ∀ q r : ℕ, 0 < q → 0 < r →
    let m := 20 * Nat.clog 2 (q*r + 1)
    let N := q * ((m+4)*r + r)
    ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ 2^N →
      ∃ color : Finset Y → Fin N, ∀ D : Finset Y, D.card = m →
        ∀ p ∈ D, ∀ i : Fin N, ∃ U ⊆ D, p ∈ U ∧ color U = i) := by
  classical
  intro q r hq hr m N Y _ hy
  let a := Nat.clog 2 (q*r+1)
  have ha : 0 < a := Nat.clog_pos (by decide) (by have := Nat.mul_pos hq hr; omega)
  let A := 2^a
  have ha' : a < A := Nat.lt_two_pow_self
  have hm : m = 20*a := rfl
  have ht : 0 < N := by unfold N; positivity
  have hqr : q*r+1 ≤ A := Nat.le_pow_clog (by decide) _
  have h1 : m + 5 ≤ 25*A := by omega
  have h2 : N ≤ 25*A^2 := calc
    _ = (m+5)*(q*r) := by unfold N; ring
    _ ≤ 25*A*A := Nat.mul_le_mul h1 (by omega)
    _ = _ := by ring
  let K := N*(m+2)
  have hn : (Fintype.card Y)^m * Fintype.card Y * N < 2^K := by
    rw [← pow_succ]
    calc
      _ ≤ (2^N)^(m+1) * N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy _)
      _ < (2^N)^(m+1) * 2^N := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
      _ = _ := by rw [← pow_succ,← pow_mul]
  have hs : N*K ≤ 2^(m-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m),hm,mul_comm 20,pow_mul]
    calc
      _ ≤ 2*(25*A^2*(25*A^2*(25*A))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 (Nat.mul_le_mul h2 (by omega)))
      _ = A^5 * 31250 := by ring
      _ ≤ A^5 * A^15 := Nat.mul_le_mul_left _ (le_trans (by decide : 31250 ≤ 2^15)
        (Nat.pow_le_pow_left (by omega : 2 ≤ A) 15))
      _ = A^20 := (pow_add _ 5 15).symm
  let fam := (univ : Finset Y).powersetCard m
  let events := ((fam ×ˢ (univ : Finset Y)) ×ˢ (univ : Finset (Fin N))).filter (fun e => e.1.2 ∈ e.1.1)
  have hcard : events.card < 2^K := by
    apply lt_of_le_of_lt _ hn
    refine (card_filter_le ..).trans ?_
    simp only [fam,card_product,card_univ,Fintype.card_fin,card_powersetCard]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow ..))
  let sub := fun e : (Finset Y × Y) × Fin N => e.1.1.powerset.filter (fun U => e.1.2 ∈ U)
  let f := fun e : (Finset Y × Y) × Fin N => fun _ : Finset Y => e.2
  have size (e) (he : e ∈ events) : N*K ≤ (sub e).card := by
    obtain ⟨hh,hi⟩ := mem_filter.mp he
    have heq := (mem_powersetCard.mp (mem_product.mp (mem_product.mp hh).1).1).2
    apply hs.trans
    rw [← heq]
    exact halfCube _ _ hi
  obtain ⟨c,hc⟩ := color events sub f ht hcard size
  refine ⟨c,?_⟩
  intro D hd' i hi j
  have he : ((D,i),j) ∈ events := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hd'⟩,mem_univ _⟩,mem_univ _⟩,hi⟩
  obtain ⟨U,hU,hu⟩ := hc _ he
  exact ⟨U,mem_powerset.mp (mem_filter.mp hU).1,(mem_filter.mp hU).2,
    hu⟩
