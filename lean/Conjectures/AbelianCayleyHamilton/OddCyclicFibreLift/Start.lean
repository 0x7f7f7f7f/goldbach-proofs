import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Anchor
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Tags
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Reserve

open Equiv Finset
namespace Fibre
variable {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype Q] [DecidableEq Q] [Nonempty Q] {m t : ℕ}

omit [AddCommGroup A] [DecidableEq A] [Fintype Q] [Nonempty Q] in
private lemma dist {g : ℕ} (hm : 0 < m) (hg : g = m) (π : A → Q)
    (z : A → Fin g) (hf : ∀ q j, g * (univ.filter (fun x => π x = q ∧ z x = j)).card = m)
    (q : Q) : Set.InjOn (fun x => (z x).val) {x | π x = q} := by
  intro x hx y hy h
  have hc := Nat.eq_of_mul_eq_mul_left (hg.symm ▸ hm : 0 < g)
    ((hf q (z x)).trans (by rw [hg,mul_one] : m = g * 1))
  exact (card_le_one.mp hc.le) x (mem_filter.mpr ⟨mem_univ x,hx,rfl⟩)
    y (mem_filter.mpr ⟨mem_univ y,hy,Fin.ext h.symm⟩)

theorem start (a : A) (π : A → Q) (b : Fin t → Perm Q) (p : Fin t → Perm A)
    (j : Fin t) (g : Fin t → ℕ)
    (z : ∀ i, A → Fin (g i)) (u : ∀ i, Perm (Fin (g i)))
    (nz : a ≠ 0) (ho : Odd m) (per : m • a = 0)
    (hπ : Function.Surjective π) (ha : ∀ x, π (x+a) = π x)
    (hp : ∀ i x, π (p i x) = b i (π x))
    (hm : 16 * (t-1) + 12 ≤ m)
    (hmax : ∀ i, g i ≤ g j) (hg : ∀ i, 0 < g i) (hg' : ∀ i, g i ≤ m)
    (hu : ∀ i, (u i).IsCycleOn Set.univ)
    (hz : ∀ i x, z i (x+a) = u i (z i x))
    (he : ∀ i x y, z i x = z i y ↔ (p i).SameCycle x y)
    (hf : ∀ i q k, g i * (univ.filter (fun x => π x = q ∧ z i x = k)).card = m)
    (hs : ∀ q, (univ.filter (fun x => π x = q)).card = m)
    (B : Finset Q) (hB : g j -1 ≤ B.card)
    (R : Fin t → Finset Q) (her : R j = ∅)
    (hr : ∀ i, (R i).card ≤ 4) (hrm : ∀ i, ∀ x ∈ R i, g i = m)
    (hmat : ∀ i i' x y q, x ∈ R i → y ∈ R i' → touches (b i) x q → touches (b i') y q →
      i=i' ∧ x=y)
    (hind : ∀ i i' x y q, x ∈ R i → y ∈ R i' → touches (b i) x q → ¬ touches (b i') y (b j q)) :
    ∃ w : Q → A, (∀ q ∈ B, π (w q) = q) ∧ joined a (p j) (B.image w) ∧
     ∀ i, ∀ x ∈ R i, ∀ y ∈ R i, x ≠ y →
       ∀ X, π X = x → (∃ q ∈ B, meets (p j) (p i) (w q) X) →
       ∀ Y, π Y = y → (∃ q ∈ B, meets (p j) (p i) (w q) Y) → z i X ≠ z i Y := by
  classical
  have mp : 0 < m := by omega
  obtain ⟨H,c,r,hsu,hsz,htag,huse,hnum⟩ := tags b j R her hr hmat hind B
  have hcov (q : Q) (k : Fin (g j)) : ∃ x, π x=q ∧ z j x=k := by
    have h := hf j q k
    have hpos : 0 < (univ.filter (fun x => π x = q ∧ z j x = k)).card := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0, mul_zero] at h
      omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    exact ⟨x,(mem_filter.mp hx).2⟩
  have big (q) (hq : q ∈ H) : g j = m :=
    le_antisymm (hg' j) ((hrm _ _ (htag q hq).1).symm.trans_le (hmax _))
  have sy (q s : Q) : (c q = c s ∧ r q ≠ r s) → c s=c q ∧ r s ≠ r q :=
    fun ⟨e,n⟩ => ⟨e.symm,Ne.symm n⟩
  let L (q : Q) (X : A) := if touches (b (c q)) (r q) q then X else p j X
  let l (q : Q) (X : A) := (z (c q) (L q X)).val
  have hl (q) (hq : q ∈ H) : Set.InjOn (l q) {x | π x = q} := by
    have hh := dist mp (hrm _ _ (htag q hq).1) π (z (c q)) (hf (c q))
    intro X hx Y hy e
    change π X = q at hx
    change π Y = q at hy
    by_cases ht : touches (b (c q)) (r q) q
    · exact hh q hx hy (by simpa [l,L,ht] using e)
    exact (p j).injective (hh (b j q) ((hp _ _).trans (congrArg _ hx))
      ((hp _ _).trans (congrArg _ hy)) (by simpa [l,L,ht] using e))
  obtain ⟨v,hv,vi,hsep⟩ := reserve π (fun X => (z j X).val) l H
    (fun q s => c q = c s ∧ r q ≠ r s) (fun {q s} => sy q s) (fun _ e => e.2 rfl)
    (by omega) hnum hs (fun q hq => dist mp (big q hq) π (z j) (hf j) q) hl
  have hwid : H.card ≤ g j - 1 := by
    by_cases h : H.Nonempty
    · obtain ⟨q,hq⟩ := h
      rw [big q hq]
      omega
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _
  obtain ⟨w,hw,fixw,hj⟩ := anchor a π (p j) nz ho per hπ ha (hg j) (z j) (u j) (hu j)
    (hz j) (he j) hcov B H hB hsu hwid v hv
    (fun x hx y hy e => vi hx hy (congrArg Fin.val e))
  refine ⟨w,hw,hj,?_⟩
  have repr (i) (x) (hx : x ∈ R i) (X) (heX : π X = x)
      (hcX : ∃ q ∈ B, meets (p j) (p i) (w q) X) :
      ∃ q ∈ H, c q=i ∧ r q=x ∧ l q (v q) = (z i X).val := by
    obtain ⟨q,hq,Z,haZ,hbZ⟩ := hcX
    have t1 : touches (b j) q (π Z) := by
      rcases haZ with rfl|rfl
      · exact Or.inl (hw q hq).symm
      · exact Or.inr (by rw [hp,hw _ hq])
    have t2 : touches (b i) x (π Z) := by
      rcases hbZ with rfl|rfl
      · exact Or.inl heX.symm
      · exact Or.inr (by rw [hp,heX])
    obtain ⟨qt,ec,er⟩ := huse q hq i x hx ⟨_,t1,t2⟩
    have en : L q (w q) = Z := by
      unfold L
      rw [ec,er]
      rcases haZ with h|h
      · rw [ite_eq_left (by rwa [←h,hw _ hq] at t2)]
        exact h
      · rw [ite_eq_right (fun n => hind i i x x q hx hx n (by rwa [←h,hp,hw _ hq] at t2))]
        exact h
    refine ⟨q,qt,ec,er,?_⟩
    rw [←fixw q qt]
    unfold l
    rw [en,ec]
    rcases hbZ with rfl|rfl
    · rfl
    · exact congrArg Fin.val ((he _ _ _).mpr (Equiv.Perm.SameCycle.apply_left (Equiv.Perm.SameCycle.refl _ _)))
  intro i x hx y hy hn X ex Hx Y ey Hy e
  obtain ⟨q,hq,cq,rq,eq⟩ := repr i x hx X ex Hx
  obtain ⟨s,hs',cs,rs,es⟩ := repr i y hy Y ey Hy
  exact hsep q hq s hs' ⟨cq.trans cs.symm,by rwa [rq,rs]⟩
    (eq.trans ((congrArg Fin.val e).trans es.symm))
