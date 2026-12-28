import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Descent

-- Twists.Network
section

namespace HqqPT

/-- One new prime for each noncentral vertex of the two stars.
The original vertices are J, the extra centre b and the primes K. -/
structure Network (J K L : Finset ℕ) (a b : ℕ) (f : ℕ → ℕ) : Prop where
  left : a ∈ J
  apart : Disjoint J K
  fresh : b ∉ J ∪ K
  image : L = ((J.erase a) ∪ K).image f
  distinct : Set.InjOn f ↑(J.erase a ∪ K)
  disjoint : Disjoint (insert b (J ∪ K)) L
  primes : ∀ l ∈ L, Nat.Prime l ∧ l % 8 = 1
  isolated : ∀ l ∈ L, ∀ t ∈ L, bit l t = 0
  adj : ∀ x ∈ J.erase a ∪ K, ∀ p ∈ insert b (J ∪ K),
    bit p (f x) = if p = (if x ∈ J then a else b) ∨ p = x then 1 else 0
  symm : ∀ l ∈ L, ∀ p ∈ insert b (J ∪ K), bit l p = bit p l

end HqqPT

end

-- Twists.Areas
section

/-! Squarefree areas for the paired descent equations of `Kernel`
(Bhargava–Burungale, 2611.16130v2, §2). The two prime sets come from
`Network`: adjoining the primes of `k` gives the second area. -/

namespace HqqPT

/-- Take each vertex of the first prime set exactly once. The new centre
changes the residue from 7 to 5 modulo 8, while each leaf and the factor
`k` contribute 1 modulo 8. -/
theorem areas {j k b a : ℕ} {L : Finset ℕ} {f : ℕ → ℕ}
    (h : Network j.primeFactors k.primeFactors L a b f) (hj : Squarefree j)
    (hk : Squarefree k) (hj8 : j % 8 = 7) (hk8 : k % 8 = 1)
    (hp : b.Prime) (hb : b % 8 = 3) :
    ∃ n : ℕ, 0 < n ∧ Squarefree n ∧ n % 8 = 5 ∧ j ∣ n ∧ n.Coprime k ∧
      Squarefree (n*k) ∧ (n*k) % 8 = 5 ∧
      n.primeFactors = j.primeFactors ∪ insert b (∅ : Finset ℕ) ∪ L ∧
      (n*k).primeFactors = j.primeFactors ∪ insert b k.primeFactors ∪ L := by
  have fresh := h.fresh
  rw [Finset.mem_union, not_or] at fresh
  have disj := h.disjoint
  rw [Finset.disjoint_insert_left, Finset.disjoint_union_left] at disj
  obtain ⟨hbL, hjL, hkL⟩ := disj
  let n := ∏ p ∈ insert b j.primeFactors ∪ L, p
  have hnF : n.primeFactors = insert b j.primeFactors ∪ L := by
    apply Nat.primeFactors_prod
    intro p hmem
    rcases Finset.mem_union.mp hmem with hbase | hleaf
    · rcases Finset.mem_insert.mp hbase with rfl | hjp
      · exact hp
      · exact Nat.prime_of_mem_primeFactors hjp
    · exact (h.primes p hleaf).1
  have hn : Squarefree n := by
    simpa only [hnF] using Nat.squarefree_prod_primeFactors n
  have hnk : n.Coprime k := by
    rw [← Nat.disjoint_primeFactors hn.ne_zero hk.ne_zero, hnF,
      Finset.disjoint_union_left, Finset.disjoint_insert_left]
    exact ⟨⟨fresh.2, h.apart⟩, hkL.symm⟩
  have hn_eq : n = j * b * (∏ l ∈ L, l) := by
    unfold n
    rw [Finset.prod_union (Finset.disjoint_insert_left.mpr ⟨hbL, hjL⟩),
      Finset.prod_insert fresh.1, Nat.prod_primeFactors_of_squarefree hj, mul_comm b j]
  have hL8 : (∏ l ∈ L, l) % 8 = 1 := by
    change (∏ l ∈ L, l) ≡ 1 [MOD 8]
    exact Nat.ModEq.prod_one fun l hl => (h.primes l hl).2
  have hn8 : n % 8 = 5 := by
    rw [hn_eq, Nat.mul_mod, Nat.mul_mod j b, hj8, hb, hL8]
  refine ⟨n, Nat.pos_of_ne_zero hn.ne_zero, hn, hn8, ?_, hnk,
    (Nat.squarefree_mul hnk).mpr ⟨hn, hk⟩, ?_, ?_, ?_⟩
  · rw [hn_eq, mul_assoc]
    exact dvd_mul_right j _
  · rw [Nat.mul_mod, hn8, hk8]
  · rw [hnF, Finset.union_insert, Finset.union_empty]
  · rw [hnk.primeFactors_mul, hnF, Finset.union_right_comm, Finset.insert_union,
      Finset.union_insert]

end HqqPT

end

-- Twists.Arms
section

/-!
The two subdivided stars of Bhargava–Burungale, 2611.16130v2, Theorem 2.3.
Restricting the original vertices to J ∪ insert b R keeps every inserted
vertex. When its leaf is omitted, its sole remaining neighbour is b.
-/

namespace HqqPT.Stars

open Finset

variable {J K L : Finset ℕ} {a b : ℕ} {f : ℕ → ℕ}

/-- Neither centre is a leaf. Thus the only way a leaf x can see f y
is x = y, which injectivity converts to equality of the inserted vertices. -/
private theorem leaf_unique (h : Network J K L a b f) {x : ℕ}
    (hx : x ∈ J.erase a ∪ K) :
    ∀ t ∈ L, bit x t = if t = f x then 1 else 0 := by
  have hx' : x ∈ J ∪ K ∧ x ≠ a := by
    rcases mem_union.mp hx with hj | hk
    · exact ⟨mem_union_left _ (mem_erase.mp hj).2, (mem_erase.mp hj).1⟩
    · exact ⟨mem_union_right _ hk, fun e =>
        disjoint_left.mp h.apart (e.symm ▸ h.left) hk⟩
  have hxb : x ≠ b := fun e => h.fresh (e ▸ hx'.1)
  intro t ht
  rw [h.image] at ht
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
  have hn : x ≠ (if y ∈ J then a else b) := by
    split
    · exact hx'.2
    · exact hxb
  rw [h.adj y hy x (mem_insert_of_mem hx'.1)]
  have iffxy : f y = f x ↔ x = y :=
    ⟨fun he => (h.distinct hy hx he).symm, fun he => congrArg f he.symm⟩
  simp only [hn, false_or, iffxy]

private theorem link_support {S U : Finset ℕ} {c x l : ℕ}
    (hc : c ∈ U) (e : Link S U L c x l) :
    ∀ q ∈ S, q ∉ U → bit l q = 0 := by
  intro q hq hn
  rw [e.pair q hq, ite_eq_right]
  rintro (rfl | rfl)
  · exact hn hc
  · exact hn e.leaf

theorem arms (h : Network J K L a b f) (R : Finset ℕ) (hr : R = ∅ ∨ R = K) :
    let V := insert b R
    let S := J ∪ V ∪ L
    Parts S J V L ∧ Side S J L a ∧ Side S V L b ∧ Neutral S L ∧
    (∀ l ∈ L, (∃ x, Link S J L a x l) ∨ (∃ x, Link S V L b x l) ∨ Pin S b l) := by
  let V := insert b R
  let S := J ∪ V ∪ L
  have hR : R ⊆ K := by rcases hr with rfl | rfl <;> simp
  have hb : b ∈ V := mem_insert_self _ _
  have huv : Disjoint J V := by
    refine disjoint_left.mpr fun x hx hv => ?_
    rcases mem_insert.mp hv with rfl | hrx
    · exact h.fresh (mem_union_left _ hx)
    · exact disjoint_left.mp h.apart hx (hR hrx)
  have sub : J ∪ V ⊆ insert b (J ∪ K) := by
    intro q hq
    rcases mem_union.mp hq with hj | hv
    · exact mem_insert_of_mem (mem_union_left _ hj)
    rcases mem_insert.mp hv with rfl | hrq
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_right _ (hR hrq))
  have parts : Parts S J V L := ⟨rfl, huv, h.disjoint.mono_left sub⟩
  have neutral : Neutral S L := by
    constructor
    · intro l hl
      obtain ⟨hp, hm⟩ := h.primes l hl
      have hn : l ≠ 2 := by omega
      rw [negBit_mod hp hn, bit_two_mod hp hn, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨rfl, rfl⟩
    · intro l hl p hp
      rcases mem_union.mp hp with ho | ht
      · exact (h.symm l hl p (sub ho)).symm
      · rw [h.isolated p ht l hl, h.isolated l hl p ht]
  have aux (x : ℕ) (hx : x ∈ J.erase a ∪ K) : f x ∈ L := by
    rw [h.image]
    exact mem_image_of_mem f hx
  -- Extend the original adjacency formula by zero on the inserted vertices.
  have pair (x : ℕ) (hx : x ∈ J.erase a ∪ K) (q : ℕ) (hq : q ∈ S) :
      bit (f x) q = if q = (if x ∈ J then a else b) ∨ q = x then 1 else 0 := by
    rcases mem_union.mp hq with ho | hl
    · rw [h.symm _ (aux x hx) _ (sub ho), h.adj x hx _ (sub ho)]
    have hn : q ∉ insert b (J ∪ K) := disjoint_right.mp h.disjoint hl
    rw [h.isolated _ (aux x hx) _ hl, ite_eq_right]
    intro he
    apply hn
    rcases he with rfl | rfl
    · split
      · exact mem_insert_of_mem (mem_union_left _ h.left)
      · exact mem_insert_self _ _
    · apply mem_insert_of_mem
      exact (union_subset_union (erase_subset a J) (Subset.refl K)) hx
  have leftLink (x : ℕ) (hx : x ∈ J) (hne : x ≠ a) : Link S J L a x (f x) := by
    have hd : x ∈ J.erase a ∪ K := mem_union_left _ (mem_erase.mpr ⟨hne, hx⟩)
    exact ⟨hx, hne, aux x hd, by simpa only [ite_eq_left hx] using pair x hd, leaf_unique h hd⟩
  have rightLink (x : ℕ) (hx : x ∈ V) (hne : x ≠ b) : Link S V L b x (f x) := by
    have hd : x ∈ J.erase a ∪ K :=
      mem_union_right _ (hR ((mem_insert.mp hx).resolve_left hne))
    have hn : x ∉ J := disjoint_right.mp huv hx
    exact ⟨hx, hne, aux x hd, by simpa only [ite_eq_right hn] using pair x hd, leaf_unique h hd⟩
  have cover : ∀ l ∈ L, (∃ x, Link S J L a x l) ∨ (∃ x, Link S V L b x l) ∨ Pin S b l := by
    intro l hl
    rw [h.image] at hl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
    rcases mem_union.mp hx with hj | hk
    · exact .inl ⟨x, leftLink x (mem_erase.mp hj).2 (mem_erase.mp hj).1⟩
    have hne : x ≠ b := fun e => h.fresh (mem_union_right _ (e ▸ hk))
    by_cases hv : x ∈ V
    · exact .inr (.inl ⟨x, rightLink x hv hne⟩)
    have hn : x ∉ J := disjoint_right.mp h.apart hk
    have hnL : x ∉ L :=
      disjoint_left.mp h.disjoint (mem_insert_of_mem (mem_union_right _ hk))
    have hnS : x ∉ S := by simp [S, hn, hv, hnL]
    refine .inr (.inr ?_)
    intro q hq
    have hqx : q ≠ x := fun e => hnS (e ▸ hq)
    simp only [pair x hx q hq, ite_eq_right hn, hqx, or_false]
  have support (l : ℕ) (hl : l ∈ L) :
      (∀ q ∈ S, q ∉ J → bit l q = 0) ∨ (∀ q ∈ S, q ∉ V → bit l q = 0) := by
    rcases cover l hl with ⟨x, e⟩ | ⟨x, e⟩ | pin
    · exact .inl (link_support h.left e)
    · exact .inr (link_support hb e)
    · right
      intro q hq hn
      have hqb : q ≠ b := fun eq => hn (eq.symm ▸ hb)
      rw [pin q hq, ite_eq_right hqb]
  refine ⟨parts, ⟨h.left, fun x hx hn => ⟨f x, leftLink x hx hn⟩, ?_⟩,
    ⟨hb, fun x hx hn => ⟨f x, rightLink x hx hn⟩, ?_⟩, neutral, cover⟩
  · intro l hl
    rcases support l hl with hj | hv
    · exact .inr hj
    · exact .inl fun q hq => hv q (parts.first hq) (disjoint_left.mp huv hq)
  · intro l hl
    rcases support l hl with hj | hv
    · exact .inl fun q hq => hj q (parts.swap.first hq) (disjoint_right.mp huv hq)
    · exact .inr hv

end HqqPT.Stars

end

-- Twists.BuildNetwork
section

/-! Constructing the two stars. The CRT choice fixes the symbols with the
new prime in the second argument. Quadratic reciprocity supplies the reverse
direction because each new prime is 1 modulo 8. -/

namespace HqqPT

private theorem bit_symm_of_one_mod_eight {q p : ℕ}
    (hq : q.Prime) (h8 : q % 8 = 1) (hp : p.Prime) (hp2 : p ≠ 2) :
    bit q p = bit p q := by
  by_cases he : q = p
  · rw [he]
  have hq2 : q ≠ 2 := by omega
  have hn : negBit q = 0 := by
    rw [negBit_mod hq hq2, ite_eq_right (by omega : q % 4 ≠ 3)]
  rw [← CharTwo.add_eq_zero, bit_recip hq hp hq2 hp2 he, hn, zero_mul]

/-- Keep the original vertices R fixed throughout the induction on the labels T.
Each new prime realizes its prescribed column on R and has zero symbol against
all primes chosen in earlier steps. -/
private theorem assign_primes (R : Finset ℕ) (hp : ∀ p ∈ R, Nat.Prime p ∧ p ≠ 2)
    (g : ℕ → ℕ → ZMod 2) (T : Finset ℕ) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑T ∧ Disjoint R (T.image f) ∧
      (∀ l ∈ T.image f, Nat.Prime l ∧ l % 8 = 1) ∧
      (∀ l ∈ T.image f, ∀ t ∈ T.image f, bit l t = 0) ∧
      (∀ x ∈ T, ∀ p ∈ R, bit p (f x) = g x p) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨id, by simp⟩
  | @insert x T hx ih =>
    obtain ⟨f, hinj, hd, hprime, hiso, hadj⟩ := ih
    have hodd : ∀ p ∈ T.image f, Nat.Prime p ∧ p ≠ 2 := by
      intro p h
      obtain ⟨hpr, h8⟩ := hprime p h
      exact ⟨hpr, by omega⟩
    have hall : ∀ p ∈ R ∪ T.image f, Nat.Prime p ∧ p ≠ 2 := by
      intro p h
      exact (Finset.mem_union.mp h).elim (hp p) (hodd p)
    obtain ⟨q, hq, h8, hnew, hbits⟩ := choose_prime (R ∪ T.image f) hall
      (fun p => if p ∈ R then g x p else 0) 1 (Or.inl rfl)
    simp only [Finset.mem_union, not_or] at hnew
    have hzero (t : ℕ) (ht : t ∈ T.image f) : bit t q = 0 := by
      rw [hbits t (Finset.mem_union.mpr (.inr ht)), ite_eq_right (Finset.disjoint_right.mp hd ht)]
    let f' := Function.update f x q
    have hfx : f' x = q := Function.update_self x q f
    have same : Set.EqOn f f' ↑T := by
      intro y hy
      have hyx : y ≠ x := by
        rintro rfl
        exact hx hy
      exact (Function.update_of_ne hyx q f).symm
    refine ⟨f', ?_⟩
    rw [Finset.image_insert, hfx, ← Finset.image_congr same]
    refine ⟨?_, Finset.disjoint_insert_right.mpr ⟨hnew.1, hd⟩, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert (show x ∉ (T : Set ℕ) from hx)]
      refine ⟨hinj.congr same, ?_⟩
      rw [hfx, ← Finset.coe_image, ← Finset.image_congr same]
      exact hnew.2
    · rw [Finset.forall_mem_insert]
      exact ⟨⟨hq, h8⟩, hprime⟩
    · simp only [Finset.forall_mem_insert]
      refine ⟨⟨by simp [bit], ?_⟩, fun l hl => ⟨hzero l hl, hiso l hl⟩⟩
      intro t ht
      rw [bit_symm_of_one_mod_eight hq h8 (hodd t ht).1 (hodd t ht).2, hzero t ht]
    · intro y hy p hpr
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [hfx, hbits p (Finset.mem_union.mpr (.inl hpr)), ite_eq_left hpr]
      · rw [← same hy, hadj y hy p hpr]

/-- Label each noncentral vertex by a distinct auxiliary prime joined exactly
to that vertex and its own centre among the original primes. -/
theorem build_network {J K : Finset ℕ} {a b : ℕ} (ha : a ∈ J) (hd : Disjoint J K)
    (hb : b ∉ J ∪ K) (hp : ∀ p ∈ insert b (J ∪ K), Nat.Prime p ∧ p ≠ 2) :
    ∃ (L : Finset ℕ) (f : ℕ → ℕ), Network J K L a b f := by
  obtain ⟨f, hinj, hdis, hprime, hiso, hadj⟩ := assign_primes (insert b (J ∪ K)) hp
    (fun x p => if p = (if x ∈ J then a else b) ∨ p = x then 1 else 0) (J.erase a ∪ K)
  refine ⟨(J.erase a ∪ K).image f, f, ha, hd, hb, rfl, hinj, hdis, hprime, hiso, hadj, ?_⟩
  intro l hl p hpr
  exact bit_symm_of_one_mod_eight (hprime l hl).1 (hprime l hl).2 (hp p hpr).1 (hp p hpr).2

end HqqPT

end

-- Twists.Rigidity
section

namespace HqqPT.Stars

open Finset

variable {S U V L : Finset ℕ} {a b : ℕ} {A B : ℕ → F₂}

theorem Configuration.centres (g : Configuration S U V L a b) (e : Equations S A B) :
    B a = A a ∧ A b = 0 ∧ B b = 0 := by
  obtain ⟨r, _⟩ := aggregate g.parts g.left g.right g.neutral e
  obtain ⟨s, t⟩ := aggregate g.parts.swap g.right g.left g.neutral e
  rw [g.forward, g.negLeft, one_mul, one_mul] at r
  rw [g.reverse, g.negRight, zero_mul, one_mul] at s
  rw [g.reverse, g.negRight, g.twoRight, zero_mul, one_mul, one_mul,
    ← s, zero_add] at t
  rw [← t, add_zero] at r
  exact ⟨r.symm, t.symm, s.symm⟩

private theorem aux_zero {f : ℕ → F₂} (g : Configuration S U V L a b)
    (z : ∀ p ∈ S, row S f p = 0)
    (zu : ∀ p ∈ U, f p = 0) (zv : ∀ p ∈ V, f p = 0) :
    ∀ l ∈ L, f l = 0 := by
  have ha := zu _ g.left.center
  have hb := zv _ g.right.center
  have hu : ∀ p ∈ U, f p = f a := fun p hp => (zu p hp).trans ha.symm
  have hv : ∀ p ∈ V, f p = f b := fun p hp => (zv p hp).trans hb.symm
  intro l hl
  rcases g.cover l hl with ⟨x,h⟩ | ⟨x,h⟩ | h
  · have eq := leaf_row g.parts h hu hv
    rw [z x (g.parts.first h.leaf), ha, hb, zero_add, mul_zero, zero_add, zero_add] at eq
    exact eq.symm
  · have eq := leaf_row g.parts.swap h hv hu
    rw [z x (g.parts.swap.first h.leaf), hb, ha, zero_add, mul_zero, zero_add, zero_add] at eq
    exact eq.symm
  · have eq := row_pin h (g.parts.swap.first g.right.center) f
    rw [z l (g.parts.last hl), hb, add_zero] at eq
    exact eq.symm

theorem Configuration.rigid (g : Configuration S U V L a b) : Rigid S U := by
  intro A B e
  obtain ⟨za,zb⟩ := g.neutral.zero_rows g.parts.last e
  have au := g.left.constant g.parts.first za
  have av := g.right.constant g.parts.swap.first za
  have bu := g.left.constant g.parts.first zb
  have bv := g.right.constant g.parts.swap.first zb
  obtain ⟨ba,ab,bb⟩ := g.centres e
  have zl : ∀ l ∈ L, A l = 0 := by
    intro l hl
    rcases g.cover l hl with ⟨x,h⟩ | ⟨x,h⟩ | h
    · have eq := leaf_row g.parts h au av
      rw [(e _ (g.parts.first h.leaf)).1, bu x h.leaf, ba, ab, add_zero,
        g.fromLeaf x h.leaf h.diff, add_mul, one_mul, add_add_add_comm, cancel,
        zero_add] at eq
      exact add_left_cancel (eq.symm.trans (add_zero _).symm)
    · have eq := leaf_row g.parts.swap h av au
      rw [(e _ (g.parts.swap.first h.leaf)).1, bv x h.leaf, bb, ab,
        g.toLeaf x h.leaf h.diff, zero_mul, mul_zero, zero_add, zero_add] at eq
      exact eq.symm
    · have eq := row_pin h (g.parts.swap.first g.right.center) A
      rw [za _ hl, ab, add_zero] at eq
      exact eq.symm
  by_cases ha : A a = 0
  · left
    have zu : ∀ p ∈ U, B p = 0 := fun p hp => (bu p hp).trans (ba.trans ha)
    have zv : ∀ p ∈ V, B p = 0 := fun p hp => (bv p hp).trans bb
    have zA : ∀ p ∈ S, A p = 0 := by
      intro p hp
      rw [g.parts.union] at hp
      rcases mem_union.mp hp with huv | hl
      · rcases mem_union.mp huv with hu | hv
        · exact (au p hu).trans ha
        · exact (av p hv).trans ab
      · exact zl p hl
    have zrow : ∀ p ∈ S, row S B p = 0 := by
      intro p hp
      have zr : row S A p = 0 := sum_eq_zero fun q hq => by
        rw [zA p hp, zA q hq, zero_add, mul_zero]
      rw [(e p hp).2, ← (e p hp).1, zr, zA p hp, mul_zero, zero_add]
    have bl := aux_zero g zrow zu zv
    intro p hp
    refine ⟨zA _ hp, ?_⟩
    rw [g.parts.union] at hp
    rcases mem_union.mp hp with huv | hl
    · exact (mem_union.mp huv).elim (zu p) (zv p)
    · exact bl p hl
  · right
    have binary : ∀ v : F₂, v ≠ 0 → v = 1 := by decide
    intro p hp
    split
    · next hu => exact (au p hu).trans (binary _ ha)
    · next hu =>
      rw [g.parts.union] at hp
      rcases mem_union.mp hp with huv | hl
      · exact (av p ((mem_union.mp huv).resolve_left hu)).trans ab
      · exact zl p hl

end HqqPT.Stars

end

-- Twists.Selection
section

/-! The same auxiliary primes work in both descent systems. -/

namespace HqqPT

open Finset

theorem selection {j k : ℕ} (h : Input j k) :
    ∃ n : ℕ, 0 < n ∧ Squarefree n ∧ n % 8 = 5 ∧ j ∣ n ∧ n.Coprime k ∧
      Squarefree (n*k) ∧ (n*k) % 8 = 5 ∧
      Rigid n.primeFactors j.primeFactors ∧ Rigid (n*k).primeFactors j.primeFactors := by
  obtain ⟨a,b,u⟩ := choose_pivot h
  have odd : ∀ p ∈ insert b (j.primeFactors ∪ k.primeFactors), Nat.Prime p ∧ p ≠ 2 := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · have h8 := u.b8
      exact ⟨u.prime, by omega⟩
    · exact h.old p hp
  obtain ⟨L,f,net⟩ := build_network u.first h.disj u.new odd
  obtain ⟨n,hn,hs,h8,hj,hc,ht,h8',hl,hr⟩ := areas net h.jsq h.ksq h.j8 h.k8 u.prime u.b8
  have rig (R : Finset ℕ) (hy : R = ∅ ∨ R = k.primeFactors) :
      Rigid (j.primeFactors ∪ insert b R ∪ L) j.primeFactors :=
    (u.configuration h hy (Stars.arms net R hy)).rigid
  refine ⟨n,hn,hs,h8,hj,hc,ht,h8',?_,?_⟩
  · rw [hl]
    exact rig _ (.inl rfl)
  · rw [hr]
    exact rig _ (.inr rfl)

end HqqPT

end

-- Twists.Reduction
section

namespace HqqPT

/-- Only a triangle on each selected system is needed. The same n and
the prescribed x-coordinate square class are conclusions of the reduction. -/
theorem paired_of_triangles
    (tri : ∀ N j : ℕ, Squarefree N → N % 8 = 5 → j ∣ N →
      j % 8 = 7 → Rigid N.primeFactors j.primeFactors → Triangle N)
    {j k : ℕ} (h : Input j k) : Target j k := by
  obtain ⟨n,hn,hs,h8,hj,hc,ht,h8',hl,hr⟩ := selection h
  have hd := hj.trans (dvd_mul_right n k)
  exact ⟨n,hn,hs,h8,hj,hc,
    pt_of_rigid hs h8 hj hl (tri _ _ hs h8 hj h.j8 hl),
    pt_of_rigid ht h8' hd hr (tri _ _ ht h8' hd h.j8 hr)⟩

end HqqPT

end
