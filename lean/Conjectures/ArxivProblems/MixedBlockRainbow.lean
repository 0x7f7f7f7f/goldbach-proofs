import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic
import Conjectures.ArxivProblems.MixedBlockRainbow.Algebra

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {A B D P : Type} [CommRing A] [CommRing B] [CommRing D] [Fintype P]

def below (n j : ℕ) := ∑ a ∈ range j, n.choose a

lemma below_succ (n j : ℕ) : below (n+1) j = below n (j-1) + below n j := by
  cases j with
  | zero => simp [below]
  | succ j =>
    simp only [Nat.succ_sub_one,below]
    rw [sum_range_succ',sum_range_succ' (fun i => n.choose i) j]
    simp [Nat.choose_succ_succ,sum_add_distrib,add_assoc]

def Profile (n : ℕ) (w : P → ℕ) : Prop :=
  ∀ j : ℕ, (∑ i, if w i < j then 1 else 0) = below n j

lemma Profile.next {n : ℕ} {w : P → ℕ} (h : Profile n w) :
    Profile (n+1) (fun i : Bool × P => i.1.toNat + w i.2) := by
  intro j
  rw [Fintype.sum_prod_type,Fintype.sum_bool,below_succ,← h,← h]
  simp only [Bool.toNat_true,Bool.toNat_false,zero_add]
  congr 1
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

lemma Profile.card {n : ℕ} {w : P → ℕ} (h : Profile n w) (j : ℕ) :
    Fintype.card {i // w i < j} = below n j := by
  rw [Fintype.card_subtype,← h,sum_boole,Nat.cast_id]

lemma below_zero : Profile 0 (fun _ : Unit => 0) := by
  intro j
  cases j with
  | zero => simp [below]
  | succ j =>
    simp only [below,sum_range_succ']
    simp

structure Columns (f : ℕ → A) (D P : Type) [CommRing D] [Fintype P] (q : ℕ) where
  tr : Trace A D
  w : P → ℕ
  weight : Profile (2*q) w
  col : P → A
  coeff : A → P → D
  expand (x : A) : x = ∑ i, col i * tr.up (coeff x i)
  high (s : ℕ) (i j : P) :
    2*q < 2*s + w i + w j → f s * col i * col j = 0

def Columns.base (f : ℕ → A) (h : ∀ s, 0 < s → f s = 0) :
    Columns f A Unit 0 where
  tr := Trace.base A
  w _ := 0
  weight := below_zero
  col _ := 1
  coeff x _ := x
  expand x := by simp [Trace.base]
  high s i j he := by rw [h s (by omega)]; simp

namespace Peel

variable (p : Peel A B)

def mark : Bool → Bool → A
  | false, false => 1
  | true, false => p.x
  | false, true => p.y
  | true, true => p.x*p.y

def select (z : A) : Bool → Bool → B
  | false, false => p.part z
  | true, false => p.fst z
  | false, true => p.snd z
  | true, true => p.rest z

lemma mark_high (a b c d : Bool) (h : 2 < a.toNat+b.toNat+c.toNat+d.toNat) :
    p.mark a b * p.mark c d = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num at h <;> simp only [mark]
  all_goals
    first
    | linear_combination p.x*p.yy
    | linear_combination p.y*p.xx
    | linear_combination p.y*p.y*p.xx

lemma mark_nonzero (a b c d : Bool) (h : 0 < a.toNat+b.toNat+c.toNat+d.toNat) :
    p.x*p.y * (p.mark a b * p.mark c d) = 0 :=
  by
    have aux (i j : Bool) (he : 0 < i.toNat+j.toNat) : p.x*p.y*p.mark i j = 0 :=
      p.mark_high true true i j (by simp; omega)
    by_cases hl : 0 < a.toNat+b.toNat
    · rw [← mul_assoc,aux _ _ hl,zero_mul]
    · rw [mul_comm (p.mark a b),← mul_assoc,aux _ _ (by omega),zero_mul]

end Peel

namespace Columns

variable {g : ℕ → B} {q : ℕ} (p : Peel A B) (t : Columns g D P q)

def extend : Columns (p.step g) D (Bool × Bool × P) (q+1) where
  tr := p.trace.comp t.tr
  w i := i.1.toNat + (i.2.1.toNat + t.w i.2.2)
  weight := by rw [show 2*(q+1) = 2*q+1+1 by omega]; exact t.weight.next.next
  col i := p.mark i.1 i.2.1 * p.up (t.col i.2.2)
  coeff z i := t.coeff (p.select z i.1 i.2.1) i.2.2
  expand z := by
    have e (i j : Bool) :
        (∑ k, p.mark i j * p.up (t.col k) *
           (p.trace.comp t.tr).up (t.coeff (p.select z i j) k)) =
          p.mark i j * p.up (p.select z i j) := by
      conv_rhs => rhs; rw [t.expand (p.select z i j)]
      simp only [map_sum,map_mul,mul_sum,Trace.comp,Peel.trace,RingHom.comp_apply,mul_assoc]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,e]
    simp only [Peel.mark,Peel.select,one_mul]
    linear_combination p.expand z
  high s i j h := by
    obtain ⟨a,b,i⟩ := i
    obtain ⟨c,d,j⟩ := j
    dsimp only at h ⊢
    let u := p.mark a b * p.mark c d
    have first : p.up (g s) * u * p.up (t.col i) * p.up (t.col j) = 0 := by
      by_cases h' : 2 < a.toNat+b.toNat+c.toNat+d.toNat
      · simp [u,p.mark_high a b c d h']
      · rw [mul_comm _ u,mul_assoc,mul_assoc,← map_mul,← map_mul]
        simp only [← mul_assoc,t.high s i j (by omega),map_zero,mul_zero]
    have last : p.push (previous g s) * u * p.up (t.col i) * p.up (t.col j) = 0 := by
      by_cases h' : 0 < a.toNat+b.toNat+c.toNat+d.toNat
      · change p.x*p.y*p.up (previous g s)*u*p.up _*p.up _ = 0
        rw [mul_right_comm (p.x*p.y) _ u,p.mark_nonzero _ _ _ _ h']
        simp
      · cases s with
        | zero => simp [previous]
        | succ s =>
          rw [mul_comm _ u,mul_assoc,mul_assoc,← map_mul,Peel.push_up,← mul_assoc (previous g _)]
          simp only [previous,t.high s i j (by omega),map_zero,mul_zero]
    unfold Peel.step
    unfold u at first last
    linear_combination first + last

end Columns

theorem Steps.columns {u : ℕ → D} {f : ℕ → A} {q : ℕ} (chain : Steps u f q)
    (hz : ∀ j, q < j → f j = 0) : ∃ (I : Type) (_ : Fintype I), Nonempty (Columns f D I q) := by
  induction chain with
  | done => exact ⟨Unit,inferInstance,⟨Columns.base _ hz⟩⟩
  | @more A B _ _ g q p _ ih =>
    have he (s : ℕ) (hs : q < s) : g s = 0 := (p.step_zero (hz (s+1) (by omega))).2
    obtain ⟨I,fin,⟨t⟩⟩ := ih he
    exact ⟨Bool × Bool × I,inferInstance,⟨Columns.extend p t⟩⟩

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {A D K V P I : Type} [CommRing A] [CommRing D] [Fintype P] [Fintype I]
  [Field K] [DecidableEq V] [Fintype V] {q t : ℕ} {f : ℕ → A}

def bands (q t : ℕ) := below (2*q) (q-t+1) + below (2*q) (q-t)

lemma bands_formula (q t : ℕ) :
    bands q t = 2 * (∑ i ∈ range (q-t), (2*q).choose i) + (2*q).choose (q-t) := by
  unfold bands below
  rw [sum_range_succ]
  omega

namespace Columns

variable (c : Columns f D P q)

abbrev Minor (j : ℕ) := {i // c.w i < j}
abbrev Major (j : ℕ) := {i // ¬c.w i < j}

def low (j : ℕ) (a : A) :=
  ∑ i : c.Minor j, c.col i.val * c.tr.up (c.coeff a i.val)

def upper (j : ℕ) (a : A) :=
  ∑ i : c.Major j, c.col i.val * c.tr.up (c.coeff a i.val)

lemma pieces (j : ℕ) (a : A) : c.low j a + c.upper j a = a := by
  rw [low,upper,Fintype.sum_subtype_add_sum_subtype (fun i => c.w i < j)
    (fun i => c.col i * c.tr.up (c.coeff a i))]
  exact (c.expand a).symm

lemma clear (a b : A) (t : ℕ) :
    f t * c.upper (q-t+1) a * c.upper (q-t) b = 0 := by
  rw [upper,upper,mul_sum _ _ (f t),sum_mul]
  apply sum_eq_zero
  intro i _
  rw [mul_sum]
  apply sum_eq_zero
  intro j _
  have hx := i.property
  have hy := j.property
  have e := c.high t i.val j.val (by omega)
  linear_combination
    c.tr.up (c.coeff a i.val) * c.tr.up (c.coeff b j.val) * e

abbrev Rows (t : ℕ) := c.Minor (q-t+1) ⊕ c.Minor (q-t)

lemma rows_card (t : ℕ) : Fintype.card (c.Rows t) = bands q t := by
  rw [Fintype.card_sum,c.weight.card,c.weight.card]
  rfl

def value (t : ℕ) (a b : A) := c.tr.out (f t * a * b)

def row (t : ℕ) (a : A) : c.Rows t → D :=
  Sum.elim (fun i => c.coeff a i.val)
    (fun j => c.value t (c.upper (q-t+1) a) (c.col j.val))

def column (t : ℕ) (b : A) : c.Rows t → D :=
  Sum.elim (fun i => c.value t (c.col i.val) b)
    (fun j => c.coeff b j.val)

lemma split_value (t : ℕ) (a b : A) :
    c.value t a b =
    c.value t (c.low (q-t+1) a) b +
      c.value t (c.upper (q-t+1) a) (c.low (q-t) b) := by
  unfold value
  rw [← map_add]
  congr 1
  linear_combination - (f t*b)*c.pieces (q-t+1) a -
    (f t*c.upper (q-t+1) a)*c.pieces (q-t) b + c.clear a b t

lemma contract (t : ℕ) (a b : A) :
    c.value t a b = ∑ l, c.row t a l * c.column t b l := by
  rw [c.split_value,Fintype.sum_sum_type]
  unfold row column low value
  simp only [Sum.elim_inl,Sum.elim_inr,mul_sum,sum_mul,map_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [← c.tr.linear]
    congr 1
    ring
  · apply sum_congr rfl
    intro i _
    rw [mul_comm _ (c.coeff b _),← c.tr.linear]
    congr 1
    ring

end Columns

theorem window_bound {u : ℕ → operators K V} (chain : Steps u f q)
    (hz : ∀ j, q < j → f j = 0) (a b : I → A)
    (test : ∀ i j, f t * a i * b j ≠ 0 ↔ i = j) :
    Fintype.card I ≤ bands q t * (Fintype.card V).choose (Fintype.card V / 2) := by
  obtain ⟨P,fin,⟨c⟩⟩ := chain.columns hz
  have aux (i : I) : ∃ d, c.tr.out (f t * a i * b i * d) ≠ 0 := by
    by_contra! he
    exact (test i i).mpr rfl (c.tr.faithful _ he)
  choose d hd using aux
  rw [← c.rows_card]
  apply module_bound (fun i => c.row t (a i)) (fun j => c.column t (b j * d j))
  · intro i
    rw [← c.contract,Columns.value,← mul_assoc]
    exact hd i
  · intro i j hn
    have e := not_ne_iff.mp (mt (test i j).mp hn)
    rw [← c.contract,Columns.value,← mul_assoc,e,zero_mul,map_zero]

theorem lower_bound {H : Finset (Finset V)}
    (hp : ∀ E ∈ H, E.card = 2) (hq : IsGreatest {n | Can H n ∅} q)
    (A B : I → Finset V)
    (test : ∀ i j, Disjoint (A i) (B j) ∧ Can H t (A i ∪ B j) ↔ i = j) :
    Fintype.card I ≤ bands q t *
      (Fintype.card V - 2*q).choose ((Fintype.card V - 2*q)/2) := by
  have eq : pairs H = H := filter_true_of_mem hp
  have h : Large H := fun E he => (hp E he).ge
  have sep := markers (Finset V)
  have mh := menu_height h sep (q := q) (by rwa [eq])
  obtain ⟨W,dec,fin,g,hd,hg⟩ := mh.reduce
  rw [show Fintype.card V - 2*q = Fintype.card W by omega]
  have hz (j : ℕ) (hj : q < j) : gamma (menu label H) j = 0 := by
    have no : ¬Can H j ∅ := fun he => hj.not_ge (hq.2 he)
    have z := not_ne_iff.mp (mt (gamma_block h sep j ∅).mp no)
    simpa [atom_unit] using z
  exact window_bound hg hz (fun i => atom (A i)) (fun i => atom (B i))
    (fun i j => (gamma_cross h sep _ _ _).trans (test i j))

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {V : Type} [DecidableEq V]
  {H s t u : Finset (Finset V)} {A B : Finset V} {k r : ℕ}

lemma support_union (s t : Finset (Finset V)) : Support (s ∪ t) = Support s ∪ Support t :=
  union_biUnion

lemma support_mem {E : Finset V} (he : E ∈ s) : E ⊆ Support s :=
  subset_biUnion_of_mem id he

lemma support_mono (h : t ⊆ s) : Support t ⊆ Support s :=
  biUnion_subset_iff_forall_subset.mpr fun _ he => support_mem (h he)

omit [DecidableEq V] in
lemma Packing.restrict (h : Packing s) (ht : t ⊆ s) : Packing t :=
  fun ⦃_⦄ hi ⦃_⦄ hj hne => h (ht hi) (ht hj) hne

lemma Packing.split (h : Packing s) (ht : t ⊆ s) (hu : u ⊆ s) (hd : Disjoint t u) :
    Disjoint (Support t) (Support u) := by
  unfold Support
  rw [disjoint_biUnion_left]
  intro i hi
  rw [disjoint_biUnion_right]
  exact fun j hj => h (ht hi) (hu hj) (disjoint_iff_ne.mp hd i hi j hj)

lemma Packing.join (hs : Packing s) (ht : Packing t) (hd : Disjoint (Support s) (Support t)) :
    Packing (s ∪ t) := by
  unfold Packing
  rw [coe_union]
  exact hs.union ht fun ⦃_⦄ hi ⦃_⦄ hj _ => hd.mono (support_mem hi) (support_mem hj)

lemma Large.apart (h : Large H) (hs : s ⊆ H) (hd : Disjoint (Support s) (Support t)) :
    Disjoint s t := by
  rw [disjoint_left]
  intro E he hf
  obtain ⟨v,hv⟩ := one_le_card.mp (show 1 ≤ E.card from le_trans (by decide) (h E (hs he)))
  exact disjoint_left.mp hd (support_mem he hv) (support_mem hf hv)

lemma Can.more {G : Finset (Finset V)} (h : H ⊆ G) (hc : Can H k A) : Can G k A := by
  obtain ⟨s,hs,he,hp,hd⟩ := hc
  exact ⟨s,hs.trans h,he,hp,hd⟩

lemma Can.attach (h : Large H) (hs : s ⊆ H) (hp : Packing s) (hd : Disjoint (Support s) A)
    (hc : Can H k (A ∪ Support s)) : Can H (k+s.card) A := by
  obtain ⟨t,ht,he,htp,htd⟩ := hc
  obtain ⟨ha,hb⟩ := disjoint_union_right.mp htd
  exact ⟨t ∪ s,union_subset ht hs,(card_union_of_disjoint (h.apart ht hb)).trans
    (by rw [he]),htp.join hp hb,by rw [support_union,disjoint_union_left]; exact ⟨ha,hd⟩⟩

def Rich (H : Finset (Finset V)) (r k : ℕ) (A : Finset V) : Prop :=
  ∃ s ⊆ H, s.card = r ∧ Packing s ∧ Disjoint (Support s) A ∧ k ≤ (pairs s).card

lemma Rich.can (h : Rich H r k A) : Can H r A := by
  obtain ⟨s,hs,he,hp,hd,_⟩ := h
  exact ⟨s,hs,he,hp,hd⟩

lemma Rich.extract (h : Rich H r k A) :
    ∃ t ⊆ H, t.card = r-k ∧ Packing t ∧ Disjoint (Support t) A ∧
      Can (pairs H) k (A ∪ Support t) := by
  obtain ⟨s,hs,he,hp,hd,hk⟩ := h
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq hk
  have sub : u ⊆ s := hu.trans (filter_subset _ _)
  have d : s \ u ⊆ s := sdiff_subset
  refine ⟨s \ u,d.trans hs,by rw [card_sdiff_of_subset sub,he,hc],hp.restrict d,
    hd.mono_left (support_mono d),u,?_,hc,hp.restrict sub,?_⟩
  · intro E hf
    exact mem_filter.mpr ⟨hs (sub hf),(mem_filter.mp (hu hf)).2⟩
  · exact disjoint_union_right.mpr ⟨hd.mono_left (support_mono sub),hp.split sub d disjoint_sdiff⟩

lemma combine_cuts (h : Large H) (hs : s ⊆ H) (ht : t ⊆ H)
    (hp : Packing s) (hq : Packing t) (ha : Disjoint (Support s) A)
    (hb : Disjoint (Support t) B) (hd : Disjoint (A ∪ Support s) (B ∪ Support t))
    (hc : Can (pairs H) k (A ∪ Support s ∪ (B ∪ Support t))) :
    Disjoint A B ∧ Can H (k+(s.card+t.card)) (A ∪ B) := by
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right] at hd
  obtain ⟨⟨hab,hat⟩,hsb,hst⟩ := hd
  have e : A ∪ Support s ∪ (B ∪ Support t) = A ∪ B ∪ Support (s ∪ t) := by
    rw [support_union]
    ac_rfl
  rw [e] at hc
  have d : Disjoint (Support (s ∪ t)) (A ∪ B) := by
    rw [support_union,disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨ha,hsb⟩,hat.symm,hb⟩
  have hc' := (hc.more (filter_subset _ _)).attach h (union_subset hs ht) (hp.join hq hst) d
  rw [card_union_of_disjoint (h.apart hs hst)] at hc'
  exact ⟨hab,hc'⟩

lemma keep_cuts (hp : Packing s) (hd : Disjoint (Support s) (A ∪ B)) (hab : Disjoint A B)
    (ht : t ⊆ s) (hc : Can H k (A ∪ B ∪ Support s)) :
    Disjoint (A ∪ Support t) (B ∪ Support (s \ t)) ∧
      Can H k (A ∪ Support t ∪ (B ∪ Support (s \ t))) := by
  obtain ⟨ha,hb⟩ := disjoint_union_right.mp hd
  constructor
  · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hab,ha.symm.mono_right (support_mono sdiff_subset)⟩,hb.mono_left (support_mono ht),
      hp.split ht sdiff_subset disjoint_sdiff⟩
  · have e : A ∪ Support t ∪ (B ∪ Support (s \ t)) = A ∪ B ∪ Support s := by
      rw [show Support s = Support t ∪ Support (s \ t) from
        (congrArg Support (union_sdiff_of_subset ht)).symm.trans (support_union _ _)]
      ac_rfl
    rwa [e]

variable {I : Type} [Fintype I] [Fintype V] {q : ℕ}

theorem spare_bound (h : Large H) (hq : IsGreatest {n | Can (pairs H) n ∅} q)
    (hk : k ≤ r)
    (A B : I → Finset V) (good : ∀ i, Disjoint (A i) (B i) ∧ Rich H r k (A i ∪ B i))
    (bad : ∀ i j, i ≠ j → Disjoint (A i) (B j) → ¬Can H r (A i ∪ B j)) :
    Fintype.card I * (r-k).choose ((r-k)/2) ≤ bands q k *
      (Fintype.card V - 2*q).choose ((Fintype.card V - 2*q)/2) := by
  choose s hs he hp hd hc using fun i => (good i).2.extract
  let m := (r-k)/2
  let J := (i : I) × ↥((s i).powersetCard m)
  let L (p : J) := A p.1 ∪ Support p.2.val
  let R (p : J) := B p.1 ∪ Support (s p.1 \ p.2.val)
  have card : Fintype.card J = Fintype.card I * (r-k).choose m := by
    unfold J
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe,card_powersetCard,he,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  rw [← card]
  apply lower_bound (fun _ hE => (mem_filter.mp hE).2) hq L R
  rintro ⟨i,t⟩ ⟨j,u⟩
  obtain ⟨ht,ct⟩ := mem_powersetCard.mp t.property
  obtain ⟨hu,cu⟩ := mem_powersetCard.mp u.property
  change Disjoint (A i ∪ Support t.val) (B j ∪ Support (s j \ u.val)) ∧
    Can (pairs H) k (A i ∪ Support t.val ∪ (B j ∪ Support (s j \ u.val))) ↔
      (⟨i,t⟩ : J) = ⟨j,u⟩
  constructor
  · rintro ⟨dis,can⟩
    have e : i = j := by
      by_contra ne
      have d : s j \ u.val ⊆ s j := sdiff_subset
      have join := combine_cuts h (ht.trans (hs i)) (d.trans (hs j)) ((hp i).restrict ht)
        ((hp j).restrict d) ((disjoint_union_right.mp (hd i)).1.mono_left (support_mono ht))
        ((disjoint_union_right.mp (hd j)).2.mono_left (support_mono d)) dis can
      have size : k + (t.val.card + (s j \ u.val).card) = r := by
        rw [ct,card_sdiff_of_subset hu,cu,he]
        unfold m
        omega
      rw [size] at join
      exact bad i j ne join.1 join.2
    subst j
    have dis' := (disjoint_union_right.mp (disjoint_union_left.mp dis).2).2
    have apart := h.apart (ht.trans (hs i)) dis'
    have sub : t.val ⊆ u.val := by
      intro E hE
      exact by_contra fun ne => disjoint_left.mp apart hE (mem_sdiff.mpr ⟨ht hE,ne⟩)
    have eq : t = u := Subtype.ext (eq_of_subset_of_card_le sub (by rw [ct,cu]))
    subst u
    rfl
  · intro e
    cases e
    exact keep_cuts (hp i) (hd i) (good i).1 ht (hc i)

theorem mixed_sides (h : Large H) (hq : IsGreatest {n | Can (pairs H) n ∅} q)
    (hk : k ≤ r) (A : I → Bool → Finset V) (hne : ∀ i b, (A i b).Nonempty)
    (good : ∀ i, Disjoint (A i false) (A i true) ∧ Rich H r k (A i false ∪ A i true))
    (bad : ∀ i j, i ≠ j → ∀ b c, Disjoint (A i b) (A j c) → ¬Can H r (A i b ∪ A j c)) :
    2 * Fintype.card I * (r-k).choose ((r-k)/2) ≤ bands q k *
      (Fintype.card V - 2*q).choose ((Fintype.card V - 2*q)/2) := by
  rw [← Fintype.card_bool,mul_comm _ (Fintype.card I),← Fintype.card_prod]
  apply spare_bound h hq hk (fun p : I × Bool => A p.1 p.2) (fun p => A p.1 (!p.2))
  · rintro ⟨i,b⟩
    cases b
    · exact good i
    · exact ⟨(good i).1.symm,by rw [union_comm]; exact (good i).2⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ ne dis
    by_cases eq : i = j
    · subst j
      have e : b = !c := by
        cases b <;> cases c <;> first | rfl | exact False.elim (ne rfl)
      change Disjoint (A i b) (A i (!c)) at dis
      rw [← e] at dis
      obtain ⟨v,hv⟩ := hne i b
      exact False.elim (disjoint_left.mp dis hv hv)
    · exact bad i j eq b (!c) dis

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {C : I → Finset (Finset V)} {H : Finset (Finset V)} {f : Finset V → I}

structure Assigned (C : I → Finset (Finset V)) (H : Finset (Finset V)) (f : Finset V → I) : Prop where
  distinct : Set.InjOn f H
  valid : ∀ E ∈ H, E ∈ C (f E)

def Rainbow (C : I → Finset (Finset V)) (n : ℕ) : Prop :=
  ∃ H : Finset (Finset V), H.card = n ∧ Packing H ∧ ∃ f, Assigned C H f

omit [DecidableEq V] [DecidableEq I] in
lemma Assigned.restrict (a : Assigned C H f) {s : Finset (Finset V)} (hs : s ⊆ H) :
    Assigned C s f := ⟨a.distinct.mono (coe_subset.mpr hs),fun E he => a.valid E (hs he)⟩

omit [DecidableEq V] [DecidableEq I] in
lemma Assigned.change {G : I → Finset (Finset V)} (a : Assigned C H f) (h : ∀ i, C i ⊆ G i) :
    Assigned G H f := ⟨a.distinct,fun E he => h _ (a.valid E he)⟩

lemma Assigned.includeBlock {i : I} {X : Finset V} (a : Assigned C H f) (h : X ∈ C i)
    (he : X ∉ H) (hi : i ∉ H.image f) :
    Assigned C (insert X H) (Function.update f X i) ∧
      (insert X H).image (Function.update f X i) = insert i (H.image f) := by
  have ne (Y) (hy : Y ∈ H) : Y ≠ X := by rintro rfl; contradiction
  have out (Y) (hy : Y ∈ H) : f Y ≠ i := fun e => hi (mem_image.mpr ⟨Y,hy,e⟩)
  constructor
  · constructor
    · intro Y hy Z hz eq
      rcases mem_insert.mp hy with hxy|hy <;> rcases mem_insert.mp hz with hxz|hz
      · exact hxy.trans hxz.symm
      · subst Y
        rw [Function.update_self,Function.update_of_ne (ne _ hz)] at eq
        exact False.elim (out _ hz eq.symm)
      · subst Z
        rw [Function.update_of_ne (ne _ hy),Function.update_self] at eq
        exact False.elim (out _ hy eq)
      · rw [Function.update_of_ne (ne _ hy),Function.update_of_ne (ne _ hz)] at eq
        exact a.distinct hy hz eq
    · intro Y hy
      rcases mem_insert.mp hy with rfl|hy
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne _ hy)]
        exact a.valid _ hy
  · rw [image_insert,Function.update_self]
    congr 1
    exact image_congr fun Y hy => Function.update_of_ne (ne _ hy) _ _

theorem representatives [Nonempty I] (s : Finset I) (C : I → Finset (Finset V)) :
    ∃ H : Finset (Finset V), ∃ f : Finset V → I,
      Assigned C H f ∧ H.image f ⊆ s ∧ IsAntichain (· ⊆ ·) (↑H : Set (Finset V)) ∧
      ∀ i ∈ s, i ∉ H.image f → ∀ X ∈ C i, ∃ E ∈ H, E ⊆ X := by
  induction s using Finset.strongInductionOn generalizing C with
  | _ s ih =>
    by_cases hn : (s.biUnion C).Nonempty
    · obtain ⟨X,hx,small⟩ := exists_min_image _ Finset.card hn
      obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hx
      let G (j : I) := (C j).filter (fun E => ¬X ⊆ E)
      obtain ⟨H,f,a,hf,ant,cov⟩ := ih (s.erase i) (erase_ssubset hi) G
      have sub (j : I) : G j ⊆ C j := filter_subset _ _
      have off : i ∉ H.image f := fun h => (mem_erase.mp (hf h)).1 rfl
      have no (Y) (hy : Y ∈ H) : ¬X ⊆ Y := (mem_filter.mp (a.valid Y hy)).2
      have ne : X ∉ H := fun h => no X h (Subset.refl _)
      obtain ⟨rep,hrep⟩ := (a.change sub).includeBlock hc ne off
      refine ⟨_,_,rep,?_,?_,?_⟩
      · rw [hrep,insert_subset_iff]
        exact ⟨hi,hf.trans (erase_subset _ _)⟩
      · intro Y hy Z hz hne hle
        rcases mem_insert.mp hy with hxy|hy <;> rcases mem_insert.mp hz with hxz|hz
        · exact hne (hxy.trans hxz.symm)
        · subst Y
          exact no _ hz hle
        · subst Z
          have hY := mem_biUnion.mpr ⟨f Y,(mem_erase.mp (hf (mem_image_of_mem f hy))).2,
            sub _ (a.valid Y hy)⟩
          exact hne (eq_of_subset_of_card_le hle (small Y hY))
        · exact ant hy hz hne hle
      · intro j hj he Y hy
        rw [hrep,mem_insert,not_or] at he
        by_cases hs : X ⊆ Y
        · exact ⟨X,mem_insert_self _ _,hs⟩
        obtain ⟨E,hE,hsub⟩ := cov j (mem_erase.mpr ⟨he.1,hj⟩) he.2 Y (mem_filter.mpr ⟨hy,hs⟩)
        exact ⟨E,mem_insert_of_mem hE,hsub⟩
    · refine ⟨∅,fun _ => Classical.arbitrary I,⟨by simp,by simp⟩,by simp,by simp,?_⟩
      intro i hi _ X hx
      exact False.elim (hn ⟨X,mem_biUnion.mpr ⟨i,hi,hx⟩⟩)

variable {r g : ℕ}

omit [DecidableEq I] in
lemma Assigned.zero (a : Assigned C H f) (hn : ¬Rainbow C (r+2)) :
    ¬Can H (r+2) ∅ := by
  rintro ⟨s,hs,he,hp,_⟩
  exact hn ⟨s,he,hp,f,a.restrict hs⟩

lemma Assigned.one (a : Assigned C H f) (hn : ¬Rainbow C (r+2))
    {i : I} (hi : i ∉ H.image f) {X : Finset V} (hx : X ∈ C i) (hx' : X.Nonempty) :
    ¬Can H (r+1) X := by
  rintro ⟨s,hs,he,hp,hd⟩
  have ex : X ∉ s := by
    obtain ⟨v,hv⟩ := hx'
    intro he
    exact disjoint_left.mp hd (support_mem he hv) hv
  have no : i ∉ s.image f := fun h => hi (image_mono f hs h)
  exact hn ⟨insert X s,by rw [card_insert_of_notMem ex,he],
    (insert_packing ex).mpr ⟨hp,hd.symm⟩,_,((a.restrict hs).includeBlock hx ex no).1⟩

lemma Assigned.two (a : Assigned C H f) (hn : ¬Rainbow C (r+2))
    {i j : I} (hi : i ∉ H.image f) (hj : j ∉ H.image f) (he : i ≠ j)
    {X Y : Finset V} (hx : X ∈ C i) (hy : Y ∈ C j)
    (hx' : X.Nonempty) (hy' : Y.Nonempty) (d : Disjoint X Y) :
    ¬Can H r (X ∪ Y) := by
  rintro ⟨s,hs,hc,hp,hd⟩
  obtain ⟨dx,dy⟩ := disjoint_union_right.mp hd
  have ex : X ∉ s := by
    obtain ⟨v,hv⟩ := hx'
    intro h
    exact disjoint_left.mp dx (support_mem h hv) hv
  have d' : Disjoint Y (Support (insert X s)) := by
    have e : Support (insert X s) = X ∪ Support s := by simp [Support]
    rw [e,disjoint_union_right]
    exact ⟨d.symm,dy.symm⟩
  have ey : Y ∉ insert X s := by
    obtain ⟨v,hv⟩ := hy'
    intro h
    exact disjoint_left.mp d' hv (support_mem h hv)
  have no : i ∉ s.image f := fun h => hi (image_mono f hs h)
  obtain ⟨b,eb⟩ := (a.restrict hs).includeBlock hx ex no
  have nj : j ∉ (insert X s).image (Function.update f X i) := by
    rw [eb,mem_insert,not_or]
    exact ⟨he.symm,fun h => hj (image_mono f hs h)⟩
  exact hn ⟨insert Y (insert X s),by rw [card_insert_of_notMem ey,card_insert_of_notMem ex,hc],
    (insert_packing ey).mpr ⟨(insert_packing ex).mpr ⟨hp,dx.symm⟩,d'⟩,_,(b.includeBlock hy ey nj).1⟩

omit [DecidableEq V] in
lemma small_width [Fintype V] (h : IsAntichain (· ⊆ ·) (↑H : Set (Finset V)))
    (hg : g ≤ Fintype.card V / 2) (hh : ∀ E ∈ H, E.card ≤ g) :
    H.card ≤ (Fintype.card V).choose g := by
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ Fintype.card V / 2) :
      (Fintype.card V).choose i ≤ (Fintype.card V).choose j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j he ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have pos : 0 < ((Fintype.card V).choose g : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsum : (∑ _E ∈ H, ((Fintype.card V).choose g : ℚ)⁻¹) ≤ 1 := by
    apply le_trans _ (lubell_yamamoto_meshalkin_inequality_sum_inv_choose h)
    exact sum_le_sum fun E he => inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos (card_le_univ E)))
      (Nat.mono_cast (mono _ g (hh E he) hg))
  rw [sum_const,nsmul_eq_mul,mul_inv_le_iff₀' pos,mul_one] at hsum
  exact_mod_cast hsum

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {V : Type} [DecidableEq V] {S H U : Finset (Finset V)} {g r t : ℕ}

def small (g : ℕ) (S : Finset (Finset V)) := S.filter (fun X => X.card ≤ g)

omit [DecidableEq V] in
lemma Large.live (h : Large H) {E : Finset V} (he : E ∈ H) : E.Nonempty :=
  one_le_card.mp ((show 1 ≤ 2 by decide).trans (h E he))

lemma Large.shrink (h : Large H) (hp : Packing U) (cov : ∀ X ∈ U, ∃ E ∈ H, E ⊆ X) :
    ∃ T ⊆ H, T.card = U.card ∧ Packing T ∧ Support T ⊆ Support U ∧ pairs U ⊆ pairs T := by
  classical
  have get (X : Finset V) : ∃ E, X ∈ U → E ∈ H ∧ E ⊆ X := by
    by_cases hx : X ∈ U
    · obtain ⟨E,he⟩ := cov X hx
      exact ⟨E,fun _ => he⟩
    · exact ⟨X,by simp [hx]⟩
  choose f hf using get
  have inj : Set.InjOn f U := by
    intro X hx Y hy he
    by_contra hn
    obtain ⟨x,hx'⟩ := h.live (hf X hx).1
    exact disjoint_left.mp (hp hx hy hn) ((hf X hx).2 hx') ((hf Y hy).2 (he ▸ hx'))
  refine ⟨U.image f,image_subset_iff.mpr (fun X hx => (hf X hx).1),
    card_image_of_injOn inj,?_,?_,?_⟩
  · intro X hx Y hy ne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    exact (hp ha hb (fun e => ne (congrArg f e))).mono (hf A ha).2 (hf B hb).2
  · apply biUnion_subset_iff_forall_subset.mpr
    intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    exact (hf A ha).2.trans (support_mem ha)
  · intro X hx
    obtain ⟨hX,hc⟩ := mem_filter.mp hx
    have eq := eq_of_subset_of_card_le (hf X hX).2 (hc.le.trans (h _ (hf X hX).1))
    exact mem_filter.mpr ⟨mem_image.mpr ⟨X,hX,eq⟩,hc⟩

lemma many_small [Fintype V] (h : Large S) (hp : Packing S) (he : S.card = r+2)
    (hg : 2 ≤ g) (bound : Fintype.card V + 2 < 2*r + 3*g + 3) :
    r ≤ (small g S).card := by
  have total : (∑ E ∈ S, E.card) ≤ Fintype.card V := by
    have hm := card_le_univ (Support S)
    rw [Support,card_biUnion hp] at hm
    exact hm
  have cost : ∑ E ∈ S, (2 + (g-1) * if E.card ≤ g then 0 else 1) ≤ Fintype.card V := by
    apply le_trans _ total
    apply sum_le_sum
    intro E hE
    have := h E hE
    split <;> simp <;> omega
  let p (X : Finset V) := X.card ≤ g
  have ff : ∑ E ∈ S, (if E.card ≤ g then 0 else 1 : ℕ) =
      (S.filter fun E => ¬p E).card := by
    simpa only [p,ite_not,Nat.cast_id] using sum_boole (R := ℕ) (fun E => ¬p E) S
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,ff] at cost
  have eq : (small g S).card + (S.filter fun E => ¬p E).card = S.card :=
    card_filter_add_card_filter_not p
  by_contra hn
  have three : 3 ≤ (S.filter fun E => ¬p E).card := by omega
  have := Nat.mul_le_mul_left (g-1) three
  omega

lemma few_small (h : Large H) (hp : Packing S) (he : S.card = r+2)
    (cov : ∀ X ∈ small g S, ∃ E ∈ H, E ⊆ X) (one : ∀ X ∈ S, ¬Can H (r+1) X) :
    (small g S).card ≤ r := by
  by_contra hn
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show r+1 ≤ (small g S).card by omega)
  have sub : U ⊆ S := hu.trans (filter_subset _ _)
  have diff : ¬ S ⊆ U := fun h => by have := card_le_card h; omega
  obtain ⟨X,hx,off⟩ := not_subset.mp diff
  obtain ⟨T,ht,ct,pt,dt,_⟩ := h.shrink (hp.restrict sub) (fun E hE => cov E (hu hE))
  have d : Disjoint (Support U) X := by
    rw [Support,disjoint_biUnion_left]
    exact fun Y hy => hp (sub hy) hx (by rintro rfl; contradiction)
  exact one X hx ⟨T,ht,ct.trans hc,pt,d.mono_left dt⟩

lemma get_sides (h : Large H) (hp : Packing S) (he : S.card = r+2)
    (hg : 2 ≤ g) (ht : t ≤ (pairs S).card)
    (cov : ∀ X ∈ small g S, ∃ E ∈ H, E ⊆ X) (hm : (small g S).card = r) :
    ∃ A : Bool → Finset V, (∀ b, A b ∈ S) ∧
      Disjoint (A false) (A true) ∧ Rich H r t (A false ∪ A true) := by
  let U := small g S
  have sub : U ⊆ S := filter_subset _ _
  have ct : (S \ U).card = 2 := by rw [card_sdiff_of_subset sub,he,hm]; omega
  obtain ⟨X,Y,ne,e⟩ := card_eq_two.mp ct
  have hx : X ∈ S \ U := by simp [e]
  have hy : Y ∈ S \ U := by simp [e]
  obtain ⟨hsx,offx⟩ := mem_sdiff.mp hx
  obtain ⟨hsy,offy⟩ := mem_sdiff.mp hy
  obtain ⟨T,hs,hc,hp',hd,hpairs⟩ := h.shrink (hp.restrict sub) cov
  have same : pairs S ⊆ pairs U := by
    intro Z hz
    obtain ⟨hh,ee⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh,ee.le.trans hg⟩,ee⟩
  let A (b : Bool) := if b then Y else X
  refine ⟨A,fun b => by cases b; exact hsx; exact hsy,hp hsx hsy ne,T,hs,hc.trans hm,hp',?_,
    ht.trans (card_le_card (same.trans hpairs))⟩
  apply Disjoint.mono_left hd
  change Disjoint (Support U) (X ∪ Y)
  rw [Support,disjoint_biUnion_left]
  intro Z hz
  exact disjoint_union_right.mpr ⟨hp (sub hz) hsx (by rintro rfl; contradiction),
    hp (sub hz) hsy (by rintro rfl; contradiction)⟩

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r t d q g : ℕ}

def center (n : ℕ) := n.choose (n/2)

def firstCap (m r q : ℕ) :=
  (2*q + if q ≤ r then 1 else 0) * center (m-2*q) / 2

def secondCap (m r t q : ℕ) :=
  bands q t * center (m-2*q) / (2 * center (r-t))

def spareCap (m r t : ℕ) :=
  (Icc t (r+1)).sup (fun q => min (firstCap m r q) (secondCap m r t q))

def cap (d r t : ℕ) :=
  (d+r+2).choose ((d-r+4)/3) + spareCap (d+r+2) r t

lemma center_pos (n : ℕ) : 0 < center n := Nat.choose_pos (Nat.div_le_self _ _)

lemma maximum_pairs (hz : ¬Can H (r+2) ∅) :
    ∃ q ≤ r+1, IsGreatest {n | Can (pairs H) n ∅} q := by
  classical
  let G := (Iic (r+1)).filter fun j => Can (pairs H) j ∅
  have non : G.Nonempty := by
    exact ⟨0,mem_filter.mpr ⟨mem_Iic.mpr (by omega),∅,by simp [Packing,Support]⟩⟩
  obtain ⟨q,hq,maxq⟩ := G.exists_max_image id non
  refine ⟨q,mem_Iic.mp (mem_filter.mp hq).1,(mem_filter.mp hq).2,?_⟩
  intro j hj
  apply maxq j
  refine mem_filter.mpr ⟨mem_Iic.mpr ?_,hj⟩
  by_contra hn
  obtain ⟨s,hs,he,hp,_⟩ := hj
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (show r+2 ≤ s.card by omega)
  exact hz ⟨u,hu.trans (hs.trans (filter_subset _ _)),hc,hp.restrict hu,by simp⟩

variable [Fintype V] [Fintype I]

theorem spare_cap (h : Large H) (hz : ¬Can H (r+2) ∅)
    (ht : t ≤ r) (A : I → Bool → Finset V) (hne : ∀ i b, (A i b).Nonempty)
    (ha : ∀ i b, ¬Can H (r+1) (A i b))
    (good : ∀ i, Disjoint (A i false) (A i true) ∧ Rich H r t (A i false ∪ A i true))
    (bad : ∀ i j, i ≠ j → ∀ b c, Disjoint (A i b) (A j c) → ¬Can H r (A i b ∪ A j c)) :
    Fintype.card I ≤ spareCap (Fintype.card V) r t := by
  by_cases hi : 0 < Fintype.card I
  · obtain ⟨q,hq,hm⟩ := maximum_pairs hz
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hi
    obtain ⟨_,_,_,_,_,s,hs,he,hp,_⟩ := (good i).2.extract
    have hmin : t ≤ q := hm.2 ⟨s,hs,he,hp,by simp⟩
    apply le_sup_of_le (mem_Icc.mpr ⟨hmin,hq⟩)
    apply le_min
    · rw [firstCap,Nat.le_div_iff_mul_le (by decide),mul_comm]
      exact two_sides h hm hz A hne ha (fun j => ⟨(good j).1,(good j).2.can⟩) bad
    · rw [secondCap,Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (center_pos _)),
        ← mul_assoc,mul_comm (Fintype.card I)]
      exact mixed_sides h hm ht A hne good bad
  · omega

variable [DecidableEq I] {C : I → Finset (Finset V)} {f : Finset V → I}

lemma rest_cost (a : Assigned C H f) (h : Large H) (hn : ¬Rainbow C (r+2))
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (hg : 2 ≤ g) (bound : Fintype.card V + 2 < 2*r + 3*g + 3)
    (ht : t ≤ r) (pairs_in : ∀ i, t ≤ (pairs (C i)).card)
    (cov : ∀ i, i ∉ H.image f → ∀ X ∈ small g (C i), ∃ E ∈ H, E ⊆ X) :
    (univ \ H.image f).card ≤ spareCap (Fintype.card V) r t := by
  let J := ↥(univ \ H.image f)
  have off (i : J) : i.val ∉ H.image f := (mem_sdiff.mp i.property).2
  have one (i : J) (X : Finset V) (hx : X ∈ C i.val) : ¬Can H (r+1) X :=
    a.one hn (off i) hx ((hl _).live hx)
  have size (i : J) : (small g (C i.val)).card = r :=
    le_antisymm (few_small h (hp _) (hc _) (cov _ (off i)) (one i))
      (many_small (hl _) (hp _) (hc _) hg bound)
  choose A ha hd hr using fun i : J =>
    get_sides h (hp i.val) (hc _) hg (pairs_in _) (cov _ (off i)) (size i)
  rw [← Fintype.card_coe]
  exact spare_cap h (a.zero hn) ht A (fun i b => (hl _).live (ha i b))
    (fun i b => one i _ (ha i b)) (fun i => ⟨hd i,hr i⟩)
    (fun i j he b c => a.two hn (off i) (off j) (mt Subtype.ext he)
      (ha i b) (ha j c) ((hl _).live (ha i b)) ((hl _).live (ha j c)))

theorem column_bound (hm : Fintype.card V = d+r+2) (hr : r+2 ≤ d)
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (ht : t ≤ r) (pairs_in : ∀ i, t ≤ (pairs (C i)).card)
    (hn : ¬Rainbow C (r+2)) : Fintype.card I ≤ cap d r t := by
  by_cases hi : 0 < Fintype.card I
  · let _ : Nonempty I := Fintype.card_pos_iff.mp hi
    let g := (d-r+4)/3
    let S := fun i => small g (C i)
    obtain ⟨H,f,a,sub,anti,cov⟩ := representatives univ S
    have valid : Assigned C H f := a.change (fun _ => filter_subset _ _)
    have h : Large H := fun E he => hl _ E (valid.valid E he)
    have hg : 2 ≤ g := by unfold g; omega
    have bound : Fintype.card V + 2 < 2*r + 3*g + 3 := by unfold g; omega
    have used := small_width anti (show g ≤ Fintype.card V/2 by unfold g; omega)
      (fun E he => (mem_filter.mp (a.valid E he)).2)
    have rest := rest_cost valid h hn hc hp hl hg bound ht pairs_in (fun i => cov i (mem_univ _))
    have total := card_sdiff_add_card_eq_card sub
    rw [card_image_of_injOn a.distinct,card_univ] at total
    rw [hm] at used rest
    change Fintype.card I ≤ (d+r+2).choose g + spareCap (d+r+2) r t
    omega
  · omega

theorem rainbow_of_cap (hm : Fintype.card V = d+r+2) (hr : r+2 ≤ d)
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (ht : t ≤ r) (pairs_in : ∀ i, t ≤ (pairs (C i)).card)
    (big : cap d r t < Fintype.card I) : Rainbow C (r+2) := by
  by_contra hn
  exact big.not_ge (column_bound hm hr hc hp hl ht pairs_in hn)

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {d n k : ℕ}

def target (d : ℕ) := (d+1).choose (d/2)

lemma target_pos (d : ℕ) : 0 < target d := Nat.choose_pos (by omega)

lemma center_even (k : ℕ) : center (2*k) = (2*k).choose k := by
  rw [center,show 2*k/2 = k by omega]

lemma center_odd (k : ℕ) : center (2*k+1) = (2*k+1).choose k := by
  rw [center,show (2*k+1)/2 = k by omega]

lemma center_up (k : ℕ) : center (2*k+2) = 2 * center (2*k+1) := by
  rw [center,show (2*k+2)/2 = k+1 by omega,center_odd,Nat.choose_succ_succ']
  have e := Nat.choose_symm (n := 2*k+1) (k := k) (by omega)
  rw [show 2*k+1-k = k+1 by omega] at e
  omega

lemma center_ratio (k : ℕ) : (k+1) * center (2*k+2) = (4*k+2) * center (2*k) := by
  rw [center_up,center_even,center_odd]
  have e := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k = k+1 by omega] at e
  nlinarith

lemma center_budget (k : ℕ) :
    2 ^ k ≤ (k+1) * center k := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _i ∈ range (k+1), center k := sum_le_sum fun i _ => Nat.choose_le_middle i k
    _ = _ := by simp

lemma center_double (n : ℕ) : 2 * center n ≤ center (n+2) := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd n
  · rw [show n = 2*k by omega]
    apply le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
    rw [center_ratio]
    nlinarith
  · rw [hk]
    have h := center_ratio (k+1)
    rw [show 2*(k+1) = 2*k+2 by omega,center_up k,
      show 2*k+2+2 = 2*(k+1)+2 by omega,center_up (k+1)] at h
    rw [show 2*k+1+2 = 2*(k+1)+1 by omega]
    apply le_of_mul_le_mul_left _ (show 0 < 2*(k+1+1) by omega)
    nlinarith

lemma center_step (n : ℕ) : center (n+1) ≤ 2 * center n := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd n
  · rw [show n = 2*k by omega,center_odd,center_even]
    have h := Nat.choose_mul_succ_eq (2*k) k
    rw [show 2*k+1-k = k+1 by omega] at h
    apply le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
    nlinarith
  · rw [hk,center_up]

lemma center_quad (n : ℕ) : center (n+2) ≤ 4 * center n := by
  have h : center (n+2) ≤ 2 * center (n+1) := center_step (n+1)
  have := center_step n
  omega

lemma even_compare (k : ℕ) (hn : 0 < n) (hle : n ≤ 2*k) :
    2*n*2^(2*k-n) * center n ≤ (2*k+n) * center (2*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega]
    by_cases small : n ≤ 2*k
    · have base := ih small
      apply le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
      rw [show 2*k+2-n = (2*k-n)+2 by omega,pow_add]
      calc
        _ = 2*n*2^(2*k-n)*center n * (4*(k+1)) := by ring
        _ ≤ (2*k+n)*center (2*k) * (4*(k+1)) := Nat.mul_le_mul_right _ base
        _ = (2*k+n)*(4*(k+1))*center (2*k) := by ring
        _ ≤ (2*k+2+n)*(4*k+2)*center (2*k) :=
          Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by rw [mul_assoc (2*k+2+n),← center_ratio]; ring
    · rcases (show n = 2*k+1 ∨ n = 2*k+2 by omega) with hn|hn
      · rw [hn,show 2*k+2-(2*k+1) = 1 by omega,pow_one,center_up]
        nlinarith
      · rw [hn,Nat.sub_self,pow_zero]
        exact le_of_eq (by ring)

lemma even_target (k : ℕ) : center (2*k+2) = 2 * target (2*k) := by
  rw [center_up,center_odd,target,show 2*k/2 = k by omega]

lemma odd_target (k : ℕ) : (2*k+2) * center (2*k+2) = (2*k+4) * target (2*k+1) := by
  rw [center,show (2*k+2)/2 = k+1 by omega,target,show (2*k+1)/2 = k by omega]
  have h := Nat.choose_succ_right_eq (2*k+2) k
  rw [show 2*k+2-k = k+2 by omega] at h
  nlinarith

theorem target_compare (hn : 0 < n) (hle : n ≤ d+1) :
    2*n*(d+1)*2^(d+1-n) * center n ≤ (d+3)*(d+1+n) * target d := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd d
  · rw [show d = 2*k by omega]
    have e := even_compare (k+1) hn (by omega)
    rw [show 2*(k+1) = 2*k+2 by omega,even_target,
      show 2*k+2-n = (2*k+1-n)+1 by omega,pow_succ] at e
    have e' : 2*n*2^(2*k+1-n)*center n ≤ (2*k+2+n)*target (2*k) := by linarith
    calc
      _ = 2*n*2^(2*k+1-n)*center n * (2*k+1) := by ring
      _ ≤ (2*k+2+n)*target (2*k)*(2*k+1) := Nat.mul_le_mul_right _ e'
      _ = (2*k+1)*(2*k+2+n)*target (2*k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
  · rw [hk]
    have e := even_compare (k+1) hn (by omega)
    rw [show 2*(k+1) = 2*k+2 by omega] at e
    calc
      _ = 2*n*2^(2*k+2-n)*center n*(2*k+2) := by ring
      _ ≤ (2*k+2+n)*center (2*k+2)*(2*k+2) := Nat.mul_le_mul_right _ e
      _ = (2*k+2+n)*((2*k+2)*center (2*k+2)) := by ring
      _ = _ := by rw [odd_target]; ring

lemma target_growth (hd : 66 ≤ d) : 68 * target d ≤ 35 * target (d+1) := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd d
  · rw [show d = 2*k by omega,target,target,show (2*k+1)/2 = k by omega,show 2*k/2 = k by omega]
    have e := Nat.choose_mul_succ_eq (2*k+1) k
    rw [show 2*k+1+1-k = k+2 by omega] at e
    apply le_of_mul_le_mul_right _ (show 0 < k+2 by omega)
    calc
      _ = (2*k+1).choose k*(68*(k+2)) := by ring
      _ ≤ (2*k+1).choose k*((2*k+1+1)*35) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [← mul_assoc,e]; ring
  · rw [hk,target,target,show (2*k+1)/2 = k by omega,show (2*k+1+1)/2 = k+1 by omega]
    rw [Nat.choose_succ_succ']
    have h : (2*k+1+1).choose k ≤ (2*k+1+1).choose (k+1) :=
      Nat.choose_le_succ_of_lt_half_left (by omega)
    omega

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

def bin (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

lemma bin_eq (n k : ℕ) : bin n k = n.choose k := by
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def interval (p : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => interval p a k && p (a+k)

lemma interval_sound {p : ℕ → Bool} {a k n : ℕ} (h : interval p a k = true)
    (ha : a ≤ n) (hk : n < a+k) : p n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [interval,Bool.and_eq_true] at h
    by_cases e : n = a+k
    · exact e ▸ h.2
    · exact ih h.1 (by omega)

def seed (j : ℕ) : Bool :=
  interval (fun g => decide
    (100 * bin (135+j-3*g) g * 29^3 * 21^j ≤ 15 * bin 67 33 * 21^3 * 29^j))
    0 ((135+j)/3+1)

set_option maxRecDepth 8192 in
theorem seeds : interval seed 0 4 = true := by
  decide +kernel

lemma seed_sound {j m g : ℕ} (hj : j < 4) (he : m + 3*g = 135+j) :
    100 * m.choose g * 29^3 * 21^j ≤ 15 * target 66 * 21^3 * 29^j := by
  have h := interval_sound (n := j) seeds (by omega) (by omega)
  unfold seed at h
  have test := interval_sound (n := g) h (by omega) (by omega)
  simp only [decide_eq_true_eq,bin_eq,show 135+j-3*g = m by omega] at test
  exact test

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

noncomputable section

variable {m n d r j g : ℕ}

lemma seed_step (x y z j : ℕ)
    (hx : 100 * x * 29^3 * 21^(j+3) ≤ 15 * z * 21^3 * 29^(j+3))
    (hy : 100 * y * 29^3 * 21^j ≤ 15 * z * 21^3 * 29^j) :
    100 * (x+y) * 29^3 * 21^(j+4) ≤ 15 * z * 21^3 * 29^(j+4) := by
  rw [pow_add,pow_add] at hx ⊢
  calc
    _ = 100*x*29^3*(21^j*21^3)*21 + 100*y*29^3*21^j*21^4 := by ring_nf
    _ ≤ 15*z*21^3*(29^j*29^3)*21 + 15*z*21^3*29^j*21^4 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy)
    _ = 15*z*21^3*29^j*(29^3*21+21^4) := by ring_nf
    _ ≤ 15*z*21^3*29^j*29^4 := Nat.mul_le_mul_left _ (by decide)
    _ = _ := by ring_nf

lemma representative_weight (he : m+3*g = 135+j) :
    100*m.choose g*29^3*21^j ≤ 15*target 66*21^3*29^j := by
  induction j using Nat.strong_induction_on generalizing m g with
  | ind j ih =>
    by_cases hj : j < 4
    · exact seed_sound hj he
    by_cases hn : m < g
    · simp [Nat.choose_eq_zero_of_lt hn]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    rw [add_comm] at hk
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have hx := @ih (k+3) (by omega) a g (by omega)
    rw [hk,ha]
    cases g with
    | zero =>
      have e := seed_step (a.choose 0) 0 _ k hx (by simp)
      simpa using e
    | succ b =>
      rw [Nat.choose_succ_succ,add_comm ((a).choose b)]
      exact seed_step _ _ _ _ hx (@ih k (by omega) a b (by omega))

lemma ratio_move {x y a b i k : ℕ} (h : x*a^i ≤ y*b^i) (hab : a ≤ b) (hij : i ≤ k) :
    x*a^k ≤ y*b^k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left hab _)

lemma rep_first (hd : 66 ≤ d) (hr : r+2 ≤ d) :
    100*(d+r+2).choose ((d-r+4)/3)*21^(2*(d-66)) ≤
      15*target 66*29^(2*(d-66)) := by
  let g := (d-r+4)/3
  let j := d+r+2+3*g-135
  have h := representative_weight (m := d+r+2) (g := g) (j := j) (by unfold j g; omega)
  have h' := ratio_move h (by decide) (k := 3+2*(d-66)) (by unfold j g; omega)
  rw [pow_add,pow_add 29] at h'
  apply le_of_mul_le_mul_right _ (show 0 < 29^3*21^3 by decide)
  change 100*(d+r+2).choose g*21^(2*(d-66))*(29^3*21^3) ≤ _
  calc
    _ = 100*(d+r+2).choose g*29^3*(21^3*21^(2*(d-66))) := by ring_nf
    _ ≤ 15*target 66*21^3*(29^3*29^(2*(d-66))) := h'
    _ = _ := by ring_nf

lemma rep_decay (k : ℕ) :
    target 66 * 29^(2*k) * 60^k ≤ target (66+k) * 21^(2*k) * 59^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := target_growth (d := 66+k) (by omega)
    have e : target (66+k) * (29^2*60) ≤ target (66+k+1)*(21^2*59) := by omega
    rw [show 2*(k+1) = 2*k+2 by omega,pow_add,pow_add 21,pow_succ 60,pow_succ 59]
    calc
      _ = target 66 * 29^(2*k) * 60^k * (29^2*60) := by ring_nf
      _ ≤ target (66+k) * 21^(2*k) * 59^k * (29^2*60) := Nat.mul_le_mul_right _ ih
      _ = target (66+k) * (29^2*60) * (21^(2*k)*59^k) := by ring_nf
      _ ≤ _ := (Nat.mul_le_mul_right _ e).trans (le_of_eq (by ring_nf))

theorem exceptional_cap {a b : ℕ} (hd : 66 ≤ d) (hr : r+2 ≤ d)
    (ha : a ≤ d-66) (hb : 15*59^a ≤ b*60^a) :
    100*(d+r+2).choose ((d-r+4)/3) ≤ b * target d := by
  let k := d-66
  let E := (d+r+2).choose ((d-r+4)/3)
  have e : 100*E*21^(2*k) ≤ 15*target 66*29^(2*k) := rep_first hd hr
  have ratio := rep_decay k
  rw [show 66+k = d by unfold k; omega] at ratio
  have coeff := ratio_move hb (by decide) (k := k) ha
  apply le_of_mul_le_mul_right _ (show 0 < 21^(2*k)*60^k by positivity)
  change 100*E*(21^(2*k)*60^k) ≤ _
  calc
    _ = 100*E*21^(2*k)*60^k := by ring_nf
    _ ≤ 15*target 66*29^(2*k)*60^k := Nat.mul_le_mul_right _ e
    _ = 15*(target 66*29^(2*k)*60^k) := by ring_nf
    _ ≤ 15*(target d*21^(2*k)*59^k) := Nat.mul_le_mul_left _ ratio
    _ = 15*59^k*(target d*21^(2*k)) := by ring_nf
    _ ≤ _ := (Nat.mul_le_mul_right _ coeff).trans (le_of_eq (by ring_nf))

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {q t r d m s j : ℕ}

lemma weight_prefix (h : j+t ≤ q) :
    2*(t+1)*below (2*q) j ≤ j * (2*q).choose j := by
  induction j with
  | zero => simp [below]
  | succ j ih =>
    rw [below,sum_range_succ,mul_add]
    calc
      _ ≤ j * (2*q).choose j + 2*(t+1)*(2*q).choose j :=
        Nat.add_le_add (ih (by omega)) le_rfl
      _ = (2*q).choose j * (j+2*(t+1)) := by ring
      _ ≤ (2*q).choose j * (2*q-j) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

def tailNum (t q : ℕ) := (q+1) * (2*q).choose (q-t)

lemma tail_bound (h : t ≤ q) : (t+1) * bands q t ≤ tailNum t q := by
  have pre := weight_prefix (q := q) (j := q-t) (t := t) (by omega)
  rw [bands_formula]
  unfold below at pre
  unfold tailNum
  rw [show q+1 = (q-t)+(t+1) by omega,add_mul]
  nlinarith

lemma step_choose (n k : ℕ) (h : k ≤ n) :
    n.choose k * (n+1) = (n+1).choose (k+1) * (k+1) := by
  have e := Nat.choose_succ_right_eq n k
  have hn : n+1 = n-k+(k+1) := by omega
  rw [Nat.choose_succ_succ']
  calc
    _ = n.choose k * (n-k+(k+1)) := by rw [← hn]
    _ = _ := by rw [mul_add,← e]; ring

lemma tail_step (h : t ≤ q) : 4*tailNum t q ≤ tailNum t (q+1) := by
  let j := q-t
  have he : q+1-t = j+1 := by unfold j; omega
  have first := Nat.choose_mul_succ_eq (2*q) j
  have other := step_choose (2*q+1) j (by unfold j; omega)
  have eq : (2*q).choose j * ((2*q+1)*(2*q+2)) =
      (2*q+2).choose (j+1) * ((j+1)*(q+1+t)) := by
    rw [← mul_assoc,first,mul_right_comm,show 2*q+2 = 2*q+1+1 by rfl,other,
      show 2*q+1-j = q+1+t by unfold j; omega]
    ring
  unfold tailNum
  rw [he,show 2*(q+1) = 2*q+2 by omega]
  change 4*((q+1)*(2*q).choose j) ≤ _
  have cmp : 4*(q+1)*((j+1)*(q+1+t)) ≤ (q+1+1)*((2*q+1)*(2*q+2)) := by
    have e : (j+1)*(q+1+t) ≤ (q+1)^2 := by
      have e' : j+t=q := by unfold j; omega
      rw [← e']
      nlinarith
    have e' := Nat.mul_le_mul_left (4*(q+1)) e
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*q+1)*(2*q+2) by positivity)
  calc
    _ = (2*q).choose j * ((2*q+1)*(2*q+2)) * (4*(q+1)) := by ring
    _ = (2*q+2).choose (j+1) * ((j+1)*(q+1+t)) * (4*(q+1)) := by rw [eq]
    _ = (2*q+2).choose (j+1) * (4*(q+1)*((j+1)*(q+1+t))) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ cmp).trans (le_of_eq (by ring))

def normalNum (m r q : ℕ) := (2*q + if q ≤ r then 1 else 0) * center (m-2*q)

lemma normal_drop (m r q : ℕ) (hq : 1 ≤ q) (hm : 2*(q+1) ≤ m) :
    normalNum m r (q+1) ≤ normalNum m r q := by
  have a : 2*(q+1)+(if q+1 ≤ r then 1 else 0) ≤ 2*(2*q+(if q ≤ r then 1 else 0)) := by
    split_ifs <;> omega
  unfold normalNum
  rw [show m-2*q = m-2*(q+1)+2 by omega]
  exact (Nat.mul_le_mul_right _ a).trans (by
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (center_double _))

lemma normal_mono (hj : 1 ≤ j) (hle : j ≤ q) (hm : 2*q ≤ m) :
    normalNum m r q ≤ normalNum m r j := by
  induction q, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ q h ih => exact (normal_drop m r q (by omega) hm).trans (ih (by omega))

lemma second_mono (ht : t ≤ q) (hle : q ≤ j) (hm : 2*j ≤ m) :
    tailNum t q * center (m-2*q) ≤ tailNum t j * center (m-2*j) := by
  induction j, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    apply (ih (by omega)).trans
    rw [show m-2*j = m-2*(j+1)+2 by omega]
    calc
      _ ≤ tailNum t j * (4*center (m-2*(j+1))) := Nat.mul_le_mul_left _ (center_quad _)
      _ = 4*tailNum t j * center (m-2*(j+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (tail_step (by omega))

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {m n d r t q j x y a b l c : ℕ}

theorem endpoint_cap (hr : 2*(r+1) ≤ m) (hj : j ≤ r)
    (right : a * ((2*(j+1)+1) * center (m-2*(j+1))) ≤ b * 2)
    (left : a * (tailNum t j * center (m-2*j)) ≤ b * (2*center (r-t))*(t+1)) :
    a * spareCap m r t ≤ b := by
  by_cases h : t ≤ r+1
  · have non : (Icc t (r+1)).Nonempty := ⟨t,mem_Icc.mpr ⟨le_rfl,h⟩⟩
    obtain ⟨Q,hQ,e⟩ := exists_mem_eq_sup _ non
      (fun q => min (firstCap m r q) (secondCap m r t q))
    unfold spareCap
    rw [e]
    obtain ⟨ht,hq⟩ := mem_Icc.mp hQ
    by_cases low : Q ≤ j
    · apply (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
      have den : 0 < (2*center (r-t))*(t+1) :=
        Nat.mul_pos (Nat.mul_pos (by decide) (center_pos _)) (by omega)
      apply Nat.le_of_mul_le_mul_right _ den
      rw [mul_assoc b] at left
      apply le_trans _ left
      rw [mul_assoc a,← mul_assoc (secondCap _ _ _ _)]
      apply Nat.mul_le_mul_left
      calc
        _ ≤ bands Q t * center (m-2*Q) * (t+1) :=
          Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ = (t+1) * bands Q t * center (m-2*Q) := by ring
        _ ≤ tailNum t Q * center (m-2*Q) := Nat.mul_le_mul_right _ (tail_bound ht)
        _ ≤ _ := second_mono ht low (by omega)
    · apply (Nat.mul_le_mul_left _ (min_le_left _ _)).trans
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
      apply le_trans _ right
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      calc
        _ ≤ normalNum m r Q := Nat.div_mul_le_self (normalNum m r Q) _
        _ ≤ normalNum m r (j+1) := normal_mono (by omega) (by omega) (by omega)
        _ ≤ _ := Nat.mul_le_mul_right _ (by split <;> omega)
  · have no : Icc t (r+1) = ∅ := by
      ext z
      simp only [mem_Icc,notMem_empty,iff_false]
      omega
    simp [spareCap,no]

def Test (d l x y : ℕ) : Prop :=
  x*(d+3)*(d+1+(d+1-l)) ≤ y*(2*(d+1-l))*(d+1)

lemma Test.grow (h : Test d l x y) (hl : l ≤ d) (hc : d ≤ c) :
    Test c l x y := by
  let u := d+1-l
  let v := c+1-l
  have hu : 0 < u := by unfold u; omega
  have hv : 0 < v := by unfold v; omega
  have e1 : (c+3)*(d+1) ≤ (d+3)*(c+1) := by nlinarith
  have e2 : (c+1+v)*u ≤ (d+1+u)*v := by
    have h1 : c+1 = v+l := by unfold v; omega
    have h2 : d+1 = u+l := by unfold u; omega
    have h3 : u ≤ v := by unfold u v; omega
    rw [h1,h2]
    nlinarith
  change x*(c+3)*(c+1+v) ≤ y*(2*v)*(c+1)
  change x*(d+3)*(d+1+u) ≤ y*(2*u)*(d+1) at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (d+1)*u by positivity)
  calc
    _ = x*((c+3)*(d+1))*((c+1+v)*u) := by ring
    _ ≤ x*((d+3)*(c+1))*((d+1+u)*v) := Nat.mul_le_mul (Nat.mul_le_mul_left _ e1) e2
    _ = x*(d+3)*(d+1+u)*((c+1)*v) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ h).trans (le_of_eq (by ring))

lemma Test.apply (h : Test d l x (y*2^(l+1))) (hl : l ≤ d) :
    x*center (d+1-l) ≤ y*2*target d := by
  let n := d+1-l
  have hn : 0 < n := by unfold n; omega
  have he := target_compare (d := d) hn (by unfold n; omega)
  rw [show d+1-n = l by unfold n; omega] at he
  change x*(d+3)*(d+1+n) ≤ y*2^(l+1)*(2*n)*(d+1) at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*n*(d+1)*2^l by positivity)
  change x*center n * _ ≤ _
  calc
    _ = x*(2*n*(d+1)*2^l*center n) := by ring
    _ ≤ x*((d+3)*(d+1+n)*target d) := Nat.mul_le_mul_left _ he
    _ = x*(d+3)*(d+1+n)*target d := by ring
    _ ≤ y*2^(l+1)*(2*n)*(d+1)*target d := Nat.mul_le_mul_right _ h
    _ = _ := by rw [pow_succ]; ring

def Check (c r t j b : ℕ) : Prop :=
  j ≤ r ∧ r+1 ≤ 2*j ∧ 2*(j+1) ≤ c+r+1 ∧
  Test c (2*(j+1)-(r+1)) (100*(2*(j+1)+1)) (b*2^(2*(j+1)-(r+1)+1)) ∧
  Test c (2*j-(r+1)) (100*tailNum t j) (b*center (r-t)*(t+1)*2^(2*j-(r+1)+1))

lemma Check.compare (h : Check c r t j b) (hc : c ≤ d) (hr : r+2 ≤ d) :
    100*spareCap (d+r+2) r t ≤ b*target d := by
  obtain ⟨hj,hj',hl,right,left⟩ := h
  apply endpoint_cap (by omega) hj
  · have he := (right.grow (by omega) hc).apply (by omega)
    rw [show d+1-(2*(j+1)-(r+1)) = d+r+2-2*(j+1) by omega] at he
    convert he using 1 <;> ring
  · have he := (left.grow (by omega) hc).apply (by omega)
    rw [show d+1-(2*j-(r+1)) = d+r+2-2*j by omega] at he
    convert he using 1 <;> ring

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

noncomputable section

def quota (r : ℕ) :=
  if 240 ≤ r then (r+2)/3 else min (r/2+1) ((r+2)/3+2)

lemma quota_le {r : ℕ} (hr : 1 ≤ r) : quota r ≤ r := by
  unfold quota
  split <;> omega

def originD (r : ℕ) := if r = 3 then 100 else max 66 (r+2)

def share (r : ℕ) :=
  if r = 3 then 91 else if r < 240 then 85 else 99

def splitAt (r : ℕ) :=
  r/2 +
    if r % 2 = 0 then
      if r < 8 then 1 else if r < 44 then 2 else if r < 204 then 3 else if r < 998 then 4 else 5
    else
      if r < 5 then 1 else if r < 21 then 2 else if r < 97 then 3 else if r < 491 then 4 else 5

def guardTest (c l x y : ℕ) : Bool :=
  decide (x*(c+3)*(c+1+(c+1-l)) ≤ y*(2*(c+1-l))*(c+1))

def testRow (r : ℕ) : Bool :=
  let t := quota r
  let c := originD r
  let j := splitAt r
  let b := share r
  decide (j ≤ r ∧ r+1 ≤ 2*j ∧ 2*(j+1) ≤ c+r+1) &&
    guardTest c (2*(j+1)-(r+1)) (100*(2*(j+1)+1)) (b*2^(2*(j+1)-(r+1)+1)) &&
    guardTest c (2*j-(r+1)) (100*((j+1)*bin (2*j) (j-t)))
      (b*bin (r-t) ((r-t)/2)*(t+1)*2^(2*j-(r+1)+1))

lemma row_sound {r : ℕ} (h : testRow r = true) :
    Check (originD r) r (quota r) (splitAt r) (share r) := by
  simp only [testRow,guardTest,Bool.and_eq_true,decide_eq_true_eq,bin_eq] at h
  exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2,h.1.2,h.2⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem rows : interval testRow 1 1079 = true := by
  decide +kernel

def smallThree (d : ℕ) : Bool :=
  let E := bin (d+3+2) ((d-3+4)/3)
  let T := bin (d+1) (d/2)
  let n := d+3+2-2*(2+1)
  let m := d+3+2-2*2
  decide (E ≤ T ∧ 7*bin n (n/2) ≤ (T-E)*2 ∧
    3*bin m (m/2) ≤ (T-E)*2*3)

set_option maxRecDepth 8192 in
theorem small_rows : interval smallThree 66 34 = true := by
  decide +kernel

lemma three_bound {d : ℕ} (hd : 66 ≤ d) (hl : d < 100) :
    cap d 3 (quota 3) ≤ target d := by
  have h := interval_sound (n := d) small_rows hd (by omega)
  simp only [smallThree,decide_eq_true_eq,bin_eq] at h
  let E := (d+3+2).choose ((d-3+4)/3)
  have h1 : 1 * ((2*(2+1)+1) * center (d+3+2-2*(2+1))) ≤ (target d-E) * 2 := by
    rw [one_mul]
    exact h.2.1
  have h2 : 1 * (tailNum (quota 3) 2 * center (d+3+2-2*2)) ≤
      (target d-E) * (2*center (3-quota 3))*(quota 3+1) := by
    rw [one_mul]
    exact h.2.2
  have he := endpoint_cap (r := 3) (m := d+3+2) (by omega) (by decide) h1 h2
  rw [one_mul] at he
  have : E ≤ target d := h.1
  change E + spareCap (d+3+2) 3 (quota 3) ≤ _
  omega

theorem below_tail {d r : ℕ} (hd : 66 ≤ d) (h : 1 ≤ r) (hr : r+2 ≤ d) (hl : r < 1080) :
    cap d r (quota r) ≤ target d := by
  by_cases hs : r = 3 ∧ d < 100
  · rw [hs.1]
    exact three_bound hd hs.2
  have e := row_sound (interval_sound (n := r) rows h (by omega))
  have bound := e.compare (d := d) (by unfold originD; split <;> omega) hr
  unfold share at bound
  unfold cap
  split at bound
  · have he := exceptional_cap (b := 9) (a := 34) hd hr (by omega) (by decide +kernel)
    omega
  · split at bound
    · have he := exceptional_cap (b := 15) (a := 0) hd hr (by omega) (by decide)
      omega
    · have he := exceptional_cap (b := 1) (a := 176) hd hr (by omega) (by decide +kernel)
      omega

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {a b i k r t j d x y l : ℕ}

lemma power_cross (hab : a ≤ b) (hik : i ≤ k) :
    a^k*b^i ≤ a^i*b^k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [pow_add,pow_add]
  calc
    _ = a^i*b^i*a^u := by ring
    _ ≤ a^i*b^i*b^u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)
    _ = _ := by ring

lemma rate (hj : 180*j ≤ 91*r) (ht : r ≤ 3*t) :
    9^j*2^t*125^r ≤ 5^(j+t)*124^r := by
  have a := power_cross (show 5 ≤ 9 by decide) (show j*180 ≤ 91*r by omega)
  have b := power_cross (show 2 ≤ 5 by decide) (show 60*r ≤ t*180 by omega)
  have c := Nat.pow_le_pow_left (show 9^91*2^60*125^180 ≤ 5^91*5^60*124^180 by decide +kernel) r
  simp only [mul_pow,← pow_mul] at c
  apply (Nat.pow_le_pow_iff_left (show 180 ≠ 0 by decide)).mp
  rw [pow_add]
  simp only [mul_pow,← pow_mul]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 5^(91*r)*5^(60*r) by positivity)
  calc
    _ = (5^(91*r)*9^(j*180))*(2^(t*180)*5^(60*r))*125^(180*r) := by ring
    _ ≤ (5^(j*180)*9^(91*r))*(2^(60*r)*5^(t*180))*125^(180*r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)
    _ = (9^(91*r)*2^(60*r)*125^(180*r))*(5^(j*180)*5^(t*180)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ c).trans (le_of_eq (by ring))

lemma term (h : t ≤ j) :
    (2*j).choose (j-t) * 5^(j+t) ≤ 9^j * 2^(2*j) := by
  have e : 9^j*2^(2*j) = (1+5)^ (2*j) := by
    rw [pow_mul 2,pow_mul (1+5),← mul_pow,show 9*2^2 = (1+5)^2 by decide]
  rw [e,add_pow]
  have z := single_le_sum (s := range (2*j+1))
    (f := fun a => (1:ℕ)^a * 5^(2*j-a) * ((2*j).choose a : ℕ))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show j-t < 2*j+1 by omega))
  rw [one_pow,one_mul,show 2*j-(j-t) = j+t by omega,mul_comm] at z
  exact z

set_option maxRecDepth 8192 in
lemma slow_decay (hr : 1080 ≤ r) : 400*(r+1)*124^r ≤ 99*125^r := by
  induction r, hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    rw [pow_succ,pow_succ 125]
    calc
      _ = (400*(r+1+1)*124) * 124^r := by ring
      _ ≤ (400*(r+1)*125) * 124^r := Nat.mul_le_mul_right _ (by omega)
      _ = 400*(r+1)*124^r*125 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ ih).trans (le_of_eq (by ring))

lemma fast_decay (hk : 12 ≤ k) : 300*90*k ≤ 99*2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

lemma tail_shift (hj : 180*j ≤ 91*r) (ht : r ≤ 3*t) (hjt : t ≤ j) (hjr : r ≤ 2*j) :
    (2*j).choose (j-t)*125^r ≤ 124^r*2^(2*j-r)*((r-t+1)*center (r-t)) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 5^(j+t)*2^t by positivity)
  have powEq : 2^(2*j) = 2^(2*j-r)*2^(r-t)*2^t := by
    rw [← pow_add,← pow_add,show 2*j-r+(r-t)+t=2*j by omega]
  calc
    _ = (2*j).choose (j-t)*5^(j+t)*(2^t*125^r) := by ring
    _ ≤ 9^j*2^(2*j)*(2^t*125^r) := Nat.mul_le_mul_right _ (term hjt)
    _ = (9^j*2^t*125^r)*2^(2*j) := by ring
    _ ≤ 5^(j+t)*124^r*2^(2*j) := Nat.mul_le_mul_right _ (rate hj ht)
    _ = 124^r*2^(2*j-r)*2^(r-t)*(5^(j+t)*2^t) := by rw [powEq]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (center_budget _))

lemma left_tail (hr : 1080 ≤ r) (hj : 180*j ≤ 91*r) (ht : r ≤ 3*t)
    (hjt : t ≤ j) (hjr : r ≤ 2*j) :
    2*(100*tailNum t j) ≤ 99*center (r-t)*(t+1)*2^(2*j-r) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 125^r by positivity)
  have cmp : 2*100*(j+1)*(r-t+1) ≤ 400*(r+1)*(t+1) := by
    have h := Nat.mul_le_mul (show 2*100*(j+1) ≤ 400*(t+1) by omega)
      (show r-t+1 ≤ r+1 by omega)
    exact h.trans (le_of_eq (by ring))
  unfold tailNum
  calc
    _ = 2*100*(j+1)*((2*j).choose (j-t)*125^r) := by ring
    _ ≤ 2*100*(j+1)*(124^r*2^(2*j-r)*((r-t+1)*center (r-t))) :=
      Nat.mul_le_mul_left _ (tail_shift hj ht hjt hjr)
    _ = (2*100*(j+1)*(r-t+1))*(124^r*2^(2*j-r)*center (r-t)) := by ring
    _ ≤ 400*(r+1)*(t+1)*(124^r*2^(2*j-r)*center (r-t)) := Nat.mul_le_mul_right _ cmp
    _ = 400*(r+1)*124^r*((t+1)*2^(2*j-r)*center (r-t)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (slow_decay hr)).trans (le_of_eq (by ring))

lemma loose_test (h : 2*x ≤ y) (hd : 66 ≤ d) (hl : 3*l ≤ d) :
    Test d l x y := by
  unfold Test
  have comp : (d+3)*(d+1+(d+1-l)) ≤ 2*(2*(d+1-l))*(d+1) := by
    have e : d+1 = d+1-l+l := by omega
    have e' := Nat.mul_le_mul_right (d+1) (show 3*l ≤ d by omega)
    have e'' := Nat.mul_le_mul_left (d+3) e.le
    nlinarith [congrArg (fun n : ℕ => n*d) e]
  rw [mul_assoc x,mul_assoc y]
  exact (Nat.mul_le_mul_left x comp).trans (by
    rw [mul_assoc 2,← mul_assoc x,mul_comm x 2]
    exact Nat.mul_le_mul_right _ h)

set_option maxRecDepth 8192 in
theorem high_tail (hr : 1080 ≤ r) (hd : r+2 ≤ d) :
    cap d r (quota r) ≤ target d := by
  let j := (91*r-1)/180
  have hj : 180*j < 91*r := by unfold j; omega
  have hj' : 91*r ≤ 180*(j+1) := by unfold j; omega
  have ht : quota r = (r+2)/3 := by unfold quota; rw [ite_eq_left (by omega)]
  have w : Check d r (quota r) j 99 := by
    refine ⟨by omega,by omega,by omega,?_,?_⟩
    · apply loose_test _ (by omega) (by omega)
      apply le_trans _ (fast_decay (k := 2*(j+1)-(r+1)+1) (by omega))
      omega
    · apply loose_test _ (by omega) (by omega)
      rw [show 2*j-(r+1)+1 = 2*j-r by omega]
      exact left_tail hr hj.le (by omega) (by omega) (by omega)
  have cost := w.compare le_rfl hd
  have ex := exceptional_cap (b := 1) (a := 176) (by omega : 66 ≤ d) hd (by omega)
    (by decide +kernel)
  unfold cap
  omega

theorem quota_bound (hd : 66 ≤ d) (hr : 1 ≤ r) (hd' : r+2 ≤ d) :
    cap d r (quota r) ≤ target d := by
  by_cases hl : r < 1080
  · exact below_tail hd hr hd' hl
  · exact high_tail (by omega) hd'

theorem mixed_columns {V I : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [Fintype V]
    {C : I → Finset (Finset V)}
    (hd : 66 ≤ d) (hr : 1 ≤ r) (hd' : r+2 ≤ d) (hm : Fintype.card V = d+r+2)
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (pairs_in : ∀ i, quota r ≤ (pairs (C i)).card)
    (big : (d+1).choose (d/2) < Fintype.card I) : Rainbow C (r+2) :=
  rainbow_of_cap hm hd' hc hp hl (quota_le hr) pairs_in ((quota_bound hd hr hd').trans_lt big)

end
end PartitionCuts.Square
end

theorem Conjectures.ArxivProblems.MixedBlockRainbow :
  (by
  classical
  exact ∀ (V I : Type) [DecidableEq V] [DecidableEq I] [Fintype I] [Fintype V]
    (C : I → Finset (Finset V)) (d r : ℕ),
    66 ≤ d → 1 ≤ r → r+2 ≤ d → Fintype.card V = d+r+2 →
    (∀ i, (C i).card = r+2) → (∀ i, (↑(C i) : Set (Finset V)).PairwiseDisjoint id) →
    (∀ i, ∀ E ∈ C i, 2 ≤ E.card) →
    (∀ i, (if 240 ≤ r then (r+2)/3 else min (r/2+1) ((r+2)/3+2)) ≤
      ((C i).filter fun E => E.card = 2).card) →
    (d+1).choose (d/2) < Fintype.card I →
    ∃ H : Finset (Finset V), H.card = r+2 ∧ (↑H : Set (Finset V)).PairwiseDisjoint id ∧
      ∃ f : Finset V → I, Set.InjOn f H ∧ ∀ E ∈ H, E ∈ C (f E)) := by
  intro V I _ _ _ _ C d r hd hr hrd hm hc hp hl hq big
  obtain ⟨H,hH,dis,f,ha⟩ := PartitionCuts.Square.mixed_columns
    (C:=C) hd hr hrd hm hc hp hl hq big
  exact ⟨H,hH,dis,f,ha.distinct,ha.valid⟩
