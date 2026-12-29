import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Hall.Basic
import Conjectures.ArxivProblems.UniformRainbowColumnLimit.PartA

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {K V : Type} [Field K] [DecidableEq V] [Fintype V]

def Separate {E : Type} (z : E → K) : Prop :=
  ∀ n : ℕ, ∀ F : Finset (Finset E), F.Nonempty →
    (∀ s ∈ F, s.card = n) → (∑ s ∈ F, ∏ e ∈ s, z e) ≠ 0

abbrev Scalars (E : Type) := FractionRing (MvPolynomial E (ZMod 2))

def label {E : Type} (e : E) : Scalars E :=
  algebraMap (MvPolynomial E (ZMod 2)) (Scalars E) (MvPolynomial.X e)

theorem markers (E : Type) : Separate (label : E → Scalars E) := by
  classical
  intro n F hF hn h
  obtain ⟨s,hs⟩ := hF
  let Y (e : E) := (MvPolynomial.X e : MvPolynomial E (ZMod 2))
  have eq : (∑ t ∈ F, ∏ e ∈ t, Y e) = 0 := by
    apply IsFractionRing.injective (MvPolynomial E (ZMod 2)) (Scalars E)
    rw [map_sum,map_zero]
    simp only [map_prod]
    exact h
  let f (e : E) : ZMod 2 := if e ∈ s then 1 else 0
  have he := congrArg (MvPolynomial.eval f) eq
  simp only [map_sum,map_prod,map_zero,Y,MvPolynomial.eval_X] at he
  rw [sum_eq_single_of_mem s hs] at he
  · have prod : ∏ e ∈ s, f e = 1 := prod_eq_one fun i hi => by simp [f,hi]
    exact one_ne_zero (prod.symm.trans he)
  · intro t ht hne
    have hsub : ¬t ⊆ s := fun hts =>
      hne (eq_of_subset_of_card_le hts (by rw [hn s hs,hn t ht]))
    obtain ⟨e,he,he'⟩ := not_subset.mp hsub
    exact prod_eq_zero he (by simp [f,he'])

variable {H : Finset (Finset V)} {z : Finset V → K}

def menu (z : Finset V → K) (H : Finset (Finset V)) :=
  ∑ E ∈ H, z E • (atom E : operators K V)

def Large (H : Finset (Finset V)) : Prop := ∀ E ∈ H, 2 ≤ E.card

omit [Fintype V] in
lemma menu_high (h : Large H) (z : Finset V → K) : High 2 (menu z H) := by
  intro S hs
  unfold menu
  rw [map_sum]
  apply sum_eq_zero
  intro E he
  have ne : S ≠ E := fun e => (not_lt.mpr (h E he)) (e ▸ hs)
  simp [read_atom,ne]

lemma menu_series (h : Large H) (z : Finset V → K) :
    series (menu z H) = ∏ E ∈ H, factor (z E • (atom E : operators K V)) := by
  unfold menu
  rw [series_sum]
  exact prod_congr rfl fun E he => series_atom
    (by have := h E he; intro e; simp [e] at this) _

lemma series_coeff {J : Type} (s : Finset J) (w : J → operators K V) (n : ℕ) :
    (∏ i ∈ s, factor (w i)).coeff n =
      ∑ t ∈ s.powersetCard n, ∏ i ∈ t, w i := by
  classical
  let G (t : Finset J) := ∏ i ∈ t, Polynomial.X * Polynomial.C (w i)
  have eq (u : Finset (Finset J)) : (∑ t ∈ u, G t).coeff n = ∑ t ∈ u, (G t).coeff n := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert t u ht ih =>
      rw [sum_insert ht,sum_insert ht,Polynomial.coeff_add,ih]
  unfold factor
  rw [prod_one_add,eq,powersetCard_eq_filter,sum_filter]
  apply sum_congr rfl
  intro t _
  unfold G
  rw [prod_mul_distrib,prod_const,← map_prod,mul_comm,Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

lemma menu_coeff (h : Large H) (z : Finset V → K) (n : ℕ) :
    gamma (menu z H) n =
      ∑ s ∈ H.powersetCard n, (∏ E ∈ s, z E) • (∏ E ∈ s, atom E : operators K V) := by
  unfold gamma
  rw [menu_series h,series_coeff]
  exact sum_congr rfl fun s _ => prod_smul _ _ _

def Packing (s : Finset (Finset V)) : Prop := (↑s : Set (Finset V)).PairwiseDisjoint id

def Support (s : Finset (Finset V)) := s.biUnion id

omit [Fintype V] in
lemma insert_packing {s : Finset (Finset V)} {E : Finset V} (he : E ∉ s) :
    Packing (insert E s) ↔ Packing s ∧ Disjoint E (Support s) := by
  unfold Packing Support
  rw [coe_insert,Set.pairwiseDisjoint_insert,disjoint_biUnion_right]
  simp only [SetLike.mem_coe,id_eq]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,fun j hj => h' j hj (by rintro rfl; contradiction)⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,fun j hj _ => h' j hj⟩

open Classical in
lemma atom_packing (s : Finset (Finset V)) :
    (∏ E ∈ s, atom E : operators K V) =
      if Packing s then atom (Support s) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Packing,Support,atom_unit]
  | @insert E s h ih =>
    rw [prod_insert h,ih]
    have e : Support (insert E s) = E ∪ Support s := by simp [Support]
    by_cases hp : Packing s
    · rw [ite_eq_left hp,atom_mul]
      simp only [insert_packing h,hp,true_and,e]
    · simp [hp,insert_packing h]

def Can (H : Finset (Finset V)) (n : ℕ) (A : Finset V) : Prop :=
  ∃ s ⊆ H, s.card = n ∧ Packing s ∧ Disjoint (Support s) A

lemma read_menu (h : Large H) (hz : Separate z) (n : ℕ) (A U : Finset V) :
    read U (gamma (menu z H) n * atom A) ≠ 0 ↔
      ∃ s ⊆ H, s.card = n ∧ Packing s ∧ Disjoint (Support s) A ∧ U = Support s ∪ A := by
  classical
  let good (s : Finset (Finset V)) :=
    Packing s ∧ Disjoint (Support s) A ∧ U = Support s ∪ A
  let F := (H.powersetCard n).filter good
  have eq : read U (gamma (menu z H) n * atom A) = ∑ s ∈ F, ∏ e ∈ s, z e := by
    unfold F
    rw [menu_coeff h z n,sum_mul,map_sum,sum_filter]
    apply sum_congr rfl
    intro s _
    rw [smul_mul_assoc,atom_packing]
    by_cases hp : Packing s
    · rw [ite_eq_left hp,atom_mul]
      by_cases hd : Disjoint (Support s) A
      · simp [hp,hd,read_atom]
      · simp [hp,hd]
    · simp [hp]
  rw [eq]
  constructor
  · intro hn
    obtain ⟨s,hs⟩ := nonempty_iff_ne_empty.mpr (show F ≠ ∅ by
      intro he
      exact hn (by rw [he,sum_empty]))
    obtain ⟨hs,hg⟩ := mem_filter.mp hs
    exact ⟨s,(mem_powersetCard.mp hs).1,(mem_powersetCard.mp hs).2,hg⟩
  · rintro ⟨s,hs,hn,hg⟩
    exact hz n F ⟨s,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,hn⟩,hg⟩⟩
      (fun _ hu => (mem_powersetCard.mp (mem_filter.mp hu).1).2)

lemma gamma_block (h : Large H) (hz : Separate z) (n : ℕ) (A : Finset V) :
    gamma (menu z H) n * atom A ≠ 0 ↔ Can H n A := by
  constructor
  · intro hv
    by_contra hn
    apply hv
    apply read_ext
    intro U
    rw [map_zero]
    by_contra hU
    obtain ⟨s,hs,hn',hp,hd,_⟩ := (read_menu h hz n A U).mp hU
    exact hn ⟨s,hs,hn',hp,hd⟩
  · rintro ⟨s,hs,hn,hp,hd⟩ he
    have hU := (read_menu h hz n A (Support s ∪ A)).mpr ⟨s,hs,hn,hp,hd,rfl⟩
    exact hU (by rw [he,map_zero])

lemma gamma_cross (h : Large H) (hz : Separate z) (n : ℕ) (A B : Finset V) :
    gamma (menu z H) n * atom A * atom B ≠ 0 ↔ Disjoint A B ∧ Can H n (A ∪ B) := by
  rw [mul_assoc,atom_mul]
  by_cases hd : Disjoint A B <;> simp [hd,gamma_block h hz]

def pairs (H : Finset (Finset V)) := H.filter (fun E => E.card = 2)

omit [Fintype V] in
lemma pair_subset (h : Large H) {s : Finset (Finset V)} (hs : s ⊆ H) (hp : Packing s) :
    (Support s).card ≤ 2*s.card ↔ s ⊆ pairs H := by
  unfold Support
  rw [card_biUnion hp]
  change (∑ E ∈ s, E.card) ≤ _ ↔ _
  constructor
  · intro hle E he
    refine mem_filter.mpr ⟨hs he,?_⟩
    have low := h E (hs he)
    by_contra hn
    have lt := sum_lt_sum (s := s) (f := fun _ => 2) (g := fun T => T.card)
      (fun i hi => h i (hs hi)) ⟨E,he,by omega⟩
    rw [sum_const,nsmul_eq_mul,mul_comm] at lt
    exact lt.not_ge hle
  · intro sub
    rw [sum_congr rfl (g := fun _ => 2) fun _ he => (mem_filter.mp (sub he)).2,
      sum_const,nsmul_eq_mul,mul_comm]
    simp

lemma gamma_two (h : Large H) (hz : Separate z) (n : ℕ) :
    ¬High (2*n+1) (gamma (menu z H) n) ↔ Can (pairs H) n ∅ := by
  have eq (U : Finset V) : read U (gamma (menu z H) n) ≠ 0 ↔
      ∃ s ⊆ H, s.card = n ∧ Packing s ∧ U = Support s := by
    simpa [atom_unit] using read_menu h hz n ∅ U
  constructor
  · intro hn
    unfold High at hn
    push Not at hn
    obtain ⟨U,hu,hv⟩ := hn
    obtain ⟨s,hs,hn,hp,rfl⟩ := (eq U).mp hv
    exact ⟨s,(pair_subset h hs hp).mp (by omega),hn,hp,by simp⟩
  · rintro ⟨s,hs,hn,hp,_⟩ he
    have sub : s ⊆ H := hs.trans (filter_subset _ _)
    have hc := (pair_subset h sub hp).mpr hs
    exact (eq _).mpr ⟨s,sub,hn,hp,rfl⟩ (he _ (by omega))

theorem menu_height (h : Large H) (hz : Separate z) {q : ℕ}
    (hq : IsGreatest {n | Can (pairs H) n ∅} q) : Height (menu z H) q := by
  refine ⟨menu_high h z,(gamma_two h hz q).mpr hq.1,?_⟩
  intro j hj
  by_contra hn
  exact hj.not_ge (hq.2 ((gamma_two h hz j).mp hn))

theorem matching_bound {I : Type} [Fintype I] {q r : ℕ} (h : Large H)
    (hq : IsGreatest {n | Can (pairs H) n ∅} q) (hz : ¬Can H (r+2) ∅)
    (A B : I → Finset V) (ha : ∀ i, ¬Can H (r+1) (A i))
    (hb : ∀ i, ¬Can H (r+1) (B i))
    (test : ∀ i j, Disjoint (A i) (B j) ∧ Can H r (A i ∪ B j) ↔ i = j) :
    Fintype.card I ≤ (2*q + if q ≤ r then 1 else 0) *
      (Fintype.card V - 2*q).choose ((Fintype.card V - 2*q)/2) := by
  classical
  have le : q ≤ r+1 := by
    by_contra hn
    obtain ⟨s,hs,he,hp,_⟩ := hq.1
    obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (show r+2 ≤ s.card by omega)
    exact hz ⟨t,ht.trans (hs.trans (filter_subset _ _)),hc,
      fun ⦃_⦄ hi ⦃_⦄ hj hne => hp (ht hi) (ht hj) hne,by simp⟩
  have sep := markers (Finset V)
  have van : gamma (menu label H) (r+2) = 0 := by
    have z := not_ne_iff.mp (mt (gamma_block h sep (r+2) ∅).mp hz)
    simpa [atom_unit] using z
  exact divided_bound (menu_height h sep hq) le van (fun i => atom (A i)) (fun i => atom (B i))
    (fun i => not_ne_iff.mp (mt (gamma_block h sep _ _).mp (ha i)))
    (fun i => not_ne_iff.mp (mt (gamma_block h sep _ _).mp (hb i)))
    (fun i j => (gamma_cross h sep _ _ _).trans (test i j))

theorem two_sides {I : Type} [Fintype I] {q r : ℕ} (h : Large H)
    (hq : IsGreatest {n | Can (pairs H) n ∅} q) (hz : ¬Can H (r+2) ∅)
    (A : I → Bool → Finset V)
    (hne : ∀ i b, (A i b).Nonempty)
    (ha : ∀ i b, ¬Can H (r+1) (A i b))
    (good : ∀ i, Disjoint (A i false) (A i true) ∧ Can H r (A i false ∪ A i true))
    (bad : ∀ i j, i ≠ j → ∀ b c, Disjoint (A i b) (A j c) → ¬Can H r (A i b ∪ A j c)) :
    2 * Fintype.card I ≤ (2*q + if q ≤ r then 1 else 0) *
      (Fintype.card V - 2*q).choose ((Fintype.card V - 2*q)/2) := by
  have t := matching_bound h hq hz (fun p : I × Bool => A p.1 p.2)
    (fun p => A p.1 (!p.2)) (fun p => ha p.1 p.2) (fun p => ha p.1 (!p.2))
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm (Fintype.card I)] at t
  apply t
  rintro ⟨i,b⟩ ⟨j,c⟩
  change Disjoint (A i b) (A j (!c)) ∧ Can H r (A i b ∪ A j (!c)) ↔ (i,b) = (j,c)
  constructor
  · rintro ⟨hd,hc⟩
    have e : i = j := by_contra fun he => bad i j he b (!c) hd hc
    subst j
    have he : b ≠ !c := by
      intro hbc
      rw [← hbc] at hd
      obtain ⟨v,hv⟩ := hne i b
      exact disjoint_left.mp hd hv hv
    cases b <;> cases c <;> simp_all only [Bool.not_false,Bool.not_true]
  · rintro e
    obtain rfl : i = j := (Prod.mk.inj e).1
    obtain rfl : b = c := (Prod.mk.inj e).2
    cases b
    · exact good i
    · exact ⟨(good i).1.symm,by rw [union_comm]; exact (good i).2⟩

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]

structure Trace (A D : Type) [CommRing A] [CommRing D] where
  up : D →+* A
  out : A →+ D
  linear (w : D) (a : A) : out (up w * a) = w * out a
  faithful (a : A) : (∀ b, out (a*b) = 0) → a = 0

def Trace.comp (p : Trace A B) (t : Trace B D) : Trace A D where
  up := p.up.comp t.up
  out := t.out.comp p.out
  linear w a := by simp only [RingHom.comp_apply,AddMonoidHom.comp_apply,p.linear,t.linear]
  faithful a h := by
    apply p.faithful
    intro b
    apply t.faithful
    intro c
    rw [mul_comm,← p.linear,mul_comm (p.up c),mul_assoc]
    exact h _

def Trace.base (A : Type) [CommRing A] : Trace A A where
  up := RingHom.id _
  out := AddMonoidHom.id _
  linear _ _ := rfl
  faithful a h := by simpa using h 1

namespace Peel

variable (p : Peel A B)

def form (a b c d : B) := p.up a + p.x*p.up b + p.y*p.up c + p.x*p.y*p.up d

lemma rebuild (z : A) : p.form (p.part z) (p.fst z) (p.snd z) (p.rest z) = z :=
  (p.expand z).symm

lemma times_x (a b c d : B) :
    p.form a b c d * p.x = p.form 0 a 0 c := by
  simp only [form,map_zero,mul_zero,zero_add,add_zero]
  linear_combination (p.up b+p.y*p.up d)*p.xx

lemma times_y (a b c d : B) :
    p.form a b c d * p.y = p.form 0 0 a b := by
  simp only [form,map_zero,mul_zero,zero_add,add_zero]
  linear_combination (p.up c+p.x*p.up d)*p.yy

lemma times_xy (a b c d : B) :
    p.form a b c d * p.x * p.y = p.push a := by
  rw [p.times_x,p.times_y]
  change p.form 0 0 0 a = p.x*p.y*p.up a
  simp [form]

lemma unique {a b c d : B} (h : p.form a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha : a = 0 := p.push_inj (by rw [← p.times_xy a b c d,h]; simp)
  subst a
  have hn := p.cancel_top (a := 0) (b := b)
  have hb : b = 0 := hn (by
    have he := p.times_y 0 b c d
    rw [h,zero_mul] at he
    change p.up 0 + p.x*p.y*p.up b = 0
    simpa [form] using he.symm) |>.2
  have hc : c = 0 := (p.cancel_top (a := 0) (b := c) (by
    have he := p.times_x 0 b c d
    rw [h,zero_mul] at he
    change p.up 0 + p.x*p.y*p.up c = 0
    simpa [form] using he.symm)).2
  subst b
  subst c
  exact ⟨rfl,rfl,rfl,p.push_inj (by
    change p.x*p.y*p.up d = p.push 0
    simpa [form] using h)⟩

lemma unform (a b c d : B) : p.rest (p.form a b c d) = d := by
  let z := p.form a b c d
  have h : p.form (p.part z-a) (p.fst z-b) (p.snd z-c) (p.rest z-d) = 0 := by
    have he := p.rebuild z
    change p.form _ _ _ _ = p.form a b c d at he
    simp only [form,map_sub] at *
    linear_combination he
  exact sub_eq_zero.mp (p.unique h).2.2.2

def top : A →+ B where
  toFun := p.rest
  map_zero' := by simpa [form] using p.unform 0 0 0 0
  map_add' a b := by
    have e : a+b = p.form (p.part a+p.part b) (p.fst a+p.fst b)
        (p.snd a+p.snd b) (p.rest a+p.rest b) := by
      simp only [form,map_add]
      linear_combination p.expand a + p.expand b
    rw [e,p.unform]

def trace : Trace A B where
  up := p.up
  out := p.top
  linear w a := by
    have e : p.up w*a = p.form (w*p.part a) (w*p.fst a) (w*p.snd a) (w*p.rest a) := by
      simp only [form,map_mul]
      linear_combination p.up w * p.expand a
    change p.rest (p.up w*a) = w * p.rest a
    rw [e,p.unform]
  faithful a h := by
    change ∀ b, p.rest (a*b) = 0 at h
    have ha := h (p.x*p.y)
    have hb := h p.y
    have hc := h p.x
    have hd := h 1
    rw [mul_one] at hd
    rw [← p.rebuild a,← mul_assoc,p.times_x,p.times_y,p.unform] at ha
    rw [← p.rebuild a,p.times_y,p.unform] at hb
    rw [← p.rebuild a,p.times_x,p.unform] at hc
    rw [p.expand a,ha,hb,hc,hd]
    simp

end Peel

end
end PartitionCuts.Square
end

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
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ}

structure Rows (H : Finset (Finset V)) (r : ℕ) (I : Type) where
  a : I → Finset V
  b : I → Finset V
  co : I → Finset (Finset V)
  large : Large H
  apart : ∀ i, Disjoint (a i) (b i)
  sub : ∀ i, co i ⊆ H
  count : ∀ i, (co i).card = r
  pack : ∀ i, Packing (co i)
  free : ∀ i, Disjoint (Support (co i)) (a i ∪ b i)
  cross : ∀ i j, i ≠ j → Disjoint (a i) (b j) → ¬ Can H r (a i ∪ b j)

variable {s t : Finset (Finset V)} {A B : Finset V} {k : ℕ}

lemma splice (h : Large H) (hs : s ⊆ H) (ht : t ⊆ H)
    (hp : Packing s) (hq : Packing t) (ha : Disjoint (Support s) A)
    (hb : Disjoint (Support t) B) (hd : Disjoint (A ∪ Support s) (B ∪ Support t))
    (hc : Can H k (A ∪ Support s ∪ (B ∪ Support t))) :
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
  have hc' := hc.attach h (union_subset hs ht) (hp.join hq hst) d
  rw [card_union_of_disjoint (h.apart hs hst)] at hc'
  exact ⟨hab,hc'⟩

namespace Rows

def left (R : Rows H r I) (i : I) (s : Finset (Finset V)) := R.a i ∪ Support s

lemma apart_right (R : Rows H r I) (i : I) (hs : s ⊆ R.co i) :
    Disjoint (R.left i s) (R.b i ∪ Support (R.co i \ s)) := by
  have can : Can H 0 (R.a i ∪ R.b i ∪ Support (R.co i)) :=
    ⟨∅,empty_subset _,rfl,by simp [Packing],by simp [Support]⟩
  exact (keep_cuts (R.pack i) (R.free i) (R.apart i) hs can).1

lemma compare (R : Rows H r I) {i j : I} (hs : s ⊆ R.co i) (ht : t ⊆ R.co j)
    (he : s.card = t.card) (hl : R.left i s ⊆ R.left j t) :
    i = j ∧ s = t := by
  have dis := (R.apart_right j ht).mono_left hl
  have eq : i = j := by
    by_contra ne
    have d : R.co j \ t ⊆ R.co j := sdiff_subset
    have can : Can H 0 (R.left i s ∪ (R.b j ∪ Support (R.co j \ t))) :=
      ⟨∅,empty_subset _,rfl,by simp [Packing],by simp [Support]⟩
    have join := splice R.large (hs.trans (R.sub i)) (d.trans (R.sub j))
      ((R.pack i).restrict hs) ((R.pack j).restrict d)
      ((disjoint_union_right.mp (R.free i)).1.mono_left (support_mono hs))
      ((disjoint_union_right.mp (R.free j)).2.mono_left (support_mono d)) dis can
    have size : 0 + (s.card + (R.co j \ t).card) = r := by
      rw [he,card_sdiff_of_subset ht]
      have := card_le_card ht
      have := R.count j
      omega
    rw [size] at join
    exact R.cross i j ne join.1 join.2
  subst j
  have far := (disjoint_union_right.mp (disjoint_union_left.mp dis).2).2
  have out := R.large.apart (hs.trans (R.sub i)) far
  have st : s ⊆ t := fun E h => by_contra fun hn =>
    disjoint_left.mp out h (mem_sdiff.mpr ⟨hs h,hn⟩)
  exact ⟨rfl,eq_of_subset_of_card_le st he.ge⟩

end Rows

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ} [Fintype I]

def Many (V I : Type) [Fintype V] [Fintype I] (r : ℕ) : Prop :=
  3*(r+1:ℝ)*2^Fintype.card V ≤
    exp ((r:ℝ)/900) * (Fintype.card I * (2:ℝ)^r * √(Fintype.card V : ℝ))

namespace Rows

def localAv (R : Rows H r I) (i : I) (f : Finset V → ℝ) :=
  av fun t : ↥((R.co i).powerset) => f (R.left i t.val)

def avg (R : Rows H r I) (f : Finset V → ℝ) := av fun i => R.localAv i f

omit [Fintype I] in
lemma on_row (R : Rows H r I) (i : I) (f : Finset V → ℝ) :
    R.localAv i f = (∑ t ∈ (R.co i).powerset, f (R.left i t))/2^r := by
  unfold localAv av
  rw [Fintype.card_coe,card_powerset,R.count,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  exact sum_attach (R.co i).powerset (fun t => f (R.left i t))

lemma cut_exp [Nonempty I] (R : Rows H r I) (f : Finset V → ℝ) :
    exp (R.avg f) ≤ R.avg (fun S => exp (f S)) := by
  unfold avg
  apply le_trans (av_exp _)
  apply av_mono
  intro i
  have : Nonempty ↥((R.co i).powerset) :=
    ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩
  exact av_exp _

lemma cut_sum (R : Rows H r I) {A : Type} (s : Finset A) (f : A → Finset V → ℝ) :
    R.avg (fun S => ∑ a ∈ s, f a S) = ∑ a ∈ s, R.avg (f a) := by
  unfold avg localAv
  simp only [av_sum]

lemma cut_mul (R : Rows H r I) (x : ℝ) (f : Finset V → ℝ) :
    R.avg (fun S => x * f S) = x * R.avg f := by
  unfold avg localAv
  simp only [av_mul]

lemma cut_add (R : Rows H r I) (f g : Finset V → ℝ) :
    R.avg (fun S => f S + g S) = R.avg f + R.avg g := by
  unfold avg localAv
  simp only [av_add]

variable [Fintype V] {f : Finset V → ℝ}

lemma tilt_one (R : Rows H r I) (u : ℕ) (h : Rising f)
    (hz : ∀ v S, |f S - f (turn v S)| ≤ 1/2) :
    √(Fintype.card V : ℝ) * (∑ i, ∑ t ∈ (R.co i).powersetCard u,
      exp (f (R.left i t))) ≤ 3*∑ S, exp (f S) := by
  classical
  let J := (i : I) × ↥((R.co i).powersetCard u)
  let g (p : J) := R.left p.1 p.2.val
  have eq (p q : J) (he : g p ⊆ g q) : p = q := by
    obtain ⟨i,s⟩ := p
    obtain ⟨j,t⟩ := q
    obtain ⟨hs,cs⟩ := mem_powersetCard.mp s.property
    obtain ⟨ht,ct⟩ := mem_powersetCard.mp t.property
    obtain ⟨e,es⟩ := R.compare hs ht (cs.trans ct.symm) he
    subst j
    rw [show s = t from Subtype.ext es]
  let A := univ.image g
  have anti (S) (hs : S ∈ A) (T) (ht : T ∈ A) (sub : S ⊆ T) : S = T := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    obtain ⟨q,_,rfl⟩ := mem_image.mp ht
    exact congrArg _ (eq p q sub)
  have cut := tilt_anti A anti h hz
  unfold A at cut
  have inj : Set.InjOn g (↑(univ : Finset J)) := fun p _ q _ e => eq p q e.subset
  rw [sum_image inj,
    Fintype.sum_sigma] at cut
  refine le_trans (le_of_eq ?_) cut
  congr 1
  apply sum_congr rfl
  intro i _
  exact (sum_attach ((R.co i).powersetCard u) (fun t => exp (f (R.left i t)))).symm

lemma tilt_all (R : Rows H r I) (h : Rising f)
    (hz : ∀ v S, |f S - f (turn v S)| ≤ 1/2) :
    √(Fintype.card V : ℝ) * (∑ i, ∑ t ∈ (R.co i).powerset,
      exp (f (R.left i t))) ≤ (r+1:ℝ)*(3*∑ S, exp (f S)) := by
  have ha := sum_le_sum (s := range (r+1)) fun u _ => R.tilt_one u h hz
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_sum,sum_comm] at ha
  simpa only [sum_powerset,R.count] using ha

lemma comparison [Nonempty I] [Nonempty V] (R : Rows H r I)
    (many : Many V I r) (h : Rising f) (hz : ∀ v S, |f S - f (turn v S)| ≤ 1/2) :
    R.avg (fun S => exp (f S)) ≤ exp ((r:ℝ)/900) * av (fun S => exp (f S)) := by
  have sumid : (Fintype.card I : ℝ) * 2^r * R.avg (fun S => exp (f S)) =
      ∑ i, ∑ t ∈ (R.co i).powerset, exp (f (R.left i t)) := by
    unfold avg
    rw [mul_right_comm,av_eq,sum_mul]
    exact sum_congr rfl fun i _ => by rw [on_row,div_mul_cancel₀ _ (by positivity)]
  let a := av (fun S => exp (f S))
  have ha : 0 ≤ a := av_nonneg fun S => (exp_pos _).le
  have id : 2^Fintype.card V * a = ∑ S, exp (f S) := by
    have e := av_eq (fun S => exp (f S))
    rw [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat] at e
    exact e
  have pos : 0 < Fintype.card I * (2:ℝ)^r * √(Fintype.card V : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ pos
  have left := R.tilt_all h hz
  rw [← sumid,← id] at left
  unfold Many at many
  have hm := mul_le_mul_of_nonneg_right many ha
  change _ ≤ _ * (_ * a)
  linarith [show 0 ≤ (r+1:ℝ)*2^Fintype.card V*a by positivity]

end Rows

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real
variable {V : Type} [DecidableEq V] [Fintype V]
  {s : Finset (Finset V)} {A E : Finset V}

lemma form_step (p : V → ℝ) (A E : Finset V) (h : Disjoint E A) :
    form p (A ∪ E) = form p A + 2*∑ v ∈ E, p v := by
  have e : ∑ v ∈ E, p v = ∑ v, if v ∈ E then p v else 0 := by simp
  unfold form
  rw [e,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases he : v ∈ E
  · have ha := disjoint_left.mp h he
    simp [spin,ha,he]
    ring
  · simp [spin,he]

lemma join_step (p : V → ℝ) (t : Finset (Finset V)) (ht : t ⊆ s)
    (hs : Disjoint E (Support s)) (ha : Disjoint E A) :
    form p (A ∪ Support (insert E t)) = form p (A ∪ Support t) + 2*∑ v ∈ E, p v := by
  have e : A ∪ Support (insert E t) = A ∪ Support t ∪ E := by
    rw [show Support (insert E t) = E ∪ Support t by simp [Support]]
    ac_rfl
  rw [e,form_step p _ E (disjoint_union_right.mpr ⟨ha,hs.mono_right (support_mono ht)⟩)]

lemma split_cosh (x y : ℝ) :
    cosh x + cosh (x + 2*y) = 2*cosh y*cosh (x+y) := by
  have e := cosh_sub (x+y) y
  have k := cosh_add (x+y) y
  rw [add_sub_cancel_right] at e
  rw [show x+2*y = x+y+y by ring,k,e]
  ring

lemma pack_cosh (p : V → ℝ) (hp : Packing s) (hd : Disjoint (Support s) A)
    (b : ℝ) :
    (2:ℝ)^s.card * exp ((∑ v ∈ Support s, p v)/16 - 0.03159*s.card) ≤
      ∑ t ∈ s.powerset, cosh (form p (A ∪ Support t)/4 + b) := by
  induction s using Finset.induction_on generalizing b with
  | empty => simp [Support]
  | @insert E s he ih =>
    obtain ⟨h,hE⟩ := (insert_packing he).mp hp
    have side : Support (insert E s) = E ∪ Support s := by simp [Support]
    rw [side,disjoint_union_left] at hd
    let x := (∑ v ∈ E, p v)/4
    let u := (∑ v ∈ Support s, p v)/16 - 0.03159*s.card
    rw [side,sum_union hE,card_insert_of_notMem he,Nat.cast_add,Nat.cast_one,
      sum_powerset_insert he,← sum_add_distrib]
    calc
      _ = (2*exp (x/4-0.03159))*((2:ℝ)^s.card*exp u) := by
        unfold x u
        rw [show ((∑ v ∈ E, p v) + ∑ v ∈ Support s, p v)/16 - 0.03159*(s.card+1) =
            ((∑ v ∈ E, p v)/4/4-0.03159)+((∑ v ∈ Support s, p v)/16-0.03159*s.card) by ring,
          Real.exp_add,pow_succ]
        ring
      _ ≤ (2*cosh x)*∑ t ∈ s.powerset, cosh (form p (A ∪ Support t)/4+(b+x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (cosh_tangent x) (by norm_num))
          (ih h hd.2 (b+x)) (by positivity) (by positivity)
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro t ht
        rw [join_step p _ (mem_powerset.mp ht) hE hd.1]
        have eq : (form p (A ∪ Support t) + 2 * ∑ v ∈ E, p v)/4 + b =
            form p (A ∪ Support t)/4 + b + 2*x := by unfold x; ring
        rw [eq,split_cosh,add_assoc]

lemma pack_abs (p : V → ℝ) (hp : Packing s) (hd : Disjoint (Support s) A)
    (he : E ∈ s) :
    (2:ℝ)^s.card * (∑ v ∈ E, p v) ≤ ∑ t ∈ s.powerset, |form p (A ∪ Support t)| := by
  let u := s.erase E
  have eq : s = insert E u := (insert_erase he).symm
  have no : E ∉ u := notMem_erase _ _
  have dis := ((insert_packing no).mp (eq ▸ hp : Packing (insert E u))).2
  have hA := hd.mono_left (support_mem he)
  rw [eq,card_insert_of_notMem no,pow_succ,sum_powerset_insert no,← sum_add_distrib]
  have e : (2:ℝ)^u.card * 2 * (∑ v ∈ E, p v) =
      ∑ _t ∈ u.powerset, 2 * ∑ v ∈ E, p v := by
    rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  rw [e]
  apply sum_le_sum
  intro t ht
  rw [join_step p _ (mem_powerset.mp ht) dis hA]
  linarith [neg_le_abs (form p (A ∪ Support t)),
    le_abs_self (form p (A ∪ Support t) + 2 * ∑ v ∈ E, p v)]

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype V] {H : Finset (Finset V)} {r u : ℕ}

def wt (p : V → ℝ) (U : Finset V) := ∑ v ∈ U, p v

omit [Fintype V] in
lemma sum_wt (p : V → ℝ) {s : Finset (Finset V)} (hs : Packing s) :
    ∑ E ∈ s, wt p E = wt p (Support s) := by
  exact (sum_biUnion hs).symm

def rowMean (R : Rows H r I) (u : ℕ) (i : I) (f : Finset V → ℝ) :=
  mean (R.co i) u (fun t => f (R.left i t))

lemma row_complement (R : Rows H r I) (i : I) (p : V → ℝ)
    {t : Finset (Finset V)} (ht : t ⊆ R.co i) :
    form p (R.left i t) - form p (R.left i (R.co i \ t)) =
      2 * signed (R.co i) (wt p) t := by
  have hd : Disjoint (Support (R.co i)) (R.a i) := (disjoint_union_right.mp (R.free i)).1
  rw [signed_sub _ ht,sum_wt _ ((R.pack i).restrict ht),
    sum_wt _ ((R.pack i).restrict sdiff_subset)]
  unfold wt Rows.left
  rw [form_step _ _ _ (hd.mono_left (support_mono ht)),
    form_step _ _ _ (hd.mono_left (support_mono sdiff_subset))]
  ring

lemma row_linear (R : Rows H r I) (i : I) (p : V → ℝ) (hu : u ≤ r) :
    (r:ℝ)*(rowMean R u i (form p) - rowMean R (r-u) i (form p)) =
      2*(2*u-(r:ℝ))*wt p (Support (R.co i)) := by
  have hl : u ≤ (R.co i).card := by rwa [R.count]
  have h := mean_signed hl (wt p)
  rw [sum_wt _ (R.pack i),R.count] at h
  have e : mean (R.co i) u (fun t => form p (R.left i t) -
      form p (R.left i (R.co i \ t))) = mean (R.co i) u
      (fun t => 2 * signed (R.co i) (wt p) t) :=
    mean_congr fun _ ht _ => row_complement R i p ht
  rw [mean_sub,mean_rest hl (fun t => form p (R.left i t)),R.count,mean_mul] at e
  unfold rowMean
  rw [e,mul_left_comm,h]
  ring

lemma row_abs (R : Rows H r I) (i : I) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hu : u ≤ r)
    (hr : 1 ≤ r) {E : Finset V} (he : E = ∅ ∨ E ∈ R.co i) :
    2*r*wt p E ≤ 2*wt p (Support (R.co i)) + ((r:ℝ)-1)*
      (rowMean R u i (fun S => |form p S|) + rowMean R (r-u) i (fun S => |form p S|)) := by
  have hl : u ≤ (R.co i).card := by rwa [R.count]
  have hw (U : Finset V) : 0 ≤ wt p U := sum_nonneg fun _ _ => hp _
  have hr' : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hr)
  have aux (j) : 0 ≤ rowMean R j i (fun S => |form p S|) :=
    av_nonneg fun _ => abs_nonneg _
  rcases he with rfl|he
  · rw [show wt p ∅ = 0 by simp [wt],mul_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (hw _))
      (mul_nonneg hr' (add_nonneg (aux _) (aux _)))
  have h := signed_detect hl he (wt p) hw
  rw [sum_wt _ (R.pack i),R.count] at h
  have h₂ : mean (R.co i) u (fun t => 2*|signed (R.co i) (wt p) t|) ≤
      mean (R.co i) u (fun t => |form p (R.left i t)| +
        |form p (R.left i (R.co i \ t))|) := by
    apply mean_mono
    intro t ht _
    have hx := abs_sub (form p (R.left i t)) (form p (R.left i (R.co i \ t)))
    rwa [row_complement R i p ht,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hx
  rw [mean_mul,mean_add,mean_rest hl (fun t => |form p (R.left i t)|),R.count] at h₂
  unfold rowMean
  linarith [mul_le_mul_of_nonneg_left h₂ hr']

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {I J V : Type} [Fintype I] [DecidableEq V]

def inc (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

def freq (U : I → Finset V) (v : V) : ℝ := av fun i => inc (U i) v

lemma inc_ge (S : Finset V) (v : V) : 0 ≤ inc S v := by
  unfold inc
  split <;> norm_num

lemma inc_le (S : Finset V) (v : V) : inc S v ≤ 1 := by
  unfold inc
  split <;> norm_num

lemma freq_ge (U : I → Finset V) (v : V) : 0 ≤ freq U v :=
  av_nonneg fun _ => inc_ge _ _

lemma freq_le [Nonempty I] (U : I → Finset V) (v : V) : freq U v ≤ 1 :=
  av_le fun _ => inc_le _ _

variable [Fintype V]

def energy (p : V → ℝ) := ∑ v, p v ^ 2

lemma inc_dot (S : Finset V) (p : V → ℝ) :
    (∑ v, inc S v * p v) = ∑ v ∈ S, p v := by simp [inc]

lemma inc_card (S : Finset V) : (∑ v, inc S v) = (S.card : ℝ) := by simp [inc]

lemma freq_dot (U : I → Finset V) (p : V → ℝ) :
    av (fun i => ∑ v ∈ U i, p v) = ∑ v, freq U v * p v := by
  rw [av_congr (fun i => (inc_dot (U i) p).symm),av_sum]
  simp only [av_rmul,freq]

lemma freq_self (U : I → Finset V) :
    av (fun i => ∑ v ∈ U i, freq U v) = energy (freq U) := by
  rw [freq_dot]
  simp only [energy,sq]

lemma inc_cross (S T : Finset V) : (∑ v, inc S v * inc T v) = ((S ∩ T).card : ℝ) := by
  rw [← inc_card]
  apply sum_congr rfl
  intro v _
  by_cases hs : v ∈ S <;> by_cases ht : v ∈ T <;> simp [inc,hs,ht]

lemma freq_cross (U : I → Finset V) :
    av (fun i => av (fun j => ((U i ∩ U j).card : ℝ))) = energy (freq U) := by
  simp only [← inc_cross,av_sum,av_mul,av_rmul,energy,freq,sq]

variable [Fintype J]

lemma freq_cross_sum (W : J → I → Finset V) :
    av (fun i => av (fun j => ∑ e, ((W e i ∩ W e j).card : ℝ))) =
      ∑ e, energy (freq (W e)) := by
  simp only [av_sum,freq_cross]

omit [Fintype V] in
lemma inc_sum (f : J → Finset V) (v : V)
    (h : ∀ e d, v ∈ f e → v ∈ f d → e = d)
    {U : Finset V} (sub : ∀ e, f e ⊆ U) : (∑ e, inc (f e) v) ≤ inc U v := by
  classical
  by_cases hv : ∃ e, v ∈ f e
  · obtain ⟨e,he⟩ := hv
    rw [sum_eq_single_of_mem e (mem_univ _)]
    · simp [inc,he,sub e he]
    · intro d _ ne
      exact ite_eq_right fun hd => ne (h _ _ hd he)
  · push Not at hv
    simp only [inc,hv,↓reduceIte,sum_const_zero]
    exact inc_ge U v

omit [Fintype V] in
lemma freq_sum (W : J → I → Finset V) (U : I → Finset V)
    (h : ∀ i v e d, v ∈ W e i → v ∈ W d i → e = d)
    (sub : ∀ i e, W e i ⊆ U i) (v : V) :
    (∑ e, freq (W e) v) ≤ freq U v := by
  unfold freq
  rw [← av_sum]
  exact av_mono fun i => inc_sum (fun e => W e i) v (h i v) (sub i)

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ} [Fintype I] [Fintype V]
    [Nonempty I] [Nonempty V]

namespace Rows

lemma moment (R : Rows H r I) (many : Many V I r) {f : Finset V → ℝ} {p : V → ℝ}
    (h : Rising f) (d : Diff p f) (hp : ∀ v, p v ≤ 1) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/4) :
    R.avg (fun S => exp (t*f S)) ≤ exp ((r:ℝ)/900 + t*av f + t^2*energy p/2) := by
  have hdiff := d.smul ht
  have bound (v) (S) : |t*f S - t*f (turn v S)| ≤ 1/2 := by
    apply le_trans (hdiff v S)
    linarith [mul_le_mul_of_nonneg_left (hp v) ht]
  apply le_trans (R.comparison many (h.smul ht) bound)
  apply le_trans (mul_le_mul_of_nonneg_left (bounded_mgf hdiff) (exp_pos _).le)
  simp only [av_mul,mul_pow,← mul_sum,energy,← Real.exp_add,add_assoc,le_refl]

lemma linear_upper (R : Rows H r I) (many : Many V I r) (p : V → ℝ)
    (hp : ∀ v, |p v| ≤ 1) :
    R.avg (fun S => exp (form p S / 4)) ≤ exp ((r:ℝ)/900 + energy p/32) := by
  have h := R.moment many (form_rise p) (form_diff p) hp
    (show (0:ℝ) ≤ 1/4 by norm_num) le_rfl
  rw [form_av] at h
  have e : energy (fun v => |p v|) = energy p := by simp [energy]
  rw [e] at h
  simp only [show ∀ S, form p S/4 = 1/4 * form p S by intro S; ring]
  apply le_trans h
  rw [exp_le_exp]
  linarith

lemma cosh_upper (R : Rows H r I) (many : Many V I r) (p : V → ℝ)
    (hp : ∀ v, |p v| ≤ 1) :
    R.avg (fun S => cosh (form p S / 4)) ≤ exp ((r:ℝ)/900 + energy p/32) := by
  let q (v : V) := -p v
  have g := R.linear_upper many q (fun v => by simpa [q] using hp v)
  have eq (S : Finset V) : form q S = -form p S := by
    simp [q,form,sum_neg_distrib]
  have e : energy q = energy p := by simp [q,energy]
  simp only [eq,e] at g
  have id (S : Finset V) : cosh (form p S / 4) =
      1/2 * (exp (form p S/4) + exp (-form p S/4)) := by
    rw [cosh_eq,neg_div]; ring
  simp only [id,cut_mul,cut_add]
  linarith [R.linear_upper many p hp]

omit [Nonempty V] in
lemma cosh_lower (R : Rows H r I) (p : V → ℝ) :
    exp ((∑ v, freq (fun i => Support (R.co i)) v * p v)/16 - 0.03159*r) ≤
      R.avg (fun S => cosh (form p S / 4)) := by
  let U i := Support (R.co i)
  let g (i : I) := (∑ v ∈ U i, p v)/16 - 0.03159*r
  have e : av g = (∑ v, freq U v * p v)/16 - 0.03159*r := by
    unfold g
    rw [av_sub,av_div,av_const,freq_dot]
  rw [← e]
  apply le_trans (av_exp g)
  unfold avg
  apply av_mono
  intro i
  rw [on_row,le_div_iff₀ (by positivity),mul_comm]
  have h := pack_cosh p (R.pack i) (disjoint_union_right.mp (R.free i)).1 0
  simpa only [add_zero,R.count,g,U,left] using h

theorem overlap (R : Rows H r I) (many : Many V I r) :
    energy (freq (fun i => Support (R.co i))) ≤ 1.0465*r := by
  let p := freq (fun i => Support (R.co i))
  have hp (v) : |p v| ≤ 1 := by
    rw [abs_of_nonneg (freq_ge _ _)]
    exact freq_le _ _
  have h := (R.cosh_lower p).trans (R.cosh_upper many p hp)
  rw [exp_le_exp] at h
  have e : ∑ v, freq (fun i => Support (R.co i)) v * p v = energy p := by
    unfold energy
    exact sum_congr rfl fun _ _ => (sq _).symm
  rw [e] at h
  change energy p ≤ _
  linarith [show 0 ≤ (r:ℝ) by positivity]

end Rows

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ} {J : Type} [Fintype I] [Fintype J] [Fintype V]

def probe (w : J → V → ℝ) (S : Finset V) := ∑ e, |form (w e) S|

def gap (p : V → ℝ) := av (fun S => (|form p S|-1)^2)

lemma gap_eq (p : V → ℝ) :
    gap p = energy p - 2*av (fun S => |form p S|) + 1 := by
  unfold gap
  simp only [sub_sq,sq_abs,one_pow,mul_one,av_add,av_sub,av_mul,av_const,form_l2,energy]

lemma gap_sum (w : J → V → ℝ) :
    ∑ e, gap (w e) = (∑ e, energy (w e)) - 2*av (probe w) + Fintype.card J := by
  unfold probe
  rw [av_sum]
  simp only [gap_eq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    nsmul_eq_mul,mul_one]

lemma probe_rise (w : J → V → ℝ) (hw : ∀ e v, 0 ≤ w e v) : Rising (probe w) := by
  intro v u ne S hv hu
  unfold probe
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun e _ => abs_rise (w e) (hw e) v u ne S hv hu

lemma probe_diff (w : J → V → ℝ) (hw : ∀ e v, 0 ≤ w e v) (p : V → ℝ)
    (hp : ∀ v, (∑ e, w e v) ≤ p v) : Diff p (probe w) := by
  intro v S
  unfold probe
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hp v) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  have h : |form (w e) S - form (w e) (turn v S)| ≤ 2 * |w e v| :=
    form_diff (w e) v S
  rw [abs_of_nonneg (hw e v)] at h
  have h' := h
  rw [abs_sub_comm] at h'
  exact abs_le.mpr ⟨by linarith [(abs_sub_abs_le_abs_sub _ _).trans h'],
    (abs_sub_abs_le_abs_sub _ _).trans h⟩

namespace Rows

lemma part_lower (R : Rows H r I) (a : I → Finset V)
    (ha : ∀ i, a i = ∅ ∨ a i ∈ R.co i) :
    energy (freq a) ≤ R.avg (fun S => |form (freq a) S|) := by
  rw [← freq_self]
  apply av_mono
  intro i
  rw [on_row,le_div_iff₀ (by positivity),mul_comm]
  rcases ha i with he|he
  · rw [he,sum_empty,mul_zero]
    exact sum_nonneg fun t _ => abs_nonneg _
  · have e := pack_abs (freq a) (R.pack i) (disjoint_union_right.mp (R.free i)).1 he
    rw [R.count] at e
    exact e

lemma probe_lower (R : Rows H r I) (W : J → I → Finset V)
    (ha : ∀ e i, W e i = ∅ ∨ W e i ∈ R.co i) :
    (∑ e, energy (freq (W e))) ≤ R.avg (probe (fun e => freq (W e))) := by
  unfold probe
  rw [R.cut_sum univ (fun e S => |form (freq (W e)) S|)]
  exact sum_le_sum fun e _ => R.part_lower (W e) (ha e)

variable [Nonempty I] [Nonempty V]

theorem probe_small (R : Rows H r I) (many : Many V I r) (W : J → I → Finset V)
    (ha : ∀ e i, W e i = ∅ ∨ W e i ∈ R.co i)
    (extra : ∀ v, (∑ e, freq (W e) v) ≤ freq (fun i => Support (R.co i)) v) :
    ∑ e, gap (freq (W e)) ≤ Fintype.card J - (∑ e, energy (freq (W e))) + 0.0965*r := by
  let p := freq (fun i => Support (R.co i))
  let w e := freq (W e)
  have nn (e v) : 0 ≤ w e v := freq_ge _ _
  have ex := R.moment many (probe_rise w nn) (probe_diff w nn p extra)
    (fun _ => freq_le _ _) (show (0:ℝ) ≤ 1/22 by norm_num) (by norm_num)
  have e := (R.cut_exp _).trans ex
  rw [cut_mul,exp_le_exp] at e
  have bound : energy p ≤ 1.0465*r := R.overlap many
  have low : (∑ e, energy (w e)) ≤ R.avg (probe w) := R.probe_lower W ha
  change ∑ e, gap (w e) ≤ Fintype.card J - (∑ e, energy (w e)) + 0.0965*r
  rw [gap_sum]
  linarith [show 0 ≤ (r:ℝ) by positivity]

end Rows

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype I] {H : Finset (Finset V)} {r u : ℕ}

def cut (R : Rows H r I) (u : ℕ) (f : Finset V → ℝ) := av fun i => rowMean R u i f

lemma cut_sum {J : Type} (R : Rows H r I) (u : ℕ) (L : Finset J) (f : J → Finset V → ℝ) :
    cut R u (fun S => ∑ j ∈ L, f j S) = ∑ j ∈ L, cut R u (f j) := by
  simp only [cut,rowMean,mean_sum,av_sum]

lemma cut_mul (R : Rows H r I) (u : ℕ) (a : ℝ) (f : Finset V → ℝ) :
    cut R u (fun S => a*f S) = a*cut R u f := by
  simp only [cut,rowMean,mean_mul,av_mul]

lemma cut_sum_eq [Nonempty I] (R : Rows H r I) (hu : u ≤ r) (f : Finset V → ℝ) :
    (Fintype.card I:ℝ) * r.choose u * cut R u f =
      ∑ i, ∑ t ∈ (R.co i).powersetCard u, f (R.left i t) := by
  unfold cut rowMean
  rw [mul_right_comm,av_eq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]
  have z := mean_eq (show u ≤ (R.co i).card by rwa [R.count]) (fun t => f (R.left i t))
  rwa [R.count] at z

lemma cut_exp [Nonempty I] (R : Rows H r I) (hu : u ≤ r) (f : Finset V → ℝ) :
    Real.exp (cut R u f) ≤ cut R u (fun S => Real.exp (f S)) := by
  apply (av_exp _).trans
  apply av_mono
  intro i
  let _ := sample (show u ≤ (R.co i).card by rwa [R.count])
  exact av_exp _

variable [Fintype V]

lemma cut_linear (R : Rows H r I) (hu : u ≤ r) :
    let p := freq (fun i => Support (R.co i))
    (r:ℝ) * (cut R u (form p) - cut R (r-u) (form p)) =
      2*(2*u-(r:ℝ))*energy p := by
  intro p
  have he := av_congr fun i => row_linear R i p hu
  rw [av_mul,av_mul,av_sub] at he
  exact he.trans (congrArg (fun a => 2*(2*u-(r:ℝ))*a) (freq_self _))

variable {J : Type} [Fintype J]

lemma cut_abs (R : Rows H r I) (hu : u ≤ r) (hr : 1 ≤ r)
    (W : J → I → Finset V) (ha : ∀ e i, W e i = ∅ ∨ W e i ∈ R.co i)
    (hs : ∀ v, (∑ e, freq (W e) v) ≤ freq (fun i => Support (R.co i)) v) :
    let f := probe (fun e => freq (W e))
    2*r*(∑ e, energy (freq (W e))) ≤ 2*energy (freq (fun i => Support (R.co i))) +
      ((r:ℝ)-1)*(cut R u f + cut R (r-u) f) := by
  intro f
  let p := freq (fun i => Support (R.co i))
  have h (e : J) := av_mono fun i =>
    row_abs R i (freq (W e)) (freq_ge _) hu hr (ha e i)
  have hb (e : J) : 2*r*energy (freq (W e)) ≤ 2*(∑ v, p v * freq (W e) v) +
      ((r:ℝ)-1)*(cut R u (fun S => |form (freq (W e)) S|) +
      cut R (r-u) (fun S => |form (freq (W e)) S|)) := by
    have z := h e
    simp only [av_add,av_mul,wt] at z
    rw [freq_self,freq_dot] at z
    exact z
  have h₁ := sum_le_sum (s := univ) fun e _ => hb e
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,sum_comm] at h₁
  have hx : (∑ v, ∑ e, p v * freq (W e) v) ≤ energy p := by
    apply sum_le_sum
    intro v _
    rw [← mul_sum,sq]
    exact mul_le_mul_of_nonneg_left (hs v) (freq_ge _ _)
  unfold f probe
  rw [cut_sum R u univ (fun e S => |form (freq (W e)) S|),
    cut_sum R (r-u) univ (fun e S => |form (freq (W e)) S|)]
  exact h₁.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx (by norm_num)) _)

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real Layers
variable {V : Type} [DecidableEq V] [Fintype V] {f : Finset V → ℝ} {c : ℝ}

theorem sharp_anti (A : Finset (Finset V))
    (anti : ∀ S ∈ A, ∀ T ∈ A, S ⊆ T → S = T)
    (h : Rising f) (hc : 0 ≤ c) (hz : ∀ v S, exp |f S - f (turn v S)| ≤ 2*c-1) :
    √(Fintype.card V : ℝ) * (∑ S ∈ A, exp (f S)) ≤
      c*(∑ S, exp (f S)) := by
  obtain ⟨D,hd⟩ := layers_of_anti A anti
  have b := sharp_tilt D h hc hz
  rw [hd,av,av,← mul_div_assoc,← mul_div_assoc] at b
  have e : ∑ S, exp (f S)*flag A S = ∑ S ∈ A, exp (f S) := by
    simp [flag]
  rw [e] at b
  exact (div_le_div_iff_of_pos_right (by positivity)).mp b

variable {I : Type} [Fintype I] {H : Finset (Finset V)} {r u : ℕ}

lemma sharp_one (R : Rows H r I) (u : ℕ) (h : Rising f)
    (hc : 0 ≤ c) (hz : ∀ v S, exp |f S - f (turn v S)| ≤ 2*c-1) :
    √(Fintype.card V : ℝ) * (∑ i, ∑ t ∈ (R.co i).powersetCard u,
      exp (f (R.left i t))) ≤ c*∑ S, exp (f S) := by
  classical
  let J := (i : I) × ↥((R.co i).powersetCard u)
  let g (p : J) := R.left p.1 p.2.val
  have eq (p q : J) (he : g p ⊆ g q) : p = q := by
    obtain ⟨i,s⟩ := p
    obtain ⟨j,t⟩ := q
    obtain ⟨hs,cs⟩ := mem_powersetCard.mp s.property
    obtain ⟨ht,ct⟩ := mem_powersetCard.mp t.property
    obtain ⟨e,es⟩ := R.compare hs ht (cs.trans ct.symm) he
    subst j
    rw [show s = t from Subtype.ext es]
  let A := univ.image g
  have anti (S) (hs : S ∈ A) (T) (ht : T ∈ A) (sub : S ⊆ T) : S = T := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    obtain ⟨q,_,rfl⟩ := mem_image.mp ht
    exact congrArg _ (eq p q sub)
  have cut := sharp_anti A anti h hc hz
  unfold A at cut
  have inj : Set.InjOn g (↑(univ : Finset J)) := fun p _ q _ e => eq p q e.subset
  rw [sum_image inj,
    Fintype.sum_sigma] at cut
  refine le_trans (le_of_eq ?_) cut
  congr 1
  apply sum_congr rfl
  intro i _
  exact (sum_attach ((R.co i).powersetCard u) (fun t => exp (f (R.left i t)))).symm

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {H : Finset (Finset V)} {r u : ℕ} {c L : ℝ}

def Enough (V I : Type) [Fintype V] [Fintype I] (r u : ℕ) (c L : ℝ) : Prop :=
  c*2^Fintype.card V ≤ exp L *
    ((Fintype.card I : ℝ)*r.choose u*√(Fintype.card V : ℝ))

omit [DecidableEq V] in
lemma Enough.mirror (h : Enough V I r u c L) (hu : u ≤ r) :
    Enough V I r (r-u) c L := by
  simpa only [Enough,Nat.choose_symm hu] using h

variable [Nonempty V] [Nonempty I] {f : Finset V → ℝ}

lemma compare_layer (R : Rows H r I) (hu : u ≤ r)
    (many : Enough V I r u c L) (h : Rising f)
    (hc : 0 ≤ c) (hz : ∀ v S, exp |f S - f (turn v S)| ≤ 2*c-1) :
    cut R u (fun S => exp (f S)) ≤ exp L * av (fun S => exp (f S)) := by
  let a := av (fun S => exp (f S))
  have ha : 0 ≤ a := av_nonneg fun S => (exp_pos _).le
  have id : 2^Fintype.card V * a = ∑ S, exp (f S) := by
    have e := av_eq (fun S => exp (f S))
    rw [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat] at e
    exact e
  have ch := Nat.choose_pos hu
  have pos : 0 < (Fintype.card I:ℝ) * r.choose u * √(Fintype.card V : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ pos
  have left := sharp_one R u h hc hz
  rw [← cut_sum_eq R hu (fun S => exp (f S)),← id] at left
  unfold Enough at many
  have hm := mul_le_mul_of_nonneg_right many ha
  change _ ≤ _ * (_ * a)
  linarith only [left,hm]

lemma slice_moment (R : Rows H r I) (hu : u ≤ r)
    (many : Enough V I r u c L) {p : V → ℝ}
    (h : Rising f) (d : Diff p f) (hp : ∀ v, p v ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (hz : exp (2*t) ≤ 2*c-1) :
    t * cut R u f ≤ L + t * av f + t^2 * energy p / 2 := by
  have hdiff := d.smul ht
  have bound (v) (S) : exp |t*f S - t*f (turn v S)| ≤ 2*c-1 := by
    apply le_trans _ hz
    rw [exp_le_exp]
    apply le_trans (hdiff v S)
    linarith [mul_le_mul_of_nonneg_left (hp v) ht]
  have low := cut_exp R hu (fun S => t*f S)
  rw [cut_mul] at low
  apply exp_le_exp.mp
  apply le_trans low
  apply le_trans (compare_layer R hu many (h.smul ht) hc bound)
  apply le_trans (mul_le_mul_of_nonneg_left (bounded_mgf hdiff) (exp_pos _).le)
  simp only [av_mul,mul_pow,← mul_sum,energy,← Real.exp_add,add_assoc,le_refl]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [Nonempty V] [Nonempty I]
    {H : Finset (Finset V)} {r u : ℕ} {c L t : ℝ}

lemma form_price (R : Rows H r I) (hu : u ≤ r)
    (many : Enough V I r u c L) (p : V → ℝ) (hp : ∀ v, |p v| ≤ 1)
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hz : exp (2*t) ≤ 2*c-1) :
    t * cut R u (form p) ≤ L + t^2 * energy p / 2 := by
  have h := slice_moment R hu many (form_rise p) (form_diff p) hp ht hc hz
  simpa [form_av,energy] using h

lemma biased_price (R : Rows H r I) (hu : u ≤ r) (hr : 0 < r)
    (many : Enough V I r u c L) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hz : exp (2*t) ≤ 2*c-1) (hs : t*r = 2*u-(r:ℝ)) :
    t^2 * energy (freq (fun i => Support (R.co i))) ≤ 2*L := by
  let p := freq (fun i => Support (R.co i))
  let q := fun v => -p v
  have hp (v) : |p v| ≤ 1 := by rw [abs_of_nonneg (freq_ge _ _)]; exact freq_le _ _
  have low := form_price R hu many p hp ht hc hz
  have hi := form_price R (Nat.sub_le _ _) (many.mirror hu) q
    (fun v => by simpa [q] using hp v) ht hc hz
  have eq : form q = fun S => (-1)*form p S := by
    funext S
    simp [form,q,sum_neg_distrib]
  have en : energy q = energy p := by simp [q,energy]
  rw [eq,cut_mul,en] at hi
  have he : cut R u (form p) - cut R (r-u) (form p) = 2*t*energy p := by
    apply mul_left_cancel₀ (show (r:ℝ) ≠ 0 by positivity)
    have eq := cut_linear R hu
    dsimp only at eq
    rw [← hs] at eq
    exact eq.trans (by unfold p; ring)
  change t^2 * energy p ≤ _
  linarith only [hi,low,congrArg (fun x => t*x) he]

variable {J : Type} [Fintype J]

lemma gap_price (R : Rows H r I) (hu : u ≤ r) (hr : 1 < r)
    (many : Enough V I r u c L) (ht : 0 < t) (hc : 0 ≤ c)
    (hz : exp (2*t) ≤ 2*c-1) (W : J → I → Finset V)
    (ha : ∀ e i, W e i = ∅ ∨ W e i ∈ R.co i)
    (hs : ∀ v, (∑ e, freq (W e) v) ≤ freq (fun i => Support (R.co i)) v) :
    let P := energy (freq (fun i => Support (R.co i)))
    let Q := ∑ e, energy (freq (W e))
    (∑ e, gap (freq (W e))) ≤ Fintype.card J - Q + 2*(P-Q)/(r-1:ℝ) + t*P + 2*L/t := by
  intro P Q
  let w := fun e => freq (W e)
  let p := freq (fun i => Support (R.co i))
  have hw (e v) : 0 ≤ w e v := freq_ge _ _
  have h := probe_rise w hw
  have d := probe_diff w hw p hs
  have low := slice_moment R hu many h d (freq_le _) ht.le hc hz
  have hi := slice_moment R (Nat.sub_le _ _) (many.mirror hu) h d (freq_le _) ht.le hc hz
  have h₀ : 0 < (r:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hr)
  have aux : 2*Q - 2*(P-Q)/(r-1:ℝ) ≤ cut R u (probe w) + cut R (r-u) (probe w) := by
    rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ h₀]
    have h₁ := cut_abs R hu (by omega) W ha hs
    change 2*r*Q ≤ 2*P + ((r:ℝ)-1)*(cut R u (probe w) + cut R (r-u) (probe w)) at h₁
    linarith only [h₁]
  change (∑ e, gap (w e)) ≤ _
  rw [gap_sum]
  change Q - 2*av (probe w) + Fintype.card J ≤ _
  apply le_of_mul_le_mul_left _ ht
  conv_rhs => rw [mul_add,mul_div_cancel₀ _ ht.ne']
  change t * cut R u (probe w) ≤ L + t * av (probe w) + t^2 * P / 2 at low
  change t * cut R (r-u) (probe w) ≤ L + t * av (probe w) + t^2 * P / 2 at hi
  linarith only [low,hi,mul_le_mul_of_nonneg_left aux ht.le]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {H M s t u : Finset (Finset V)}
  {E F G : Finset V} {r : ℕ}

structure Near (H M : Finset (Finset V)) (r : ℕ) : Prop where
  large : Large H
  sub : M ⊆ H
  pack : Packing M
  card : M.card = r
  cap : ∀ s ⊆ H, Packing s → s.card ≤ r+1

lemma near_of (h : Large H) (hs : M ⊆ H) (hp : Packing M)
    (hc : M.card = r) (maxi : ¬Can H (r+2) ∅) : Near H M r := by
  refine ⟨h,hs,hp,hc,?_⟩
  intro s u p
  by_contra hn
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq (by omega : r+2 ≤ s.card)
  exact maxi ⟨t,ht.trans u,he,p.restrict ht,by simp⟩

lemma Near.replace (m : Near H M r) (hu : u ⊆ H) (hp : Packing u)
    (ht : t ⊆ M) (hd : Disjoint (Support u) (Support (M \ t))) :
    u.card ≤ t.card + 1 := by
  have h := m.cap _ (union_subset hu (sdiff_subset.trans m.sub))
    (hp.join (m.pack.restrict sdiff_subset) hd)
  rw [card_union_of_disjoint (m.large.apart hu hd),card_sdiff_of_subset ht] at h
  have := card_le_card ht
  have := m.card
  omega

lemma Near.missed (m : Near H M r) (hs : s ⊆ H) (hp : Packing s) :
    (s.filter fun F => (F ∩ Support M).card = 0).card ≤ 1 := by
  let u := s.filter fun F => (F ∩ Support M).card = 0
  have ds : Disjoint (Support u) (Support M) := by
    rw [Support,disjoint_biUnion_left]
    exact fun F hF => disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (mem_filter.mp hF).2)
  have sub : u ⊆ s := filter_subset _ _
  have e := m.replace (sub.trans hs) (hp.restrict sub) (empty_subset M)
    (by rw [sdiff_empty]; exact ds)
  exact e

lemma count_on (hp : Packing s) (E : Finset V) :
    (Support s ∩ E).card = ∑ F ∈ s, (F ∩ E).card := by
  rw [Support,biUnion_inter,card_biUnion]
  · rfl
  · intro F hf G hg ne
    exact (hp hf hg ne).mono inter_subset_left inter_subset_left

lemma Near.overlap (m : Near H M r) (hs : s ⊆ H) (hp : Packing s) :
    s.card ≤ (Support s ∩ Support M).card + 1 := by
  have e : (∑ _ ∈ s, 1 : ℕ) ≤ ∑ F ∈ s,
      ((F ∩ Support M).card + if (F ∩ Support M).card = 0 then 1 else 0) := by
    apply sum_le_sum
    intro F _
    split <;> omega
  rw [sum_add_distrib,sum_boole,← count_on hp,sum_const,smul_eq_mul,mul_one] at e
  exact e.trans (Nat.add_le_add_left (m.missed hs hp) _)

def Entry (M s : Finset (Finset V)) (E F : Finset V) :=
  F ∈ s ∧ (F ∩ Support M).card = 1 ∧ F ∩ Support M ⊆ E

lemma entry_point (he : Entry M s E F) : ∃ x ∈ F, x ∈ E := by
  obtain ⟨x,hx⟩ := card_eq_one.mp he.2.1
  have h : x ∈ F ∩ Support M := by simp [hx]
  exact ⟨x,(mem_inter.mp h).1,he.2.2 h⟩

lemma entry_out (m : Packing M) (he : E ∈ M) (hf : Entry M s E F)
    (hu : G ∈ M) (hne : G ≠ E) : Disjoint F G := by
  apply disjoint_left.mpr
  intro x hx hy
  exact disjoint_left.mp (m hu he hne) hy
    (hf.2.2 (mem_inter.mpr ⟨hx,support_mem hu hy⟩))

lemma entry_exists (h : F ∈ s) (e : (F ∩ Support M).card = 1) :
    ∃ E ∈ M, Entry M s E F := by
  obtain ⟨x,hx⟩ := card_eq_one.mp e
  have h' := (mem_inter.mp (show x ∈ F ∩ Support M by simp [hx])).2
  obtain ⟨E,he,hs⟩ := mem_biUnion.mp h'
  exact ⟨E,he,h,e,by rw [hx]; exact singleton_subset_iff.mpr hs⟩

open Classical in
def used (M s : Finset (Finset V)) := M.filter fun E => ∃ F, Entry M s E F

lemma used_iff (M s : Finset (Finset V)) (E : Finset V) :
    E ∈ used M s ↔ E ∈ M ∧ ∃ F, Entry M s E F := by
  classical
  simp [used]

lemma Near.enough (m : Near H M r) (hs : s ⊆ H) (hp : Packing s) :
    2*s.card ≤ (Support s ∩ Support M).card + (used M s).card + 2 := by
  classical
  let u := s.filter fun F => (F ∩ Support M).card ≤ 1
  have us : u ⊆ s := filter_subset _ _
  have ds : Disjoint (Support u) (Support (M \ used M s)) := by
    rw [Support,disjoint_biUnion_left]
    intro F hF
    obtain ⟨hf,hc⟩ := mem_filter.mp hF
    rw [Support,disjoint_biUnion_right]
    intro G hG
    obtain ⟨hg,off⟩ := mem_sdiff.mp hG
    rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hc) with hz|hz
    · have he := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz)
      exact he.mono_right (support_mem hg)
    · obtain ⟨E,he,hentry⟩ := entry_exists hf hz
      exact entry_out m.pack he hentry hg (by
        rintro rfl
        exact off ((used_iff M s _).mpr ⟨he,F,hentry⟩))
  have count := m.replace (us.trans hs) (hp.restrict us)
    (show used M s ⊆ M from filter_subset _ _) ds
  have e : (∑ _ ∈ s, 2 : ℕ) ≤ ∑ F ∈ s,
      ((F ∩ Support M).card + (if (F ∩ Support M).card ≤ 1 then 1 else 0)
      + if (F ∩ Support M).card = 0 then 1 else 0) := by
    apply sum_le_sum
    intro F _
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,← count_on hp,sum_const,
    smul_eq_mul] at e
  simp only [Nat.cast_id] at e
  have miss := m.missed hs hp
  unfold u at count
  omega

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {H M s t u : Finset (Finset V)}
  {E F G : Finset V} {r : ℕ}

open Classical in

def offer (s : Finset (Finset V)) (e : ↥M) : Finset V :=
  if h : ∃ F, Entry M s e.val F then h.choose else ∅

lemma offer_of {e : ↥M} (h : e.val ∈ used M s) : Entry M s e.val (offer s e) := by
  classical
  have hh := ((used_iff M s _).mp h).2
  rw [offer,dite_eq_left hh]
  exact hh.choose_spec

lemma offer_live {e : ↥M} (h : offer s e ≠ ∅) : Entry M s e.val (offer s e) := by
  apply offer_of
  rw [used_iff]
  refine ⟨e.property,?_⟩
  by_contra he
  simp [offer,he] at h

lemma offer_used {e : ↥M} : offer s e ≠ ∅ ↔ e.val ∈ used M s := by
  constructor
  · intro h
    exact (used_iff M s _).mpr ⟨e.property,_,offer_live h⟩
  · intro he
    obtain ⟨v,hv,_⟩ := entry_point (offer_of he)
    exact nonempty_iff_ne_empty.mp ⟨v,hv⟩

lemma offer_in (s : Finset (Finset V)) (e : ↥M) :
    offer s e = ∅ ∨ offer s e ∈ s :=
  or_iff_not_imp_left.mpr fun h => (offer_live h).1

lemma offer_unique (hm : Packing M) {e f : ↥M} (he : offer s e ≠ ∅)
    (eq : offer s e = offer s f) : e = f := by
  obtain ⟨v,hv,hx⟩ := entry_point (offer_live he)
  have hn : offer s f ≠ ∅ := eq ▸ he
  by_contra ne
  have h := entry_out hm f.property (offer_live hn) e.property (mt Subtype.ext ne)
  exact disjoint_left.mp h (eq ▸ hv) hx

lemma offer_single (hm : Packing M) (hs : Packing s) {v : V} {e f : ↥M}
    (he : v ∈ offer s e) (hf : v ∈ offer s f) : e = f := by
  have a := nonempty_iff_ne_empty.mp (show (offer s e).Nonempty from ⟨v,he⟩)
  have b := nonempty_iff_ne_empty.mp (show (offer s f).Nonempty from ⟨v,hf⟩)
  apply offer_unique hm a
  by_contra ne
  exact disjoint_left.mp (hs (offer_live a).1 (offer_live b).1 ne) he hf

lemma offer_total (M s : Finset (Finset V)) :
    (univ.filter (fun e : ↥M => offer s e ≠ ∅)).card = (used M s).card := by
  classical
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact offer_used.mp (mem_filter.mp he).2
  · intro i _ j _ e
    exact Subtype.ext e
  · intro E he
    let e : ↥M := ⟨E,((used_iff M s _).mp he).1⟩
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,offer_used.mpr he⟩,rfl⟩

def Clash (s t : Finset (Finset V)) (e : ↥M) :=
  offer s e ≠ ∅ ∧ offer t e ≠ ∅ ∧ Disjoint (offer s e) (offer t e)

open Classical in
def rivals (M s t : Finset (Finset V)) := univ.filter (fun e : ↥M => Clash s t e)

lemma rival_iff (e : ↥M) : e ∈ rivals M s t ↔ Clash s t e := by
  classical
  simp [rivals]

lemma rival_pair (hp : Packing M) (hs : s ⊆ H) (ht : t ⊆ H) {e : ↥M} (he : Clash s t e) :
    let u := ({offer s e,offer t e} : Finset (Finset V))
    u ⊆ H ∧ u.card = 2 ∧ Packing u ∧
    ∀ G ∈ M, G ≠ e.val → Disjoint (Support u) G := by
  have hne : offer s e ≠ offer t e := by
    intro eq
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he.1
    exact disjoint_left.mp he.2.2 hx (eq ▸ hx)
  have hf := offer_live he.1
  have hg := offer_live he.2.1
  refine ⟨insert_subset (hs hf.1) (singleton_subset_iff.mpr (ht hg.1)),
    card_eq_two.mpr ⟨_,_,hne,rfl⟩,?_,?_⟩
  · rw [insert_packing (by simp [hne])]
    exact ⟨by simp [Packing],by simpa [Support] using he.2.2⟩
  · intro G hG ne
    rw [show Support ({offer s e,offer t e} : Finset (Finset V)) =
      offer s e ∪ offer t e by simp [Support]]
    exact disjoint_union_left.mpr ⟨entry_out hp e.property hf hG ne,
      entry_out hp e.property hg hG ne⟩

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {H M s t u : Finset (Finset V)}
  {E F G : Finset V} {r : ℕ}

lemma offer_far (hm : Packing M) (hs : Packing s)
    {e f : ↥M} (ne : e ≠ f) : Disjoint (offer s e) (offer s f) :=
  disjoint_left.mpr fun _ hv hw => ne (offer_single hm hs hv hw)

lemma rival_meet (m : Near H M r) (a : Near H s r) (b : Near H t r)
    {e f : ↥M} (he : Clash s t e) (hf : Clash s t f) (ne : e ≠ f) :
    1 ≤ (offer s e ∩ offer t f).card + (offer s f ∩ offer t e).card := by
  by_contra hb
  have d₁ : Disjoint (offer s e) (offer t f) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have d₂ : Disjoint (offer t e) (offer s f) :=
    (disjoint_iff_inter_eq_empty.mpr
      (card_eq_zero.mp (by omega : (offer s f ∩ offer t e).card = 0))).symm
  let u : Finset (Finset V) := {offer s e,offer t e}
  let v : Finset (Finset V) := {offer s f,offer t f}
  have hdis : Disjoint (Support u) (Support v) := by
    rw [show Support u = offer s e ∪ offer t e by simp [Support,u],
      show Support v = offer s f ∪ offer t f by simp [Support,v],
      disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨offer_far m.pack a.pack ne,d₁⟩,d₂,offer_far m.pack b.pack ne⟩
  obtain ⟨hu,cu,pu,du⟩ := rival_pair m.pack a.sub b.sub he
  obtain ⟨hv,cv,pv,dv⟩ := rival_pair m.pack a.sub b.sub hf
  let z := ({e.val,f.val} : Finset (Finset V))
  have hz : z ⊆ M := insert_subset e.property (singleton_subset_iff.mpr f.property)
  have hs : Disjoint (Support (u ∪ v)) (Support (M \ z)) := by
    rw [support_union,show Support (M \ z) = (M \ z).biUnion id from rfl,
      disjoint_biUnion_right]
    intro G hG
    obtain ⟨hg,off⟩ := mem_sdiff.mp hG
    simp only [z,mem_insert,mem_singleton,not_or] at off
    exact disjoint_union_left.mpr ⟨du G hg off.1,dv G hg off.2⟩
  have use := m.replace (union_subset hu hv) (pu.join pv hdis) hz hs
  have hcard : z.card = 2 := card_eq_two.mpr ⟨_,_,mt Subtype.ext ne,rfl⟩
  rw [card_union_of_disjoint (m.large.apart hu hdis),cu,cv,hcard] at use
  omega

lemma offer_image (m : Packing M) (s : Finset (Finset V)) (B : Finset ↥M)
    (h : ∀ e ∈ B, offer s e ≠ ∅) :
    Set.InjOn (offer (M := M) s) (↑B : Set ↥M) ∧ B.image (offer s) ⊆ s := by
  refine ⟨fun e he _ _ eq => offer_unique m (h e he) eq,?_⟩
  intro F hf
  obtain ⟨e,he,rfl⟩ := mem_image.mp hf
  exact (offer_live (h e he)).1

lemma contact_sum (m : Near H M r) (a : Near H s r) (b : Near H t r)
    (B : Finset ↥M) (ha : ∀ e ∈ B, offer s e ≠ ∅) (hb : ∀ e ∈ B, offer t e ≠ ∅) :
    (∑ e ∈ B, ∑ f ∈ B, (offer s e ∩ offer t f).card) + r ≤
      (Support s ∩ Support t).card + B.card + 1 := by
  let S := B.image (offer s)
  let T := B.image (offer t)
  obtain ⟨inj,su⟩ := offer_image m.pack s B ha
  obtain ⟨inj',tu⟩ := offer_image m.pack t B hb
  have le (e : ↥M) : ∑ f ∈ B, (offer s e ∩ offer t f).card ≤
      (offer s e ∩ Support t).card := by
    calc
      _ = (Support T ∩ offer s e).card := by
        rw [count_on (b.pack.restrict tu),sum_image inj']
        exact sum_congr rfl fun i _ => by rw [inter_comm]
      _ ≤ _ := by
        rw [inter_comm]
        exact card_le_card (inter_subset_inter_left (support_mono tu))
  have work := sum_le_sum fun (e : ↥M) (_ : e ∈ B) => le e
  have full := count_on a.pack (Support t)
  rw [← sum_sdiff su,← count_on (a.pack.restrict sdiff_subset)] at full
  have extra := b.overlap (sdiff_subset.trans a.sub) (a.pack.restrict (sdiff_subset : s \ S ⊆ s))
  rw [card_sdiff_of_subset su,a.card,card_image_of_injOn inj] at extra
  rw [sum_image inj] at full
  unfold S at extra
  omega

lemma rival_count (m : Near H M r) (a : Near H s r) (b : Near H t r) :
    20*(rivals M s t).card + r ≤ (Support s ∩ Support t).card + 241 := by
  let B := rivals M s t
  let g (e f : ↥M) := (offer s e ∩ offer t f).card
  have cover (e f : ↥M) (he : e ∈ B) (hf : f ∈ B) :
      1 ≤ g e f + g f e + if f = e then 1 else 0 := by
    split
    · omega
    · next ne =>
      exact (rival_meet m a b ((rival_iff _).mp he) ((rival_iff _).mp hf)
        (Ne.symm ne)).trans (Nat.le_add_right _ _)
  have row (e) (he : e ∈ B) : B.card ≤
      (∑ f ∈ B, g e f) + (∑ f ∈ B, g f e) + 1 := by
    have l := sum_le_sum (s := B) fun f hf => cover e f he hf
    simpa [sum_add_distrib,he] using l
  have all := sum_le_sum (s := B) row
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_one] at all
  have sym : (∑ e ∈ B, ∑ f ∈ B, g f e) = ∑ e ∈ B, ∑ f ∈ B, g e f := sum_comm
  rw [sym] at all
  have pair : (∑ e ∈ B, ∑ f ∈ B, g e f) + r ≤ (Support s ∩ Support t).card + B.card+1 :=
    contact_sum m a b B (fun e h => ((rival_iff e).mp h).1)
      (fun e h => ((rival_iff e).mp h).2.1)
  change 20*B.card + r ≤ _
  have cost : 43*B.card ≤ B.card*B.card + 480 := by
    zify
    nlinarith [sq_nonneg (2*(B.card : ℤ) - 43)]
  omega

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {H M s t u : Finset (Finset V)}
  {E F G : Finset V} {r : ℕ}

lemma sum_meet (m : Near H M r) (s t : Finset (Finset V)) :
    (used M s).card + (used M t).card ≤
      r + (rivals M s t).card + ∑ e : ↥M, (offer s e ∩ offer t e).card := by
  classical
  have one (e : ↥M) :
      (if offer s e ≠ ∅ then 1 else 0) + (if offer t e ≠ ∅ then 1 else 0) ≤
        1 + (if Clash s t e then 1 else 0) + (offer s e ∩ offer t e).card := by
    by_cases hs : offer s e = ∅
    · split_ifs <;> first | contradiction | omega
    by_cases ht : offer t e = ∅
    · split_ifs <;> first | contradiction | omega
    by_cases h : Clash s t e
    · split_ifs <;> first | contradiction | omega
    have live : 0 < (offer s e ∩ offer t e).card := by
      by_contra hn
      exact h ⟨hs,ht,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
    split_ifs <;> first | contradiction | omega
  have sum := sum_le_sum (s := univ) fun e _ => one e
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,sum_boole,
    sum_const,card_univ,Fintype.card_coe,m.card,smul_eq_mul,mul_one] at sum
  simp only [Nat.cast_id,offer_total] at sum
  exact sum

lemma meet_inequality (m : Near H M r) (a : Near H s r) (b : Near H t r) :
    61*(r:ℝ) ≤ 20*((Support s ∩ Support M).card : ℝ) +
      20*((Support t ∩ Support M).card : ℝ) + ((Support s ∩ Support t).card : ℝ) +
      321 + 20*∑ e : ↥M, ((offer s e ∩ offer t e).card : ℝ) := by
  have hs := m.enough a.sub a.pack
  have ht := m.enough b.sub b.pack
  rw [a.card] at hs
  rw [b.card] at ht
  have h := rival_count m a b
  have e := sum_meet m s t
  have l : 61*r ≤ 20*(Support s ∩ Support M).card + 20*(Support t ∩ Support M).card +
      (Support s ∩ Support t).card + 321 + 20*∑ e : ↥M, (offer s e ∩ offer t e).card := by
    omega
  exact_mod_cast l

variable {I : Type} [Fintype I] [Nonempty I] [Fintype V]

lemma choose_reference (Q : I → Finset (Finset V)) (h : ∀ i, Near H (Q i) r) :
    ∃ M, Near H M r ∧
    61*(r:ℝ) ≤ 41*energy (freq (fun i => Support (Q i))) + 321 +
      20*∑ e : ↥M, energy (freq (fun i => offer (Q i) e)) := by
  let U (i : I) := Support (Q i)
  obtain ⟨k,hk⟩ := exists_small (fun i => av fun j => ((U i ∩ U j).card : ℝ))
  rw [freq_cross U] at hk
  let B (i) := ((U i ∩ U k).card : ℝ)
  have bound : av B ≤ energy (freq U) := by
    unfold B
    simpa only [inter_comm] using hk
  let W (e : ↥(Q k)) (i : I) := offer (Q i) e
  have aux (i) :
      61*(r:ℝ) ≤ 20*B i + 20*av B + av (fun j => ((U i ∩ U j).card : ℝ)) +
        321 + 20*av (fun j => ∑ e, ((W e i ∩ W e j).card : ℝ)) := by
    have eq := le_av fun j => meet_inequality (h k) (h i) (h j)
    rw [av_add,av_add,av_add,av_add,av_const,av_mul,av_const,av_mul] at eq
    exact eq
  have g := le_av aux
  rw [av_add,av_add,av_add,av_add,av_mul,av_const,av_const,av_mul,
    freq_cross U,freq_cross_sum W] at g
  refine ⟨Q k,h k,?_⟩
  change _ ≤ 41*energy (freq U) + 321 + 20*∑ e, energy (freq (W e))
  linarith

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {H M s t : Finset (Finset V)} {r : ℕ} {a : ℝ}

def waste (a : ℝ) := 1+(a+1.5)^2/2

lemma rival_cost (a : ℝ) (m : Near H M r) (h : Near H s r) (b : Near H t r) :
    a*(rivals M s t).card + r ≤ ((Support s ∩ Support t).card : ℝ) + waste a := by
  let B := rivals M s t
  let g (e f : ↥M) := (offer s e ∩ offer t f).card
  have cover (e f : ↥M) (he : e ∈ B) (hf : f ∈ B) :
      1 ≤ g e f + g f e + if f = e then 1 else 0 := by
    split
    · omega
    · next ne =>
      exact (rival_meet m h b ((rival_iff _).mp he) ((rival_iff _).mp hf)
        (Ne.symm ne)).trans (Nat.le_add_right _ _)
  have row (e) (he : e ∈ B) : B.card ≤
      (∑ f ∈ B, g e f) + (∑ f ∈ B, g f e) + 1 := by
    have l := sum_le_sum (s := B) fun f hf => cover e f he hf
    simpa [sum_add_distrib,he] using l
  have all := sum_le_sum (s := B) row
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_one] at all
  have sym : (∑ e ∈ B, ∑ f ∈ B, g f e) = ∑ e ∈ B, ∑ f ∈ B, g e f := sum_comm
  rw [sym] at all
  have pair : (∑ e ∈ B, ∑ f ∈ B, g e f) + r ≤ (Support s ∩ Support t).card + B.card+1 :=
    contact_sum m h b B (fun e h => ((rival_iff e).mp h).1)
      (fun e h => ((rival_iff e).mp h).2.1)
  have cnt : B.card * B.card + 2*r ≤ 2*(Support s ∩ Support t).card + 3*B.card + 2 := by
    omega
  have co : (B.card:ℝ)*B.card + 2*r ≤ 2*(Support s ∩ Support t).card + 3*B.card + 2 := by
    exact_mod_cast cnt
  change a*B.card + r ≤ _
  unfold waste
  linarith only [co,sq_nonneg ((B.card:ℝ)-(a+1.5))]

lemma meet_cost (ha : 0 ≤ a) (m : Near H M r) (h : Near H s r) (b : Near H t r) :
    (3*a+1)*(r:ℝ) ≤ a*((Support s ∩ Support M).card : ℝ) +
      a*((Support t ∩ Support M).card : ℝ) + ((Support s ∩ Support t).card : ℝ) +
      (4*a+waste a) + a*∑ e : ↥M, ((offer s e ∩ offer t e).card : ℝ) := by
  have hs := m.enough h.sub h.pack
  have ht := m.enough b.sub b.pack
  rw [h.card] at hs
  rw [b.card] at ht
  have e := sum_meet m s t
  have l : 3*r ≤ (Support s ∩ Support M).card + (Support t ∩ Support M).card +
      (rivals M s t).card + 4 + ∑ e : ↥M, (offer s e ∩ offer t e).card := by omega
  have k : 3*(r:ℝ) ≤ (Support s ∩ Support M).card + (Support t ∩ Support M).card +
      (rivals M s t).card + 4 + ∑ e : ↥M, ((offer s e ∩ offer t e).card : ℝ) := by
    exact_mod_cast l
  linarith only [mul_le_mul_of_nonneg_left k ha, rival_cost a m h b]

variable {I : Type} [Fintype I] [Nonempty I] [Fintype V]

lemma cost_reference (ha : 0 ≤ a) (Q : I → Finset (Finset V)) (h : ∀ i, Near H (Q i) r) :
    ∃ M, Near H M r ∧
    (3*a+1)*(r:ℝ) ≤ (2*a+1)*energy (freq (fun i => Support (Q i))) + (4*a+waste a) +
      a*∑ e : ↥M, energy (freq (fun i => offer (Q i) e)) := by
  let U (i : I) := Support (Q i)
  obtain ⟨k,hk⟩ := exists_small (fun i => av fun j => ((U i ∩ U j).card : ℝ))
  rw [freq_cross U] at hk
  let B (i) := ((U i ∩ U k).card : ℝ)
  have bound : av B ≤ energy (freq U) := by
    unfold B
    simpa only [inter_comm] using hk
  let W (e : ↥(Q k)) (i : I) := offer (Q i) e
  have aux (i) :
      (3*a+1)*(r:ℝ) ≤ a*B i + a*av B + av (fun j => ((U i ∩ U j).card : ℝ)) +
        (4*a+waste a) + a*av (fun j => ∑ e, ((W e i ∩ W e j).card : ℝ)) := by
    have eq := le_av fun j => meet_cost ha (h k) (h i) (h j)
    rw [av_add,av_add,av_add,av_add,av_const,av_mul,av_const,av_mul] at eq
    exact eq
  have g := le_av aux
  rw [av_add,av_add,av_add,av_add,av_mul,av_const,av_const,av_mul,
    freq_cross U,freq_cross_sum W] at g
  refine ⟨Q k,h k,?_⟩
  change _ ≤ (2*a+1)*energy (freq U) + (4*a+waste a) + a*∑ e, energy (freq (W e))
  linarith only [g, mul_le_mul_of_nonneg_left bound ha]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real
variable {V : Type} [DecidableEq V] [Fintype V]

lemma av_cos (w : V → ℝ) (s : Finset V) :
    av (fun S => cos (∑ v ∈ s, w v * spin v S)) = ∏ v ∈ s, cos (w v) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    let u (S : Finset V) := ∑ i ∈ s, w i * spin i S
    have same (S : Finset V) : u (turn v S) = u S :=
      sum_congr rfl fun i hi => by
        rw [spin_turn' (show i ≠ v by rintro rfl; contradiction)]
    let f (S : Finset V) := cos (w v * spin v S + u S)
    have e (S : Finset V) : both v f S = cos (w v) * cos (u S) := by
      unfold both f
      rw [same,spin_turn,mul_neg,cos_add,cos_add,cos_neg,sin_neg]
      have eq : cos (w v * spin v S) = cos (w v) := by
        unfold spin
        split <;> simp
      rw [eq]
      ring
    simp only [sum_insert hv,prod_insert hv]
    change av f = _
    rw [← av_both v f,av_congr e,av_mul]
    exact congrArg (fun y => cos (w v) * y) ih

lemma cosine_quad (x : ℝ) : 1 + cos (π*x) ≤ 5*(|x|-1)^2 := by
  let y := π*(|x|-1)/2
  have e : cos (2*y) = -cos (π*x) := by
    rw [show 2*y = π*|x| - π by unfold y; ring,cos_sub_pi]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,cos_neg]
  have r := sin_sq_eq_half_sub y
  rw [e] at r
  have b : sin y ^ 2 ≤ y ^ 2 := sq_le_sq.mpr abs_sin_le_abs
  have hpi : π^2 ≤ 10 := by nlinarith [pi_lt_d2,pi_pos]
  have u := mul_le_mul_of_nonneg_right hpi (sq_nonneg (|x|-1))
  unfold y at b
  linarith

lemma gap_small_coeff (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (small : ∀ v, w v ≤ 1/2) :
    1/5 ≤ gap w := by
  have nonneg : 0 ≤ av (fun S => cos (π * form w S)) := by
    simp only [form,mul_sum,← mul_assoc]
    rw [av_cos (fun v => π*w v)]
    apply prod_nonneg
    intro v _
    exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos,hw v],by nlinarith [pi_pos,small v]⟩
  have h := av_mono (fun S => cosine_quad (form w S))
  rw [av_add,av_const,av_mul] at h
  unfold gap
  linarith

lemma two_gaps (x a : ℝ) (ha : 1/2 ≤ a) :
    2*(1-a)^2 ≤ (|x+a|-1)^2 + (|x-a|-1)^2 := by
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> nlinarith [sq_nonneg x,sq_nonneg (x+1),sq_nonneg (x-1)]

lemma gap_large_coeff (w : V → ℝ) {v : V} (h : 1/2 ≤ w v) :
    (1-w v)^2 ≤ gap w := by
  unfold gap
  rw [← av_both v]
  apply le_av
  intro S
  unfold both
  dsimp only
  rw [form_turn]
  have a := two_gaps (form w S - w v) (w v) h
  have b := two_gaps (form w S + w v) (w v) h
  rw [sub_add_cancel,show form w S - w v - w v = form w S - 2*w v by ring] at a
  rw [add_sub_cancel_right,show form w S + w v + w v = form w S + 2*w v by ring] at b
  unfold spin
  split
  · rw [mul_one]
    linarith
  · rw [mul_neg_one,mul_neg,sub_neg_eq_add]
    linarith

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real

lemma cos_lines_nn {x : ℝ} (hx : 0 ≤ x) : π*(1/4-x^2) ≤ cos (π*x) := by
  let f (y : ℝ) := cos (π*y) - π*(1/4-y^2)
  have hd (y : ℝ) : HasDerivAt f (π*(2*y-sin (π*y))) y := by
    have h := ((hasDerivAt_id' y).const_mul π).cos.sub
      ((((hasDerivAt_id' y).pow 2).const_sub (1/4)).const_mul π)
    convert h using 1
    norm_num
    ring
  have he : f (1/2) = 0 := by
    unfold f
    rw [show π*(1/2)=π/2 by ring,cos_pi_div_two]
    ring
  have h₀ : f (1/2) ≤ f x := by
    rcases le_total x (1/2) with h|h
    · have ha : AntitoneOn f (Set.Icc 0 (1/2)) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (fun y _ => (hd y).continuousAt.continuousWithinAt)
          (fun y _ => (hd y).hasDerivWithinAt)
        intro y hy
        obtain ⟨h₁,h₂⟩ := Set.mem_Icc.mp (interior_subset hy)
        have a := mul_le_sin (show 0 ≤ π*y by positivity) (by nlinarith [pi_pos])
        rw [show 2/π * (π*y) = 2*y by field_simp] at a
        exact mul_nonpos_of_nonneg_of_nonpos pi_pos.le (sub_nonpos.mpr a)
      exact ha ⟨hx,h⟩ ⟨by norm_num,le_rfl⟩ h
    · have ha : MonotoneOn f (Set.Ici (1/2)) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
          (fun y _ => (hd y).continuousAt.continuousWithinAt)
          (fun y _ => (hd y).hasDerivWithinAt)
        intro y hy
        have h₁ := Set.mem_Ici.mp (interior_subset hy)
        exact mul_nonneg pi_pos.le (sub_nonneg.mpr (by linarith [sin_le_one (π*y)]))
      exact ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  rw [he] at h₀
  exact sub_nonneg.mp h₀

lemma cos_lines (x : ℝ) : π*(1/4-(|x|-1)^2) ≤ -cos (π*x) := by
  have h := cos_lines_nn (abs_nonneg (|x|-1))
  have ca (y : ℝ) : cos (π*|y|) = cos (π*y) := by
    rcases le_total 0 y with e|e
    · rw [abs_of_nonneg e]
    · rw [abs_of_nonpos e,mul_neg,cos_neg]
  rwa [sq_abs,ca,show π*(|x|-1) = π*|x|-π by ring,cos_sub_pi,ca] at h

variable {V : Type} [DecidableEq V] [Fintype V]

lemma quarter_small (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (small : ∀ v, w v ≤ 1/2) :
    1/4 ≤ gap w := by
  have nonneg : 0 ≤ av (fun S => cos (π * form w S)) := by
    simp only [form,mul_sum,← mul_assoc]
    rw [av_cos (fun v => π*w v)]
    apply prod_nonneg
    intro v _
    exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos,hw v],by nlinarith [pi_pos,small v]⟩
  have h := av_mono (fun S => cos_lines (form w S))
  simp only [av_mul,av_sub,av_const,← neg_one_mul (cos _)] at h
  apply le_of_mul_le_mul_left _ pi_pos
  unfold gap
  linarith

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {K V : Type} [Field K] [DecidableEq V]
    {H : Finset (Finset V)} {T : Finset V}

def pin (T : Finset V) (v : V) (H : Finset (Finset V)) :=
  H.filter fun E => E ∩ T = {v}

def pinned (T : Finset V) (H : Finset (Finset V)) :=
  H.filter fun E => ∃ v ∈ T, E ∩ T = {v}

lemma pinned_large (h : Large H) (T : Finset V) : Large (pinned T H) :=
  fun E he => h E (mem_filter.mp he).1

lemma pin_factor (h : Large H) (z : Finset V → K) (T : Finset V) (v : V) :
    ∃ b : operators K V, read ∅ b = 0 ∧
      menu z (pin T v H) = atom {v} * b := by
  refine ⟨∑ E ∈ pin T v H, z E • atom (E.erase v),?_,?_⟩
  · rw [map_sum]
    refine sum_eq_zero fun E he => ?_
    have ne : (∅ : Finset V) ≠ E.erase v := by
      have hh := h E (mem_filter.mp he).1
      have hv : v ∈ E := (mem_inter.mp (show v ∈ E ∩ T by
        rw [(mem_filter.mp he).2]; simp)).1
      intro eq
      have hc := card_erase_of_mem hv
      rw [← eq,card_empty] at hc
      omega
    simp [read_atom,ne]
  · rw [mul_sum]
    apply sum_congr rfl
    intro E he
    have hv : v ∈ E := (mem_inter.mp (show v ∈ E ∩ T by
      rw [(mem_filter.mp he).2]; simp)).1
    rw [mul_smul_comm,atom_mul,ite_eq_left (by simp),singleton_union,insert_erase hv]

lemma pin_menu (z : Finset V → K) (T : Finset V) (H : Finset (Finset V)) :
    menu z (pinned T H) = ∑ v ∈ T, menu z (pin T v H) := by
  unfold menu pinned pin
  simp only [sum_filter]
  rw [sum_comm (s := T)]
  apply sum_congr rfl
  intro E _
  split
  · next he =>
    obtain ⟨v,hv,eq⟩ := he
    rw [sum_eq_single_of_mem v hv]
    · simp [eq]
    · intro u _ ne
      have : E ∩ T ≠ {u} := by simp [eq,Ne.symm ne]
      simp [this]
  · next he =>
    symm
    exact sum_eq_zero fun v hv => ite_eq_right fun eq => he ⟨v,hv,eq⟩

variable [Fintype V] [CharP K 2]

lemma pin_gamma (h : Large H) (z : Finset V → K) (T : Finset V) :
    gamma (menu z (pinned T H)) T.card =
      ∏ v ∈ T, menu z (pin T v H) := by
  have eq (v : V) : series (menu z (pin T v H)) = factor (menu z (pin T v H)) := by
    obtain ⟨b,hb,he⟩ := pin_factor h z T v
    rw [he]
    exact series_product (by simp [read_atom]) hb
  unfold gamma
  rw [pin_menu,series_sum,prod_congr rfl (fun v _ => eq v),series_coeff]
  have all : T.powersetCard T.card = {T} := by
    ext S
    rw [mem_powersetCard,mem_singleton]
    exact ⟨fun h => eq_of_subset_of_card_le h.1 h.2.ge,fun e => by simp [e]⟩
  rw [all,sum_singleton]

lemma pin_volume (h : Large H) (z : Finset V → K) (T : Finset V) :
    4^T.card * vol (gamma (menu z (pinned T H)) T.card) ≤ 2^Fintype.card V := by
  rw [pin_gamma h]
  suffices ∀ s : Finset V,
      4^s.card * vol (∏ v ∈ s, menu z (pin T v H)) ≤ 2^Fintype.card V from this T
  intro s
  induction s using Finset.induction_on with
  | empty => simp [vol_one]
  | @insert v s hv ih =>
    let q := ∏ w ∈ s, menu z (pin T w H)
    obtain ⟨b,hb,he⟩ := pin_factor h z T v
    have ha := vol_step (atom {v}) (b*q) (atom_sq (by simp))
    have hc := vol_step b q (positive_sq b hb)
    rw [card_insert_of_notMem hv,pow_succ,prod_insert hv,he,mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left _ (show 4 * vol (atom {v} * (b*q)) ≤ vol q by omega)).trans ih

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ} {s : Finset (Finset V)} {T : Finset V}

def Fits (s : Finset (Finset V)) (T : Finset V) : Prop :=
  ∀ v ∈ T, ∃ E ∈ s, E ∩ T = {v}

lemma Fits.pick (h : Fits s T) :
    ∃ u ⊆ s, u.card = T.card ∧ ∀ E ∈ u, ∃ v ∈ T, E ∩ T = {v} := by
  choose! f hf he using h
  have inj : Set.InjOn f (↑T) := by
    intro v hv w hw eq
    have hz := (he v hv).symm.trans ((congrArg (· ∩ T) eq).trans (he w hw))
    simpa using hz
  refine ⟨T.image f,?_,card_image_of_injOn inj,?_⟩
  · intro E hE
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hE
    exact hf v hv
  · intro E hE
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hE
    exact ⟨v,hv,he v hv⟩

lemma Rows.keep (R : Rows H r I) (i : I) (h : Fits (R.co i) T) :
    ∃ s ⊆ H, s.card = r-T.card ∧ Packing s ∧ Disjoint (Support s) (R.a i ∪ R.b i) ∧
      Can (pinned T H) T.card (R.a i ∪ R.b i ∪ Support s) := by
  obtain ⟨u,hu,hc,he⟩ := h.pick
  have d : R.co i \ u ⊆ R.co i := sdiff_subset
  refine ⟨_,d.trans (R.sub i),by rw [card_sdiff_of_subset hu,R.count,hc],
    (R.pack i).restrict d,(R.free i).mono_left (support_mono d),
    u,fun E hf => mem_filter.mpr ⟨R.sub i (hu hf),he E hf⟩,hc,(R.pack i).restrict hu,?_⟩
  exact disjoint_union_right.mpr ⟨(R.free i).mono_left (support_mono hu),
    (R.pack i).split hu d disjoint_sdiff⟩

variable [Fintype I] [Fintype V]

theorem Rows.layers (R : Rows H r I) (ht : T.card ≤ r)
    (h : ∀ i, Fits (R.co i) T) :
    ∃ c, 4^T.card*c ≤ 2^Fintype.card V ∧
      Nonempty (Layers V (Fintype.card I * (r-T.card).choose ((r-T.card)/2)) c) := by
  classical
  choose s hs he hp hd hc using fun i => R.keep i (h i)
  let m := (r-T.card)/2
  let J := (i : I) × ↥((s i).powersetCard m)
  let L (p : J) := R.a p.1 ∪ Support p.2.val
  let U (p : J) := R.b p.1 ∪ Support (s p.1 \ p.2.val)
  have card : Fintype.card J = Fintype.card I * (r-T.card).choose m := by
    unfold J
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe,card_powersetCard,he,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  let g := gamma (menu label (pinned T H)) T.card
  have eq (p q : J) :
      g * atom (L p) * atom (U q) ≠ 0 ↔ p = q := by
    unfold g
    rw [gamma_cross (pinned_large R.large T) (markers (Finset V))]
    obtain ⟨i,t⟩ := p
    obtain ⟨j,u⟩ := q
    obtain ⟨ht',ct⟩ := mem_powersetCard.mp t.property
    obtain ⟨hu,cu⟩ := mem_powersetCard.mp u.property
    change Disjoint (R.a i ∪ Support t.val) (R.b j ∪ Support (s j \ u.val)) ∧
      Can (pinned T H) T.card (R.a i ∪ Support t.val ∪ (R.b j ∪ Support (s j \ u.val))) ↔
        (⟨i,t⟩ : J) = ⟨j,u⟩
    constructor
    · rintro ⟨dis,can⟩
      have e : i = j := by
        by_contra ne
        have d : s j \ u.val ⊆ s j := sdiff_subset
        have join := splice R.large (ht'.trans (hs i)) (d.trans (hs j)) ((hp i).restrict ht')
          ((hp j).restrict d) ((disjoint_union_right.mp (hd i)).1.mono_left (support_mono ht'))
          ((disjoint_union_right.mp (hd j)).2.mono_left (support_mono d)) dis
          (can.more (filter_subset _ _))
        have size : T.card + (t.val.card + (s j \ u.val).card) = r := by
          rw [ct,card_sdiff_of_subset hu,cu,he]
          unfold m
          omega
        rw [size] at join
        exact R.cross i j ne join.1 join.2
      subst j
      have dis' := (disjoint_union_right.mp (disjoint_union_left.mp dis).2).2
      have apart := R.large.apart (ht'.trans (hs i)) dis'
      have sub : t.val ⊆ u.val := by
        intro E hE
        exact by_contra fun ne => disjoint_left.mp apart hE (mem_sdiff.mpr ⟨ht' hE,ne⟩)
      have eq : t = u := Subtype.ext (eq_of_subset_of_card_le sub (by rw [ct,cu]))
      subst u
      rfl
    · intro e
      cases e
      exact keep_cuts (hp i) (hd i) (R.apart i) ht' (hc i)
  rw [← card]
  exact ⟨_,pin_volume R.large label T,hit_space g (fun i => atom (L i)) (fun i => atom (U i))
    (fun i => (eq i i).mpr rfl)
    (fun i j hn => not_ne_iff.mp (mt (eq i j).mp hn))⟩

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ} {J : Type} [Fintype I] [Fintype J] [Fintype V]

lemma select_high [Nonempty V] (w : J → V → ℝ) (hw : ∀ e v, 0 ≤ w e v)
    (bound : ∀ v, ∑ e, w e v ≤ 1) :
    ∃ L : Finset J, ∃ p : J → V, Set.InjOn p ↑L ∧
      0.2 * Fintype.card J - ∑ e, gap (w e) ≤ ∑ e ∈ L, (w e (p e)-0.55) := by
  classical
  choose p _ hp using fun e => univ.exists_max_image (w e) univ_nonempty
  let L := univ.filter (fun e => 1/2 < w e (p e))
  have ge (e) (he : e ∈ L) : 1/2 < w e (p e) := (mem_filter.mp he).2
  refine ⟨L,p,?_,?_⟩
  · intro e he d hd eq
    by_contra ne
    have hle : (∑ j ∈ ({e,d} : Finset J), w j (p d)) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw _ _)).trans (bound _)
    rw [sum_pair ne] at hle
    have h1 := ge e he
    rw [eq] at h1
    linarith [ge d hd]
  · have one (e) : 0.2 - gap (w e) ≤ if 1/2 < w e (p e) then w e (p e) - 0.55 else 0 := by
      split
      · next h => nlinarith [gap_large_coeff (w e) h.le, sq_nonneg (w e (p e)-0.5)]
      · next h =>
        have s (v) : w e v ≤ 1/2 := (hp e v (mem_univ _)).trans (not_lt.mp h)
        linarith [gap_small_coeff (w e) (hw e) s]
    have he := sum_le_sum (s := univ) fun e _ => one e
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card J : ℝ)] at he
    unfold L
    rwa [sum_filter]

omit [Fintype V] in
lemma Fits.mono {s : Finset (Finset V)} {S T : Finset V}
    (h : Fits s T) (sub : S ⊆ T) : Fits s S := by
  intro v hv
  obtain ⟨E,he,eq⟩ := h v (sub hv)
  refine ⟨E,he,?_⟩
  ext x
  have hx := Finset.ext_iff.mp eq x
  simp only [mem_inter,mem_singleton] at hx ⊢
  exact ⟨fun hm => hx.mp ⟨hm.1,sub hm.2⟩,by rintro rfl; exact ⟨(hx.mpr rfl).1,hv⟩⟩

omit [Fintype V] [Fintype J] [Fintype I] in
lemma pick_fits (R : Rows H r I) (W : J → I → Finset V)
    (ha : ∀ e i, W e i = ∅ ∨ W e i ∈ R.co i)
    (hu : ∀ i v e d, v ∈ W e i → v ∈ W d i → e = d)
    (p : J → V) (L : Finset J) (i : I) :
    Fits (R.co i) ((L.filter fun e => p e ∈ W e i).image p) := by
  intro v hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp hv
  have hm := (mem_filter.mp he).2
  have em := (ha e i).resolve_left fun e0 => by rw [e0] at hm; exact notMem_empty _ hm
  refine ⟨W e i,em,?_⟩
  ext x
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨h,hs⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    rw [hu _ _ _ _ (mem_filter.mp hd).2 h]
  · rintro rfl
    exact ⟨hm,mem_image_of_mem _ he⟩

variable [Nonempty I] [Nonempty V]

lemma many_fits (R : Rows H r I) (W : J → I → Finset V)
    (ha : ∀ e i, W e i = ∅ ∨ W e i ∈ R.co i)
    (hu : ∀ i v e d, v ∈ W e i → v ∈ W d i → e = d) :
    ∃ P : Finset V, ∃ Y : I → Finset V,
      P.card ≤ Fintype.card J ∧ (∀ i, Y i ⊆ P) ∧ (∀ i, Fits (R.co i) (Y i)) ∧
      0.55*(P.card:ℝ) + 0.2*Fintype.card J - (∑ e, gap (freq (W e))) ≤ av (fun i => ((Y i).card : ℝ)) := by
  classical
  have sub (i : I) e : W e i ⊆ Support (R.co i) := by
    rcases ha e i with he|he
    · simp [he]
    · exact support_mem he
  have tot (v) := (freq_sum W _ hu sub v).trans (freq_le _ _)
  obtain ⟨L,p,hp,hb⟩ := select_high (fun e => freq (W e)) (fun _ _ => freq_ge _ _) tot
  let X (i) := L.filter fun e => p e ∈ W e i
  refine ⟨L.image p,fun i => (X i).image p,card_image_le.trans (card_le_univ _),
    fun i => image_mono p (filter_subset _ _),pick_fits R W ha hu p L,?_⟩
  have c (i) : (((X i).image p).card : ℝ) = ∑ e ∈ L, inc (W e i) (p e) := by
    rw [card_image_of_injOn (hp.mono (show (↑(X i) : Set J) ⊆ ↑L from filter_subset _ _))]
    simp [X,inc]
  simp only [c,av_sum]
  rw [card_image_of_injOn hp]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hb
  change _ ≤ ∑ e ∈ L, freq (W e) (p e)
  linarith

end
end PartitionCuts.Square.Hits
end
