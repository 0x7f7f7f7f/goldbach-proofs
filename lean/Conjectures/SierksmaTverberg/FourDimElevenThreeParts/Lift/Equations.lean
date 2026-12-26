import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Base.Recovery
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Eight.Core

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

abbrev Index := Fin 7
abbrev Color := Index → K
abbrev View (n : ℕ) := Fin n → Color

inductive Query where
  | empty
  | single (i : Index)
  | triple (i j k : Index) (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : j ≠ k)

def Query.value : Query → Color → K
  | .empty, _ => 0
  | .single i, q => -q i
  | .triple i j k _ _ _, q => q i + q j + q k

lemma Query.linear (u : Query) (q : Color) (d : K) :
    u.value (fun i => d * q i) = d * u.value q := by
  cases u <;> simp [value,mul_add]

def cost (u : Query) (q : Color) (b : K) : ℤ := realPart (u.value q + b)

def Query.labels (e : Pairing Nine.B Nine.X) (r : Index ≃ Nine.B) : Query → Finset Nine.X
  | .empty => ∅
  | .single i => {e.fst,e.snd,e.rest (r i)}
  | .triple i j k _ _ _ => {e.rest (r i),e.rest (r j),e.rest (r k)}

lemma Query.size (e : Pairing Nine.B Nine.X) (r : Index ≃ Nine.B) (u : Query) :
    (u.labels e r).card = 0 ∨ (u.labels e r).card = 3 := by
  cases u with
  | empty => exact Or.inl rfl
  | single i =>
    right
    simp [labels,e.ne,e.outFst,e.outSnd]
  | triple i j k h₁ h₂ h₃ =>
    right
    simp [labels,e.inj.ne (r.injective.ne h₁),e.inj.ne (r.injective.ne h₂),
      e.inj.ne (r.injective.ne h₃)]

lemma part_mul {a : K} (ha : a ≠ 0) (u : K) :
    realPart (a*u) = realPart u := by simp [realPart,ha]

lemma cost_mul (u : Query) (q : Color) (b : K) {a : K} (ha : a ≠ 0) :
    cost u (fun i => a * q i) (a*b) = cost u q b := by
  rw [cost,cost,Query.linear,← mul_add,part_mul ha]

lemma chart_value {e : Pairing Nine.B Nine.X} {r : Index ≃ Nine.B} {q : Color}
    {w : Nine.X → K} {a b d : K} (ha : a ≠ 0) (hq : ∑ i, q i = 0)
    (hf : w e.fst = 0) (hs : w e.snd = -d)
    (hr : ∀ i, w (e.rest (r i)) = d + a*(q i+b)) (u : Query) :
    realPart (test (u.labels e r) w) = cost u q b := by
  have ht : total w = a*b := by
    unfold total
    rw [e.sum,hf,hs,← Equiv.sum_comp r (fun i => w (e.rest i))]
    simp only [hr,sum_add_distrib,← Finset.mul_sum,hq,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    have h7 : ((7 : ℕ) : K) = 1 := by decide
    rw [h7]
    ring
  cases u with
  | empty =>
    simp [Query.labels,test,ht,cost,Query.value,part_mul ha]
  | single i =>
    have hx : total w + ∑ p ∈ ({e.fst,e.snd,e.rest (r i)} : Finset Nine.X), w p =
        (-a) * (-q i + b) := by
      simp only [ht,sum_insert (show e.fst ∉ ({e.snd,e.rest (r i)} : Finset Nine.X)
        by simp [e.ne,e.outFst]),sum_pair (e.outSnd _),hf,hs,hr]
      have h3 : (3:K) = 0 := by decide
      linear_combination a * b * h3
    rw [Query.labels,test,hx,part_mul (neg_ne_zero.mpr ha)]
    rfl
  | triple i j k h₁ h₂ h₃ =>
    have h1 := e.inj.ne (r.injective.ne h₁)
    have h2 := e.inj.ne (r.injective.ne h₂)
    have h3 := e.inj.ne (r.injective.ne h₃)
    have hx : total w + ∑ p ∈ ({e.rest (r i),e.rest (r j),e.rest (r k)} : Finset Nine.X), w p =
        a * (q i + q j + q k + b) := by
      simp only [ht,sum_insert (show e.rest (r i) ∉
        ({e.rest (r j),e.rest (r k)} : Finset Nine.X) by simp [h1,h2]),sum_pair h3,hr]
      have hchar : (3:K) = 0 := by decide
      linear_combination (d + a * b) * hchar
    rw [Query.labels,test,hx,part_mul ha]
    rfl

variable {m n : ℕ}

structure Extension (x : View m) (y : View n)
    (s : Fin m → ℤ) (t : Fin n → ℤ) (u : Fin m → K) (v : Fin n → K) : Prop where
  left : ∀ j, s j = 1 ∨ s j = -1
  right : ∀ j, t j = 1 ∨ t j = -1
  centers : ∀ j, ∑ i, y j i = 0
  pairs : ∀ i k, i ≠ k → (∑ j, s j * realPart (x j i + x j k)) =
    2 * ∑ j, t j * realPart (y j i + y j k)
  distance : ∀ i k, i ≠ k → m ≤ gap x i k + gap y i k
  tests : ∀ a : Query, (∑ j, s j * cost a (x j) (u j)) +
    ∑ j, t j * cost a (y j) (v j) = 0

def possible (x : View m) (n : ℕ) : Prop :=
  ∃ y : View n, ∃ s t u v, Extension x y s t u v

def decode (m h : ℕ) : View m := fun j i => Zhex m h i j

end ElevenGeom.Recovery.Seven
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {C : Type} [Fintype C] {m n : ℕ}
    {s : C → ℤ} {v : C → Nine.X → K}

abbrev Pair := Pairing Nine.B Nine.X

def live (e : Pair) (s : C → ℤ) (v : C → Nine.X → K)
    (f : Fin m ≃ ↥(e.active v)) (r : Index ≃ Nine.B) : View m :=
  fun j i => ElevenGeom.normalize (e.coeff s v) (e.column v) (f j) (r i)

def rest (e : Pair) (v : C → Nine.X → K) (g : Fin n ≃ ↥(quiet e v))
    (r : Index ≃ Nine.B) : View n :=
  fun j i => recenter e v (g j).val (r i)

lemma quiet_card (e : Pair) (f : Fin m ≃ ↥(e.active v))
    (hn : Fintype.card C = m+n) : Fintype.card ↥(quiet e v) = n := by
  have hm : (e.active v).card = m := by simpa using Fintype.card_congr f.symm
  have he := card_filter_add_card_filter_not (s := univ) (fun j => v j e.fst ≠ v j e.snd)
  rw [card_univ] at he
  change (e.active v).card + (quiet e v).card = _ at he
  rw [Fintype.card_coe]
  omega

lemma gap_exact (e : Pair) (hu : ∀ j, s j = 1 ∨ s j = -1)
    (f : Fin m ≃ ↥(e.active v)) (g : Fin n ≃ ↥(quiet e v)) (r : Index ≃ Nine.B)
    (i k : Index) :
    gap v (e.rest (r i)) (e.rest (r k)) =
      gap (live e s v f r) i k + gap (rest e v g r) i k := by
  rw [gap_sum,← split e v,← sum_coe_sort (e.active v),← sum_coe_sort (quiet e v),
    ← Equiv.sum_comp f,← Equiv.sum_comp g,gap_sum,gap_sum]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j _ => ?_
    simp [live,ElevenGeom.normalize,normalize_nz (e.units s v hu),Pairing.column]
  refine sum_congr rfl fun j _ => ?_
  simp [rest,recenter]

lemma extension (e : Pair) (hu : ∀ j, s j = 1 ∨ s j = -1) (hf : FourierLaw realPart s v)
    (hn : Nearest e v) (f : Fin m ≃ ↥(e.active v)) (g : Fin n ≃ ↥(quiet e v))
    (r : Index ≃ Nine.B) :
    ∃ a b, Extension (live e s v f r) (rest e v g r)
      (fun j => s (f j).val) (fun j => s (g j).val) a b := by
  choose a ha using fun j => chart_active e hu (f j)
  choose b hb using fun j => chart_quiet e v (g j)
  have hx (j : Fin m) : ∑ i, live e s v f r j i = 0 := by
    exact (Equiv.sum_comp r (ElevenGeom.normalize (e.coeff s v) (e.column v) (f j))).trans (normalize_column _ _ _)
  have hy (j : Fin n) : ∑ i, rest e v g r j i = 0 := by
    exact (Equiv.sum_comp r (recenter e v (g j).val)).trans (recenter_zero _ _ _)
  refine ⟨a,b,fun j => hu _,fun j => hu _,hy,?_,?_,?_⟩
  · intro i k hik
    have he := matching e hu hf (r i) (r k) (r.injective.ne hik)
    dsimp only at he
    rw [← Equiv.sum_comp f,← Equiv.sum_comp g] at he
    exact he.symm
  · intro i k hik
    have hm : (e.active v).card = m := by simpa using Fintype.card_congr f.symm
    rw [← gap_exact e hu,← hm]
    exact hn _ _ (e.inj.ne (r.injective.ne hik))
  intro q
  have h := chart_tests e hf (q.labels e r) (q.size e r)
  rw [← split e v,← sum_coe_sort (e.active v),← sum_coe_sort (quiet e v),
    ← Equiv.sum_comp f,← Equiv.sum_comp g] at h
  refine Eq.trans ?_ h
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j _ => ?_
    have hj := chart_snd e v (f j).val
    rw [ite_eq_left (f j).property] at hj
    exact congrArg (s (f j).val * ·)
      (chart_value (e := e) (r := r) (b := a j) (d := 1)
        (normalize_nz hu (f j).val) (hx j) (chart_fst _ _ _) hj (fun i => ha j (r i)) q).symm
  refine sum_congr rfl fun j _ => ?_
  have hq : (g j).val ∉ e.active v := by
    intro h
    exact (mem_filter.mp (g j).property).2 (mem_filter.mp h).2
  have hj := chart_snd e v (g j).val
  rw [ite_eq_right hq] at hj
  exact congrArg (s (g j).val * ·)
    (chart_value (e := e) (r := r) (b := b j) (d := 0) (a := 1) one_ne_zero (hy j)
      (chart_fst _ _ _) (by simpa using hj) (fun i => by simpa [rest] using hb j (r i)) q).symm

lemma possible_of_frame (h : NineFrame s v) (e : Pair) (he : Nearest e v)
    (hl : Fintype.card C = m+n) (f : Fin m ≃ ↥(e.active v)) (r : Index ≃ Nine.B)
    {code : ℕ} (hz : ∀ i j, ElevenGeom.normalize (e.coeff s v) (e.column v) (f j) (r i) =
      Zhex m code i j) : possible (decode m code) n := by
  let g : Fin n ≃ ↥(quiet e v) :=
    Fintype.equivOfCardEq ((Fintype.card_fin n).trans (quiet_card e f hl).symm)
  have hg : live e s v f r = decode m code := by
    funext j i
    exact hz i j
  obtain ⟨a,b,hv⟩ := extension e h.units h.even he f g r
  rw [hg] at hv
  exact ⟨_,_,_,a,b,hv⟩

end ElevenGeom.Recovery.Seven
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

def Query.relabel (r : Equiv.Perm Index) : Query → Query
  | .empty => .empty
  | .single i => .single (r i)
  | .triple i j k a b c => .triple (r i) (r j) (r k) (r.injective.ne a)
      (r.injective.ne b) (r.injective.ne c)

lemma cost_relabel (r : Equiv.Perm Index) (a : Query) (q : Color) (b : K) :
    cost a (q ∘ r) b = cost (a.relabel r) q b := by cases a <;> rfl

variable {m n : ℕ} {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K}

lemma Extension.permute (h : Extension x y s t u v) (r : Equiv.Perm Index) :
    Extension (fun j => x j ∘ r) (fun j => y j ∘ r) s t u v := by
  refine ⟨h.left,h.right,fun j => ?_,fun i k ne => h.pairs _ _ (r.injective.ne ne),
    fun i k ne => h.distance _ _ (r.injective.ne ne),?_⟩
  · exact (Equiv.sum_comp r (y j)).trans (h.centers j)
  intro a
  simpa only [cost_relabel] using h.tests (a.relabel r)

lemma possible.permute (h : possible x n) (r : Equiv.Perm Index) :
    possible (fun j => x j ∘ r) n := by
  obtain ⟨y,s,t,u,v,he⟩ := h
  exact ⟨_,_,_,_,_,he.permute r⟩

def positive (q : Color) : Prop :=
  ∀ i, (∀ k, k < i → q k = 0) → (q i).val ≤ 1

def sorted (y : View n) : Prop :=
  ∀ a b, a < b → ∀ i, (∀ k, k < i → y a k = y b k) → (y a i).val ≤ (y b i).val

lemma make_positive (q : Color) : ∃ c : K, c ≠ 0 ∧ positive (fun i => c * q i) := by
  let p := univ.filter (fun i => q i ≠ 0)
  by_cases hp : p.Nonempty
  · let k := p.min' hp
    have hk : q k ≠ 0 := (mem_filter.mp (p.min'_mem hp)).2
    refine ⟨q k,hk,fun i h => ?_⟩
    by_cases hi : q i = 0
    · simp [hi]
    have hle : k ≤ i := p.min'_le _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have he : k = i := hle.eq_or_lt.resolve_right (fun hlt => mul_ne_zero hk hk (h k hlt))
    subst i
    change (q k * q k).val ≤ 1
    rw [sq1 hk]
    decide
  refine ⟨1,one_ne_zero,fun i _ => ?_⟩
  have h : q i = 0 := by
    by_contra hn
    exact hp ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  simp [h]

def number (q : Color) : ℕ → ℕ
  | 0 => 0
  | k+1 => 3 * number q k + (q (Fin.ofNat 7 k)).val

lemma number_equal {p q : Color} {n : ℕ} (hn : n ≤ 7)
    (he : ∀ i : Index, i.val < n → p i = q i) : number p n = number q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hv : (Fin.ofNat 7 n).val = n := Nat.mod_eq_of_lt hn
    rw [number,number,ih (by omega) (fun i h => he _ (by omega)),
      he (Fin.ofNat 7 n) (by omega)]

lemma number_order {p q : Color} {n : ℕ} (hle : number p n ≤ number q n)
    {i : Index} (hi : i.val < n) (he : ∀ k, k < i → p k = q k) : (p i).val ≤ (q i).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [number,number] at hle
    by_cases h : i.val = n
    · subst n
      have hn : Fin.ofNat 7 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [hn,number_equal (p := p) (q := q) (Nat.le_of_lt i.isLt) (fun k h => he _ h)] at hle
      omega
    have hp : (p (Fin.ofNat 7 n)).val < 3 := ZMod.val_lt _
    have hq : (q (Fin.ofNat 7 n)).val < 3 := ZMod.val_lt _
    exact ih (by omega) (by omega)

lemma arrangement (a : Fin n → ℕ) : ∃ r : Equiv.Perm (Fin n), Monotone (a ∘ r) := by
  let value (r : Equiv.Perm (Fin n)) (i : Fin n) := (n-i.val) * a (r i)
  let score (r : Equiv.Perm (Fin n)) := ∑ i, value r i
  obtain ⟨r,_,hr⟩ := exists_min_image univ score univ_nonempty
  refine ⟨r,?_⟩
  intro i j hij
  rcases hij.eq_or_lt with h|h
  · simp [h]
  by_contra! hbad
  let t := (Equiv.swap i j).trans r
  have hs := hr t (mem_univ _)
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨h.ne.symm,mem_univ _⟩
  have he : (∑ k ∈ (univ.erase i).erase j, value t k) =
      ∑ k ∈ (univ.erase i).erase j, value r k := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hj,hi⟩ := mem_erase.mp hk
    simp only [value,t,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hi).1 hj]
  unfold score at hs
  rw [← add_sum_erase univ (value r) (mem_univ i),← add_sum_erase _ (value r) hj,
    ← add_sum_erase univ (value t) (mem_univ i),← add_sum_erase _ (value t) hj,he] at hs
  simp only [value,t,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at hs
  change a (r j) < a (r i) at hbad
  have hh : n-j.val < n-i.val := by omega
  have hn := Nat.mul_lt_mul_of_pos_left hbad (Nat.sub_pos_of_lt hh)
  rw [Nat.sub_mul (n-i.val) (n-j.val),Nat.sub_mul (n-i.val) (n-j.val)] at hn
  have hx := Nat.mul_le_mul_right (a (r j)) hh.le
  have hx' := Nat.mul_le_mul_right (a (r i)) hh.le
  omega

lemma Extension.sign (h : Extension x y s t u v) {d : Fin n → K} (hd : ∀ j, d j ≠ 0) :
    Extension x (fun j i => d j * y j i) s t u (fun j => d j * v j) := by
  refine ⟨h.left,h.right,fun j => ?_,?_,?_,?_⟩
  · rw [← mul_sum,h.centers,mul_zero]
  · intro i k hik
    simp only [fun j => pair_invariant (y j i) (y j k) _ (hd j)]
    exact h.pairs i k hik
  · intro i k hik
    have he : gap (fun j i => d j * y j i) i k = gap y i k := by
      simp [gap,hd]
    rw [he]
    exact h.distance _ _ hik
  intro a
  simp only [fun j => cost_mul a (y j) (v j) (hd j)]
  exact h.tests a

lemma Extension.sort (h : Extension x y s t u v) (r : Equiv.Perm (Fin n)) :
    Extension x (y ∘ r) s (t ∘ r) u (v ∘ r) := by
  refine ⟨h.left,fun j => h.right (r j),fun j => h.centers (r j),?_,?_,?_⟩
  · intro i k hik
    rw [h.pairs _ _ hik,← Equiv.sum_comp r (fun j => t j * realPart (y j i+y j k))]
    rfl
  · intro i k hik
    have he : gap (y ∘ r) i k = gap y i k := by
      rw [gap_sum,gap_sum]
      exact Equiv.sum_comp r (fun j => if y j i ≠ y j k then (1:ℕ) else 0)
    rw [he]
    exact h.distance _ _ hik
  intro a
  have he := h.tests a
  rw [← Equiv.sum_comp r (fun j => t j * cost a (y j) (v j))] at he
  exact he

theorem possible.ordered (h : possible x n) :
    ∃ y : View n, ∃ s t u v, Extension x y s t u v ∧ (∀ j, positive (y j)) ∧ sorted y := by
  obtain ⟨y,s,t,u,v,he⟩ := h
  choose d hd hp using fun j => make_positive (y j)
  let z : View n := fun j i => d j * y j i
  obtain ⟨r,hr⟩ := arrangement (fun j => number (z j) 7)
  refine ⟨z ∘ r,s,t ∘ r,u,_,(he.sign hd).sort r,fun j => hp (r j),?_⟩
  intro a b hab i hi
  exact number_order (hr hab.le) i.isLt hi

end ElevenGeom.Recovery.Seven
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {A : Type} {m n : ℕ}

def pad (f : Fin n → A) (a : A) (i : ℕ) : A :=
  if h : i < n then f ⟨i,h⟩ else a

lemma pad_read (f : Fin n → A) (a : A) (i : Fin n) : pad f a i.val = f i := by
  simp [pad]

def serial (f : Fin m → A) (g : Fin n → A) (a : A) (i : ℕ) :=
  if i < m then pad f a i else pad g a (i-m)

lemma serial_left (f : Fin m → A) (g : Fin n → A) (a : A) (i : Fin m) :
    serial f g a i.val = f i := by simp [serial,i.isLt,pad_read]

lemma serial_right (f : Fin m → A) (g : Fin n → A) (a : A) (i : Fin n) :
    serial f g a (m+i.val) = g i := by simp [serial,pad_read]

lemma serial_units {s : Fin m → ℤ} {t : Fin n → ℤ} (hs : ∀ j, s j = 1 ∨ s j = -1)
    (ht : ∀ j, t j = 1 ∨ t j = -1) (i : ℕ) : serial s t 1 i = 1 ∨ serial s t 1 i = -1 := by
  unfold serial pad
  split
  · exact hs _
  split
  · exact ht _
  simp

def signDigit (s : ℕ → ℤ) (j : ℕ) := if s j = 1 then 0 else 1

lemma signDigit_lt (s : ℕ → ℤ) (j : ℕ) : signDigit s j < 2 := by
  unfold signDigit
  split <;> decide

def signCode (s : Fin m → ℤ) (t : Fin n → ℤ) := encode 2 (signDigit (serial s t 1)) (m+n)

def sumMask (f : ℕ → ℤ) : ℕ → ℤ → ℕ
  | 0,a => if a = 0 then 1 else 0
  | j+1,a =>
    tile (2^j) (sumMask f j (a + f j)) (sumMask f j (a - f j)) 0

lemma sumMask_sound {s : ℕ → ℤ} (hs : ∀ j, s j = 1 ∨ s j = -1)
    {f : ℕ → ℤ} {n : ℕ} {a : ℤ}
    (he : a + ∑ j ∈ range n, s j * f j = 0) :
    (sumMask f n a).testBit (encode 2 (signDigit s) n) = true := by
  induction n generalizing a with
  | zero =>
    simp only [range_zero,sum_empty,add_zero] at he
    simp [sumMask,he,encode]
  | succ n ih =>
    have h := encode_lt (n := n) (fun j _ => signDigit_lt s j)
    rw [sum_range_succ] at he
    rw [sumMask,encode]
    rcases hs n with hn|hn
    · rw [show signDigit s n = 0 by simp [signDigit,hn],zero_mul,add_zero,tile_zero h]
      rw [hn,one_mul] at he
      exact ih (by omega)
    rw [show signDigit s n = 1 by simp [signDigit,hn],one_mul,tile_one h]
    rw [hn,neg_one_mul] at he
    exact ih (by omega)

def packedRow (x : View n) (i : Index) := word (pad (fun j => x j i) 0) n

lemma packedRow_lt (x : View n) (i : Index) : packedRow x i < 2^(2*n) := by
  unfold packedRow word
  apply assemble_lt
  exact fun j _ => (ZMod.val_lt _).trans (by decide)

lemma packedRow_read (x : View n) (i : Index) (j : Fin n) :
    readWord (packedRow x i) j.val = x j i := by
  rw [packedRow,read_word _ j.isLt,pad_read]

def agreement (n u v : ℕ) := collect (fun j =>
  if readWord u j + readWord v j = 0 then 1 <<< j else 0) n

lemma agreement_bit (x : View n) (i k : Index) (j : Fin n) :
    (agreement n (packedRow x i) (packedRow x k)).testBit j.val = true ↔
      x j i + x j k = 0 := by
  rw [agreement,collect_read]
  constructor
  · rintro ⟨p,_,h⟩
    split at h
    next hh =>
      have hp : p = j.val := by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using h
      rwa [hp,packedRow_read,packedRow_read] at hh
    simp at h
  intro h
  exact ⟨j.val,j.isLt,by simp [packedRow_read,h,Nat.shiftLeft_eq]⟩

def mark (a i : ℕ) : ℤ := if a.testBit i then 2 else -1

def costTable (m a b i : ℕ) : ℤ :=
  if i < m then mark a i else (-2) * mark b (i-m)

def constraint (m n a b : ℕ) := sumMask (costTable m a b) (m+n) 0

lemma constraint_sound {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v) {i k : Index} (hi : i ≠ k) :
    (constraint m n (agreement m (packedRow x i) (packedRow x k))
      (agreement n (packedRow y i) (packedRow y k))).testBit (signCode s t) = true := by
  apply sumMask_sound (serial_units h.left h.right)
  rw [zero_add,sum_range_add,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  have he := h.pairs i k hi
  have h1 (j : Fin m) :
      costTable m (agreement m (packedRow x i) (packedRow x k))
        (agreement n (packedRow y i) (packedRow y k)) j.val = realPart (x j i + x j k) := by
    simp [costTable,mark,j.isLt,agreement_bit,realPart]
  have h2 (j : Fin n) :
      costTable m (agreement m (packedRow x i) (packedRow x k))
        (agreement n (packedRow y i) (packedRow y k)) (m+j.val) =
      (-2) * realPart (y j i + y j k) := by
    simp [costTable,mark,agreement_bit,realPart]
  simp only [serial_left,serial_right,h1,h2]
  rw [he,mul_sum,← sum_add_distrib]
  exact sum_eq_zero fun j _ => by ring

end ElevenGeom.Recovery.Seven
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ}

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => tally f j + f j

lemma tally_eq (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ j : Fin n, f j.val := by
  rw [Fin.sum_univ_eq_sum_range f]
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

def separation (n u v : ℕ) :=
  tally (fun j => if readWord u j ≠ readWord v j then 1 else 0) n

lemma separation_eq (x : View n) (i k : Index) :
    separation n (packedRow x i) (packedRow x k) = gap x i k := by
  simp only [separation,tally_eq,gap_sum,packedRow_read]

def joint (m n a b c d : ℕ) :=
  if m ≤ separation m a b + separation n c d then
    forced (agreement m a b) fun p =>
    forced (agreement n c d) fun q => constraint m n p q
  else 0

lemma joint_sound {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v) {i k : Index} (hi : i ≠ k) :
    (joint m n (packedRow x i) (packedRow x k) (packedRow y i) (packedRow y k)).testBit
      (signCode s t) = true := by
  rw [joint,separation_eq,separation_eq,if_pos (h.distance _ _ hi),forced_eq,forced_eq]
  exact constraint_sound h hi

lemma every_iff (f : ℕ → Bool) (k : ℕ) : every f k = true ↔ ∀ j < k, f j = true := by
  refine ⟨fun h j hj => every_sound h hj,?_⟩
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro h
    rw [every,Bool.and_eq_true]
    exact ⟨h k (by omega),ih (fun j hj => h _ (by omega))⟩

lemma packedRow_cell (x : View n) (i : Index) (j : Fin n) :
    cell 2 (packedRow x i) j.val = (x j i).val := by
  let f (k : ℕ) := (pad (fun j => x j i) 0 k).val
  have hf : ∀ k < n, f k < 2^2 := fun _ _ => (ZMod.val_lt _).trans (by decide)
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 2
  · change (cell 2 (assemble 2 f n) j.val).testBit _ = _
    rw [cell_read hk,assemble_read hf j.isLt hk]
    simp only [f,pad_read]
  have hi : 2^2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((cell_size _ _ _).trans_le hi),
    Nat.testBit_lt_two_pow ((ZMod.val_lt _).trans_le ((show 3 ≤ 2^2 by decide).trans hi))]

def flagsFor (n : ℕ) (f : ℕ → Bool) :=
  collect (fun j => if f j then 1 <<< j else 0) n

lemma flag_true {n i : ℕ} {f : ℕ → Bool} (h : (flagsFor n f).testBit i = true) :
    i < n ∧ f i = true := by
  rw [flagsFor,collect_read] at h
  obtain ⟨j,hj,h⟩ := h
  split at h
  next he =>
    have ht : j = i := by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using h
    subst i
    exact ⟨hj,he⟩
  simp at h

def zeros (n : ℕ) (ys : ℕ → ℕ) (i : ℕ) :=
  select (fun k => flagsFor n (fun j => cell 2 (ys k) j == 0)) (board n) i

def ties (n : ℕ) (ys : ℕ → ℕ) (i : ℕ) :=
  select (fun k => flagsFor (n-1) (fun j => cell 2 (ys k) j == cell 2 (ys k) (j+1)))
    (board (n-1)) i

def eligible (n z b w : ℕ) :=
  every (fun j => let c := cell 2 w j
    decide (c < 3) && (!z.testBit j || decide (c ≤ 1)) &&
    (!b.testBit j || decide (c ≤ cell 2 w (j+1)))) n

def valid (n : ℕ) (ys : ℕ → ℕ) (i w : ℕ) :=
  forced (zeros n ys i) fun z => forced (ties n ys i) fun b => eligible n z b w

def records (y : View n) (ys : ℕ → ℕ) (i : ℕ) :=
  ∀ k : Index, k.val < i → ys k.val = packedRow y k

lemma valid_sound {y : View n} (hp : ∀ j, positive (y j)) (hs : sorted y)
    {ys : ℕ → ℕ} {i : Index} (hr : records y ys i.val) :
    valid n ys i.val (packedRow y i) = true := by
  rw [valid,forced_eq,forced_eq,eligible,every_iff]
  intro j hj
  let a : Fin n := ⟨j,hj⟩
  have hc : cell 2 (packedRow y i) j = (y a i).val := packedRow_cell y i a
  simp only [hc,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true]
  refine ⟨⟨ZMod.val_lt _,?_⟩,?_⟩
  · apply or_iff_not_imp_left.mpr
    intro hn
    have hz : (zeros n ys i.val).testBit j = true := by simpa using hn
    apply hp a i
    intro k hk
    obtain ⟨_,hw⟩ := flag_true (((select_read _ _ _ _).mp hz).2 k.val hk)
    rw [hr k hk] at hw
    have hh : cell 2 (packedRow y k) j = (y a k).val := packedRow_cell y k a
    have h0 : (y a k).val = 0 := hh.symm.trans (beq_iff_eq.mp hw)
    exact (ZMod.val_eq_zero _).mp h0
  apply or_iff_not_imp_left.mpr
  intro hn
  have hz : (ties n ys i.val).testBit j = true := by simpa using hn
  have hk := ((select_read _ _ _ _).mp hz).1
  have hl : j < n-1 := by simpa [board,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one] using hk
  let b : Fin n := ⟨j+1,by omega⟩
  have hb : cell 2 (packedRow y i) (j+1) = (y b i).val := packedRow_cell y i b
  rw [hb]
  apply hs a b (Fin.mk_lt_mk.mpr (by omega)) i
  intro k hk
  obtain ⟨_,hw⟩ := flag_true (((select_read _ _ _ _).mp hz).2 k.val hk)
  rw [hr k hk] at hw
  have he : (y a k).val = (y b k).val := (packedRow_cell y k a).symm.trans
    ((beq_iff_eq.mp hw).trans (packedRow_cell y k b))
  exact ZMod.val_injective _ he

end ElevenGeom.Recovery.Seven
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ}

def ternary (u : Fin m → K) (v : Fin n → K) :=
  encode 3 (fun j => (serial u v 0 j).val) (m+n)

def wrong (width j : ℕ) (c : K) :=
  variableMask 3 j (fun r => decide (c + (r : K) ≠ 0)) width

lemma wrong_read {j : ℕ} (hj : j < m+n) (u : Fin m → K) (v : Fin n → K) (c : K) :
    atBit (wrong (m+n) j c) (ternary u v) = (realPart (c + serial u v 0 j) : Bit) := by
  rw [atBit,wrong,ternary,variableMask_read (by decide) (fun _ _ => ZMod.val_lt _) hj,
    ZMod.natCast_zmod_val]
  exact (show ∀ a b : K, (if decide (a+b ≠ 0) then (1:Bit) else 0) =
    (realPart (a+b) : Bit) by decide) _ _

def fault (x : View m) (y : View n) (a : Query) :=
  parity (fun j => wrong (m+n) j (a.value (serial x y 0 j))) (m+n)

lemma fault_read {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v) (a : Query) :
    atBit (fault x y a) (ternary u v) = 0 := by
  have hc := congrArg (Int.cast (R := Bit)) (h.tests a)
  simp only [Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_zero,fun j => bit_unit (h.left j),
    fun j => bit_unit (h.right j),one_mul,cost] at hc
  rw [fault,parity_read]
  simp only [fun j : Fin (m+n) => wrong_read j.isLt,Fin.sum_univ_add (a := m) (b := n),
    Fin.val_castAdd,Fin.val_natAdd,serial_left,serial_right]
  exact hc

def faults (x : View m) (y : View n) : List Query → ℕ
  | [] => 0
  | a :: rest => fault x y a ||| faults x y rest

lemma faults_read {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v) (q : List Query) :
    (faults x y q).testBit (ternary u v) = false := by
  induction q with
  | nil => simp [faults]
  | cons a rest ih =>
    rw [faults,Nat.testBit_or,ih,(false_of_zero _ _).mp (fault_read h a)]
    rfl

def tests : List Query :=
  [.empty,
   .single 0,
   .triple 0 1 2 (by decide) (by decide) (by decide),
   .triple 0 1 3 (by decide) (by decide) (by decide),
   .triple 0 1 4 (by decide) (by decide) (by decide),
   .triple 0 1 5 (by decide) (by decide) (by decide),
   .triple 0 1 6 (by decide) (by decide) (by decide),
   .triple 0 2 3 (by decide) (by decide) (by decide),
   .triple 0 2 4 (by decide) (by decide) (by decide),
   .triple 0 2 5 (by decide) (by decide) (by decide),
   .triple 0 2 6 (by decide) (by decide) (by decide),
   .triple 0 3 4 (by decide) (by decide) (by decide),
   .triple 0 3 5 (by decide) (by decide) (by decide),
   .triple 0 3 6 (by decide) (by decide) (by decide),
   .triple 0 4 5 (by decide) (by decide) (by decide),
   .triple 0 4 6 (by decide) (by decide) (by decide),
   .triple 0 5 6 (by decide) (by decide) (by decide),
   .single 1,
   .triple 1 2 3 (by decide) (by decide) (by decide),
   .triple 1 2 4 (by decide) (by decide) (by decide),
   .triple 1 2 5 (by decide) (by decide) (by decide),
   .triple 1 2 6 (by decide) (by decide) (by decide),
   .triple 1 3 4 (by decide) (by decide) (by decide),
   .triple 1 3 5 (by decide) (by decide) (by decide),
   .triple 1 3 6 (by decide) (by decide) (by decide),
   .triple 1 4 5 (by decide) (by decide) (by decide),
   .triple 1 4 6 (by decide) (by decide) (by decide),
   .triple 1 5 6 (by decide) (by decide) (by decide),
   .single 2,
   .triple 2 3 4 (by decide) (by decide) (by decide),
   .triple 2 3 5 (by decide) (by decide) (by decide),
   .triple 2 3 6 (by decide) (by decide) (by decide),
   .triple 2 4 5 (by decide) (by decide) (by decide),
   .triple 2 4 6 (by decide) (by decide) (by decide),
   .triple 2 5 6 (by decide) (by decide) (by decide),
   .single 3,
   .triple 3 4 5 (by decide) (by decide) (by decide),
   .triple 3 4 6 (by decide) (by decide) (by decide),
   .triple 3 5 6 (by decide) (by decide) (by decide),
   .single 4,
   .triple 4 5 6 (by decide) (by decide) (by decide),
   .single 5,
   .single 6]

def addUp (f : ℕ → K) : ℕ → K
  | 0 => 0
  | i+1 => addUp f i + f i

lemma addUp_eq (f : ℕ → K) (n : ℕ) : addUp f n = ∑ j : Fin n, f j.val := by
  rw [Fin.sum_univ_eq_sum_range f]
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,ih,sum_range_succ]

def centered (y : View n) :=
  every (fun j => decide (addUp (fun i => pad y 0 j (Fin.ofNat 7 i)) 7 = 0)) n

lemma centered_read {y : View n} (h : ∀ j, ∑ i, y j i = 0) : centered y = true := by
  rw [centered,every_iff]
  intro j hj
  let a : Fin n := ⟨j,hj⟩
  have he : pad y 0 j = y a := pad_read _ _ a
  have hh (i : Fin 7) : Fin.ofNat 7 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [addUp_eq,he,hh,h,decide_true,eq_self]

def phaseFree (x : View m) (y : View n) :=
  !(centered y) || faults x y tests == board (3^(m+n))

theorem Extension.phase {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K} (h : Extension x y s t u v) : phaseFree x y ≠ true := by
  intro hh
  simp only [phaseFree,centered_read h.centers,Bool.not_true,Bool.false_or,beq_iff_eq] at hh
  have ht : ternary u v < 3^(m+n) := encode_lt (fun j _ => ZMod.val_lt _)
  have hh' := faults_read h ElevenGeom.Recovery.Seven.tests
  rw [hh,board_read ht] at hh'
  contradiction

end ElevenGeom.Recovery.Seven
end
end
