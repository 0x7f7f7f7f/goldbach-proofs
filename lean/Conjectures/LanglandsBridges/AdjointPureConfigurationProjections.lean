import Mathlib

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}

abbrev Arc (n : ℕ) := Fin n × Fin n
abbrev Line (n : ℕ) := List (Arc n)
abbrev Pack (n r : ℕ) := Fin r → Arc n
abbrev Chart (E : Type) (n : ℕ) := Equiv.Perm (Fin n) → (ℕ → Fin n) → E

def tip (σ : Equiv.Perm (Fin n)) (e : Arc n) := max (σ e.1) (σ e.2)
def board (E : Type) [Field E] (s t : Fin r → Fin n) :=
  Matrix.of (fun i j => if s i = t j then (1:E) else 0)

def strip (s : ℕ → Fin n) (r : ℕ) (i : Fin r) := s i.val

def blade (E : Type) [Field E] (w : Pack n r) : Chart E n :=
  fun σ s => (board E (strip s r) (tip σ ∘ w)).det

def edge (E : Type) [Field E] (w : Line n) : Chart E n := blade E w.get

def neat (e : Arc n) : Arc n := (min e.1 e.2,max e.1 e.2)

lemma tip_neat (σ : Equiv.Perm (Fin n)) (e : Arc n) : tip σ (neat e) = tip σ e := by
  rcases le_total e.1 e.2 with h|h
  · simp [tip,neat,min_eq_left h,max_eq_right h]
  simp [tip,neat,min_eq_right h,max_eq_left h,max_comm]

lemma blade_same {w u : Pack n r} (h : ∀ σ i, tip σ (w i) = tip σ (u i)) :
    blade E w = blade E u := by
  funext σ s
  rw [blade,blade,show tip σ ∘ w = tip σ ∘ u from funext (h σ)]

lemma blade_neat (w : Pack n r) : blade E (neat ∘ w) = blade E w :=
  blade_same fun σ _ => tip_neat σ _

lemma blade_perm (w : Pack n r) (τ : Equiv.Perm (Fin r)) :
    blade E (w ∘ τ) = ((Equiv.Perm.sign τ:ℤ):E) • blade E w := by
  funext σ s
  exact Matrix.det_permute' τ (board E (strip s r) (tip σ ∘ w))

lemma det_inj {s t : Fin r → Fin n} (h : (board E s t).det ≠ 0) :
    Function.Injective t := by
  intro i j he
  by_contra hn
  apply h
  exact Matrix.det_zero_of_column_eq hn (fun k => by simp [board,he])

lemma det_diag {s : Fin r → Fin n} (hs : Function.Injective s) :
    (board E s s).det = 1 := by
  have he : board E s s = 1 := by
    ext i j
    simp [board,Matrix.one_apply,hs.eq_iff]
  rw [he,Matrix.det_one]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}

def packs (n r : ℕ) := univ.filter (fun w : Pack n r => ∀ i, (w i).1 < (w i).2)

def tops (σ : Equiv.Perm (Fin n)) (w : Pack n r) := tip σ ∘ w

def fiber (σ : Equiv.Perm (Fin n)) (t : Fin r → Fin n) :=
  (packs n r).filter (fun w => tops σ w = t)

lemma mem_fiber {w : Pack n r} {t : Fin r → Fin n} :
    w ∈ fiber σ t ↔ (∀ i, (w i).1 < (w i).2) ∧ tops σ w = t := by
  simp [fiber,packs]

lemma positive_of_fiber {w : Pack n r} {t : Fin r → Fin n} (hw : w ∈ fiber σ t)
    (i : Fin r) : 0 < (t i).val := by
  obtain ⟨hm,rfl⟩ := mem_fiber.mp hw
  have hd : (σ (w i).1).val ≠ (σ (w i).2).val :=
    fun he => (hm i).ne (σ.injective (Fin.ext he))
  change 0 < (max (σ (w i).1) (σ (w i).2)).val
  rw [Fin.val_max]
  omega

lemma gram_zero [CharZero E] (f : Chart E n →ₗ[ℚ] ℚ)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (t : Fin r → Fin n),
      Function.Injective t → (∀ i, 0 < (t i).val) →
      f (∑ w ∈ fiber σ t, blade E w) = 0) :
    ∑ w ∈ packs n r, f (blade E w) • blade E w = 0 := by
  funext σ s
  rw [← sum_fiberwise (packs n r) (tops σ)]
  simp only [Chart,Finset.sum_apply,Pi.zero_apply,Pi.smul_apply]
  apply sum_eq_zero
  intro t _
  change (∑ w ∈ fiber σ t, f (blade E w) • blade E w σ s) = 0
  by_cases ht : (fiber σ t).Nonempty
  · calc
      _ = f (∑ w ∈ fiber σ t, blade E w) • (board E (strip s r) t).det := by
        rw [map_sum,sum_smul]
        apply sum_congr rfl
        intro w hw
        exact congrArg (fun z => f (blade E w) • (board E (strip s r) z).det)
          (mem_fiber.mp hw).2
      _ = 0 := by
        by_cases he : (board E (strip s r) t).det = 0
        · rw [he,smul_zero]
        obtain ⟨w,hw⟩ := ht
        rw [hf σ t (det_inj he) (positive_of_fiber hw),zero_smul]
  rw [not_nonempty_iff_eq_empty.mp ht,sum_empty]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}

lemma gram_span [CharZero E] (U : Submodule E (Chart E n))
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (t : Fin r → Fin n),
      Function.Injective t → (∀ i, 0 < (t i).val) →
      ∑ w ∈ fiber σ t, blade E w ∈ U)
    (w : Pack n r) (hw : ∀ i, (w i).1 ≠ (w i).2) : blade E w ∈ U := by
  by_contra hn
  have hv : blade E w ∉ U.restrictScalars ℚ := hn
  obtain ⟨f,hnz,hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have h0 := gram_zero (r:=r) f (by
    intro σ t ht hp
    have hh := Submodule.mem_map_of_mem (f:=f)
      (show ∑ w ∈ fiber σ t, blade E w ∈ U.restrictScalars ℚ from hf σ t ht hp)
    rwa [hm,Submodule.mem_bot] at hh)
  have hs := congrArg f h0
  rw [map_zero,map_sum] at hs
  simp_rw [map_smul,smul_eq_mul,← sq] at hs
  have hi : neat ∘ w ∈ packs n r := by
    rw [packs,mem_filter]
    refine ⟨mem_univ _,fun i => ?_⟩
    change min (w i).1 (w i).2 < max (w i).1 (w i).2
    rcases (hw i).lt_or_gt with h|h
    · exact lt_of_le_of_lt (min_le_left _ _) (h.trans_le (le_max_right _ _))
    exact lt_of_le_of_lt (min_le_right _ _) (h.trans_le (le_max_left _ _))
  have hh := le_trans (single_le_sum (f:=fun u => f (blade E u)^2)
    (fun _ _ => sq_nonneg _) hi) hs.le
  rw [blade_neat] at hh
  exact (sq_pos_of_ne_zero hnz).not_ge hh

lemma edge_ofFn (w : Pack n r) : edge E (List.ofFn w) = blade E w := by
  have h : ∀ (l : Line n) (eq : l.length = r),
      edge E l = blade E (fun i => l.get (Fin.cast eq.symm i)) := by
    intro l he
    subst r
    rfl
  rw [h _ List.length_ofFn]
  simp only [List.get_ofFn,Fin.cast_cast,Fin.cast_refl,id_eq]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}

def choices (L : List (Fin n)) := Finset.univ.filter (fun q : Fin n → Fin n =>
  ∀ j, if j ∈ L then q j < j else q j = j)

lemma chosen (h : q ∈ choices L) (hx : x ∈ L) : q x < x := by
  simpa only [ite_eq_left hx] using (mem_filter.mp h).2 x

lemma unchosen (h : q ∈ choices L) (hx : x ∉ L) : q x = x := by
  simpa only [ite_eq_right hx] using (mem_filter.mp h).2 x

def arc (π : Equiv.Perm (Fin n)) (q : Fin n → Fin n) (x : Fin n) :=
  (π (q x), π x)

def tree (π : Equiv.Perm (Fin n)) (L : List (Fin n)) (q : Fin n → Fin n) :=
  L.reverse.map (arc π q)

def encode (σ : Equiv.Perm (Fin n)) (t : Fin r → Fin n) (q : Fin n → Fin n) :=
  neat ∘ arc σ.symm q ∘ t

def decode (σ : Equiv.Perm (Fin n)) (t : Fin r → Fin n) (w : Pack n r) (j : Fin n) :=
  if h : ∃ i, t i = j then min (σ (w h.choose).1) (σ (w h.choose).2) else j

lemma decode_at (ht : Function.Injective t) (σ : Equiv.Perm (Fin n)) (w : Pack n r)
    (i : Fin r) :
    decode σ t w (t i) = min (σ (w i).1) (σ (w i).2) := by
  have h : ∃ j, t j = t i := ⟨i,rfl⟩
  rw [decode,dite_eq_left h,ht h.choose_spec]

lemma encode_mem (hl : ∀ x, x ∈ L ↔ ∃ i, t i = x) (hq : q ∈ choices L) :
    encode σ t q ∈ fiber σ t := by
  rw [mem_fiber]
  have hq' (i : Fin r) := chosen hq ((hl _).mpr ⟨i,rfl⟩)
  constructor
  · intro i
    have h : σ.symm (q (t i)) ≠ σ.symm (t i) := σ.symm.injective.ne (hq' i).ne
    simp only [encode,Function.comp_apply,neat,arc]
    rcases h.lt_or_gt with hn|hn
    · simpa [min_eq_left hn.le,max_eq_right hn.le] using hn
    simpa [min_eq_right hn.le,max_eq_left hn.le] using hn
  funext i
  simp [tops,encode,tip_neat,show ∀ i, tip σ (arc σ.symm q (t i)) = t i by
    intro i;simp [tip,arc,max_eq_right (hq' i).le]]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}

lemma decode_mem (ht : Function.Injective t) (hl : ∀ x, x ∈ L ↔ ∃ i, t i = x)
    (hw : w ∈ fiber σ t) : decode σ t w ∈ choices L := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro j
  split
  next h =>
    obtain ⟨i,rfl⟩ := (hl _).mp h
    rw [decode_at ht]
    obtain ⟨hi,hg⟩ := mem_fiber.mp hw
    have hn := σ.injective.ne (hi i).ne
    rw [← congrFun hg i]
    simp only [tops,Function.comp_apply,tip]
    rcases hn.lt_or_gt with hk|hk
    · rw [min_eq_left hk.le,max_eq_right hk.le]
      exact hk
    rw [min_eq_right hk.le,max_eq_left hk.le]
    exact hk
  next h => rw [decode,dite_eq_right (mt (hl j).mpr h)]

lemma decode_encode (ht : Function.Injective t) (hl : ∀ x, x ∈ L ↔ ∃ i, t i = x)
    (hq : q ∈ choices L) : decode σ t (encode σ t q) = q := by
  funext j
  by_cases hj : j ∈ L
  · obtain ⟨i,rfl⟩ := (hl _).mp hj
    rw [decode_at ht]
    have hu := (chosen hq hj).le
    simp only [encode,Function.comp_apply,arc,neat]
    rcases le_total (σ.symm (q (t i))) (σ.symm (t i)) with he|he
    · simp [min_eq_left he,max_eq_right he,min_eq_left hu]
    simp [min_eq_right he,max_eq_left he,min_eq_right hu]
  rw [decode,dite_eq_right (mt (hl _).mpr hj),unchosen hq hj]

lemma encode_decode (ht : Function.Injective t) (hw : w ∈ fiber σ t) :
    encode σ t (decode σ t w) = w := by
  funext i
  obtain ⟨hi,hg⟩ := mem_fiber.mp hw
  have hh := (hi i).le
  have he : max (σ (w i).1) (σ (w i).2) = t i := congrFun hg i
  simp only [encode,Function.comp_apply,arc,neat,decode_at ht]
  rw [← he]
  rcases le_total (σ (w i).1) (σ (w i).2) with h|h
  · simp [min_eq_left h,max_eq_right h,min_eq_left hh,max_eq_right hh]
  simp [min_eq_right h,max_eq_left h,min_eq_right hh,max_eq_left hh]

lemma ofFn_reverse {α : Type} (f : Fin r → α) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.revPerm) := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp [List.getElem_reverse,Fin.revPerm]
  congr 1
  ext
  simp
  omega
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}

lemma tree_encode (τ : Equiv.Perm (Fin r)) (σ : Equiv.Perm (Fin n)) (q : Fin n → Fin n)
    (t : Fin r → Fin n) :
    edge E (tree σ.symm (List.ofFn (t ∘ τ)) q) =
      blade E (encode σ t q ∘ (Fin.revPerm.trans τ)) := by
  rw [tree,ofFn_reverse,List.map_ofFn,edge_ofFn]
  exact (blade_neat (arc σ.symm q ∘ ((t ∘ τ) ∘ Fin.revPerm))).symm

lemma from_insertions [CharZero E] (U : Submodule E (Chart E n))
    (hu : ∀ (π : Equiv.Perm (Fin n)) (L : List (Fin n)),
      L.Pairwise (· < ·) → (∀ j ∈ L, 0 < j.val) → L.length = r →
      ∑ q ∈ choices L, edge E (tree π L q) ∈ U)
    (v : Line n) (hv : ∀ e ∈ v, e.1 ≠ e.2) (hr : v.length = r) : edge E v ∈ U := by
  subst r
  refine gram_span U ?_ v.get (fun i => hv _ (v.get_mem i))
  intro σ t ht hp
  let τ := Tuple.sort t
  let L := List.ofFn (t ∘ τ)
  have hl : ∀ x, x ∈ L ↔ ∃ i, t i = x := by
    intro x
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩;exact ⟨τ i,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨τ.symm i,by simp⟩
  have hs : StrictMono (t ∘ τ) :=
    (Tuple.monotone_sort t).strictMono_of_injective (ht.comp τ.injective)
  have hh := hu σ.symm L (List.pairwise_ofFn.mpr hs)
    (fun j hj => by obtain ⟨i,rfl⟩ := (hl _).mp hj;exact hp i) List.length_ofFn
  have eq : ∑ w ∈ fiber σ t, blade E w =
      ((Equiv.Perm.sign (Fin.revPerm.trans τ).symm:ℤ):E) •
        ∑ q ∈ choices L, edge E (tree σ.symm L q) := by
    rw [Finset.smul_sum]
    symm
    refine sum_bij' (fun q _ => encode σ t q) (fun w _ => decode σ t w)
      (fun _ h => encode_mem hl h) (fun _ h => decode_mem ht hl h)
      (fun _ h => decode_encode ht hl h) (fun _ h => encode_decode ht h) ?_
    intro q _
    rw [show L = List.ofFn (t ∘ τ) from rfl,tree_encode,← blade_perm]
    simp [Function.comp_def]
  rw [eq]
  exact U.smul_mem _ hh
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}

abbrev Word (n : ℕ) := Fin n → Fin 78
abbrev Port (E : Type) (n : ℕ) := ℕ → ℕ → Word n → Chart E n
abbrev Tensor (E : Type) (n : ℕ) := Word n → E
abbrev Op (E : Type) := Fin 78 → Fin 78 → Fin 78 → Fin 78 → E
def cart (x : Word n) := ∀ i, (x i).val < 6

def block (r a : ℕ) (v : Tensor E n) : Chart E n →ₗ[E] Port E n where
  toFun u := fun k b x σ s => if k = r ∧ b = a then v x * u σ s else 0
  map_add' u u' := by
    funext k b x σ s
    simp only [Pi.add_apply]
    split <;> simp [mul_add]
  map_smul' c u := by
    funext k b x σ s
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    split <;> ring

def pure (w : Line n) (a : ℕ) (v : Tensor E n) : Port E n :=
  block w.length a v (edge E w)

lemma pure_eval (w : Line n) (a : ℕ) (v : Tensor E n) (k b : ℕ)
    (x : Word n) (σ : Equiv.Perm (Fin n)) (s : ℕ → Fin n) :
    pure w a v k b x σ s = if k = w.length ∧ b = a then v x * edge E w σ s else 0 :=
  rfl

def pair (Ω : Op E) (i j : Fin n) (v : Tensor E n) (x : Word n) :=
  ∑ a : Fin 78, ∑ b : Fin 78, Ω (x i) (x j) a b *
    v (Function.update (Function.update x i a) j b)

def steps (Ω : Op E) (π : Equiv.Perm (Fin n)) (q : Fin n → Fin n)
    (L : List (Fin n)) (v : Tensor E n) :=
  L.foldl (fun z j => z - pair Ω (π (q j)) (π j) z) v

lemma steps_cart {Ω : Op E} (h : ∀ i j a b : Fin 78, j.val < 6 → b.val < 6 → Ω i j a b = 0)
    (hs : L.Pairwise (· < ·)) (hq : ∀ i ∈ L, q i < i) (v : Tensor E n)
    (hv : ∀ k ∈ L, ∀ y : Word n, ¬ (y (π k)).val < 6 → v y = 0)
    (x : Word n) (hx : cart x) : steps Ω π q L v x = v x := by
  induction L generalizing v with
  | nil => rfl
  | cons j L ih =>
    have hj := hq j (by simp)
    obtain ⟨hj',hs'⟩ := List.pairwise_cons.mp hs
    change steps Ω π q L (v - pair Ω (π (q j)) (π j) v) x = v x
    rw [ih hs' (fun i hi => hq i (List.mem_cons_of_mem _ hi))]
    · rw [Pi.sub_apply,sub_eq_self]
      apply sum_eq_zero
      intro a _
      apply sum_eq_zero
      intro b _
      by_cases hb : b.val < 6
      · rw [h _ _ _ _ (hx _) hb,zero_mul]
      rw [hv j (by simp) _ (by simpa using hb),mul_zero]
    intro k hk y hy
    have hk' := hj' k hk
    rw [Pi.sub_apply,hv k (by simp [hk]) _ hy,zero_sub,neg_eq_zero]
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro b _
    rw [hv k (by simp [hk]) _ (by
      rw [Function.update_of_ne (π.injective.ne hk'.ne'),
        Function.update_of_ne (π.injective.ne (hj.trans hk').ne')]
      exact hy),mul_zero]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}

def eigen (Ω : Op E) (v : Tensor E n) :=
  ∀ i j, i ≠ j → pair Ω i j v = (2:E) • v

lemma steps_eigen (hq : ∀ i ∈ L, q i < i) (hv : eigen Ω v) :
    steps Ω π q L ((-1:E)^L.length • v) = v := by
  induction L with
  | nil => simp [steps]
  | cons j L ih =>
    have hj := π.injective.ne (hq j (by simp)).ne
    have hc (c : E) : c • v - pair Ω (π (q j)) (π j) (c • v) = (-c) • v := by
      have hz : pair Ω (π (q j)) (π j) (c • v) = c • pair Ω (π (q j)) (π j) v := by
        funext x
        simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
      rw [hz,hv _ _ hj,smul_smul,← sub_smul]
      congr 1
      ring
    unfold steps
    rw [List.foldl_cons,hc,List.length_cons,pow_succ,mul_neg_one,neg_neg]
    exact ih fun i hi => hq i (List.mem_cons_of_mem _ hi)

def Supplies (Ω : Op E) (t : ℤ → ℕ) (f : Z →ₗ[E] Port E n) (h : ℤ) :=
  ∀ (π : Equiv.Perm (Fin n)) (L : List (Fin n)), L.Pairwise (· < ·) →
    (∀ j ∈ L, 0 < j.val) → ∀ a : ℕ, a < t (h - (L.length : ℤ)) →
      ∀ v : Tensor E n,
        (∑ q ∈ choices L, pure (tree π L q) a (steps Ω π q L v)) ∈ LinearMap.range f

def lifts (f : Z →ₗ[E] Port E n) : Submodule E (Port E n) := by
  refine { carrier := {u | ∃ z : Z, ∀ r b x σ s, cart x → f z r b x σ s = u r b x σ s}, zero_mem' := ⟨0,by simp⟩, add_mem' := ?_, smul_mem' := ?_ }
  ·
    rintro u v ⟨z,hz⟩ ⟨y,hy⟩
    exact ⟨z+y,fun r b x σ s hx => by
      rw [map_add];simp only [Pi.add_apply,hz _ _ _ _ _ hx,hy _ _ _ _ _ hx]⟩
  ·
    rintro c u ⟨z,hz⟩
    exact ⟨c • z,fun r b x σ s hx => by rw [map_smul];simp only [Pi.smul_apply,hz _ _ _ _ _ hx]⟩
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}

lemma obtain_word [CharZero E] (U : Submodule E (Port E n))
    (hu : ∀ (π : Equiv.Perm (Fin n)) (L : List (Fin n)),
      L.Pairwise (· < ·) → (∀ j ∈ L, 0 < j.val) → L.length = r →
      ∑ q ∈ choices L, pure (tree π L q) a v ∈ U)
    (w : Line n) (hw : ∀ e ∈ w, e.1 ≠ e.2) (hr : w.length = r) :
    pure w a v ∈ U := by
  subst r
  refine from_insertions (U.comap (block w.length a v)) ?_ w hw rfl
  intro π L hs hp hl
  rw [Submodule.mem_comap,map_sum]
  have hh : ∀ q, (tree π L q).length = w.length := fun q => by simp [tree,hl]
  simpa only [pure,hh] using hu π L hs hp hl

lemma Supplies.obtain_eigen [CharZero E] (hu : Supplies Ω t₀ f h)
    (w : Line n) (hw : ∀ e ∈ w, e.1 ≠ e.2) (ha : a < t₀ (h - (w.length:ℤ)))
    (hv : eigen Ω v) : pure w a v ∈ LinearMap.range f := by
  refine obtain_word _ ?_ w hw rfl
  intro π L hs hp hl
  have hh := hu π L hs hp a (by rwa [hl]) ((-1:E)^L.length • v)
  convert hh using 1
  refine sum_congr rfl fun q hq => ?_
  rw [steps_eigen (fun _ hi => chosen hq hi) hv]

lemma Supplies.obtain_cart [CharZero E] (hu : Supplies Ω t₀ f h)
    (hΩ : ∀ i j a b : Fin 78, j.val < 6 → b.val < 6 → Ω i j a b = 0)
    (w : Line n) (hw : ∀ e ∈ w, e.1 ≠ e.2) (ha : a < t₀ (h - (w.length:ℤ)))
    (v : Tensor E n) : pure w a v ∈ lifts f := by
  refine obtain_word _ ?_ w hw rfl
  intro π L hs hp hl
  let v' : Tensor E n := fun y => if cart y then v y else 0
  have hv : ∀ k ∈ L, ∀ y : Word n, ¬ (y (π k)).val < 6 → v' y = 0 := by
    intro k _ y hy
    exact ite_eq_right (show ¬ cart y from fun hh => hy (hh _))
  obtain ⟨z,hz⟩ := hu π L hs hp a (by rwa [hl]) v'
  refine ⟨z,?_⟩
  intro r b x σ s hx
  rw [hz]
  simp only [Port,Chart,Finset.sum_apply]
  refine sum_congr rfl fun q hq => ?_
  rw [pure_eval,pure_eval,steps_cart hΩ hs (fun _ hi => chosen hq hi) v' hv x hx]
  simp [v',hx]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}

def below (x : Fin n) (w : Line n) := ∀ e ∈ w, e.1 < x ∧ e.2 < x

lemma tip_below (hu : below x u) (σ : Equiv.Perm (Fin n)) {e : Arc n} (he : e ∈ u) :
    tip σ e ≠ σ x := by
  obtain ⟨h1,h2⟩ := hu e he
  unfold tip
  rcases max_choice (σ e.1) (σ e.2) with h|h
  · rw [h]; exact σ.injective.ne h1.ne
  rw [h]; exact σ.injective.ne h2.ne

lemma edge_miss (hu : below x u) (i : Fin u.length) (hi : s i.val = σ x) :
    edge E u σ s = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  exact ite_eq_right (by rw [strip,hi];exact (tip_below hu σ (u.get_mem j)).symm)

lemma edge_absent {e : Arc n} (ht : tip σ e = σ x)
    (hs : ∀ i : Fin (e :: u).length, s i.val ≠ σ x) :
    edge E (e :: u) σ s = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero 0
  intro i
  exact ite_eq_right (show s i.val ≠ tip σ e by rw [ht];exact hs i)

def cons (a : Fin n) (s : ℕ → Fin n) : ℕ → Fin n
  | 0 => a
  | i+1 => s i

lemma edge_cons (hu : below x u) (e : Arc n) :
    edge E (e :: u) σ (cons (σ x) s) =
      if σ x = tip σ e then edge E u σ s else 0 := by
  unfold edge blade
  rw [Matrix.det_succ_row_zero,sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [Fin.succAbove_zero]
    simp only [Fin.val_zero,pow_zero,one_mul]
    change (if σ x = tip σ e then (1:E) else 0) *
      edge E u σ s = if σ x = tip σ e then edge E u σ s else 0
    rw [ite_mul,one_mul,zero_mul]
  intro j _ hj
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  change _ * (if σ x = tip σ (u.get i) then (1:E) else 0) * _ = 0
  rw [ite_eq_right (tip_below hu σ (u.get_mem i)).symm,mul_zero,zero_mul]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}

def key (σ : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) (j : Fin n) :=
  if j = x then 2*k else 2*(σ j).val+1

def place (σ : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) :=
  (Tuple.sort (key σ x k)).symm

lemma key_inj (σ : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) :
    Function.Injective (key σ x k) := by
  intro i j he
  unfold key at he
  have h : (σ i).val = (σ j).val → i = j := fun hv => σ.injective (Fin.ext hv)
  split at he <;> split at he <;> omega

lemma place_lt (σ : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) (i j : Fin n) :
    place σ x k i < place σ x k j ↔ key σ x k i < key σ x k j := by
  let f := key σ x k
  have hh := (Tuple.monotone_sort f).strictMono_of_injective
    ((key_inj σ x k).comp (Tuple.sort f).injective)
  rw [← hh.lt_iff_lt]
  simp [place,f]

lemma place_last (σ : Equiv.Perm (Fin n)) (k : ℕ) (hy : y < x) :
    place σ x k y < place σ x k x ↔ (σ y).val < k := by
  rw [place_lt,key,key,ite_eq_right hy.ne,ite_eq_left rfl]
  omega

def move (σ : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) (s : ℕ → Fin n) :=
  place σ x k ∘ σ.symm ∘ s

lemma relabel (σ : Equiv.Perm (Fin n)) (k : ℕ) {e : Arc n} (he : e.1 < x ∧ e.2 < x) :
    tip (place σ x k) e = place σ x k (σ.symm (tip σ e)) := by
  have h : place σ x k e.1 < place σ x k e.2 ↔ σ e.1 < σ e.2 := by
    rw [place_lt,key,key,ite_eq_right he.1.ne,ite_eq_right he.2.ne]
    omega
  unfold tip
  by_cases h' : σ e.1 < σ e.2
  · rw [max_eq_right h'.le,max_eq_right (h.mpr h').le,Equiv.symm_apply_apply]
  rw [max_eq_left (not_lt.mp h'),max_eq_left (not_lt.mp (mt h.mp h')),Equiv.symm_apply_apply]

lemma edge_move (σ : Equiv.Perm (Fin n)) (s : ℕ → Fin n) (hu : below x u) (k : ℕ) :
    edge E u (place σ x k) (move σ x k s) = edge E u σ s := by
  unfold edge blade
  congr 1
  ext i j
  simp only [board,Matrix.of_apply,Function.comp_apply,strip,move,relabel σ k (hu _ (u.get_mem j)),Equiv.apply_eq_iff_eq]
  rfl
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}

def first (x : Fin n) (k : ℕ) (f : Chart E n) (σ : Equiv.Perm (Fin n)) (s : ℕ → Fin n) :=
  f (place σ x k) (cons (place σ x k x) (move σ x k s))

def jump (E : Type) [Field E] (x y : Fin n) : Chart E n →ₗ[E] Chart E n where
  toFun f := fun σ s => first x ((σ y).val+1) f σ s - first x (σ y).val f σ s
  map_add' := by
    intro f g
    funext σ s
    simp only [first,Pi.add_apply]
    abel
  map_smul' := by
    intro c f
    funext σ s
    simp only [first,Pi.smul_apply,RingHom.id_apply,smul_sub]

lemma first_edge (hu : below x u) (hy : y < x) (k : ℕ) :
    first x k (edge E ((y,x)::u)) σ s =
      if (σ y).val < k then edge E u σ s else 0 := by
  rw [first,edge_cons hu,edge_move σ s hu]
  have hh : place σ x k x = tip (place σ x k) (y,x) ↔ (σ y).val < k := by
    rw [← place_last σ k hy]
    have hn := (place σ x k).injective.ne hy.ne
    change place σ x k x = max (place σ x k y) (place σ x k x) ↔ _
    rw [eq_comm,max_eq_right_iff]
    exact ⟨fun h => lt_of_le_of_ne h hn,fun h => h.le⟩
  simp only [hh]

lemma jump_edge (hu : below x u) (hy : y < x) (z : Fin n) :
    jump E x z (edge E ((y,x)::u)) = if y = z then edge E u else 0 := by
  funext σ s
  change first x ((σ z).val+1) (edge E ((y,x)::u)) σ s - first x (σ z).val (edge E ((y,x)::u)) σ s = _
  rw [first_edge hu hy,first_edge hu hy]
  rcases lt_trichotomy (σ y).val (σ z).val with h|h|h
  · have hn : y ≠ z := fun he => h.ne (by rw [he])
    rw [ite_eq_left (by omega),ite_eq_left h,ite_eq_right hn,sub_self,Pi.zero_apply,Pi.zero_apply]
  · have he := σ.injective (Fin.ext h)
    simp [he]
  have hn : y ≠ z := fun he => h.ne (by rw [he])
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right hn,sub_self,
    Pi.zero_apply,Pi.zero_apply]

lemma jump_skip (hu : below x u) (z : Fin n) : jump E x z (edge E u) = 0 := by
  funext σ s
  change first _ _ _ _ _ - first _ _ _ _ _ = (0:E)
  rcases u with _|⟨e,u⟩
  · simp [first,edge,blade]
  have hv (k : ℕ) : first x k (edge E (e::u)) σ s = 0 :=
    edge_miss hu 0 rfl
  rw [hv,hv,sub_self]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}

def omitVertex (E : Type) [Field E] (x : Fin n) (r : ℕ) : Chart E n →ₗ[E] Chart E n where
  toFun f := fun σ s => if ∀ i : Fin r, s i.val ≠ σ x
    then f (place σ x n) (move σ x n s) else 0
  map_add' := by
    intro f g
    funext σ s
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' := by
    intro c f
    funext σ s
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

lemma omit_skip (hu : below x u) : omitVertex E x u.length (edge E u) = edge E u := by
  funext σ s
  change (if ∀ i : Fin u.length, s i.val ≠ σ x then _ else (0:E)) = _
  split
  · exact edge_move σ s hu n
  next hh =>
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    exact (edge_miss hu i hi).symm

lemma omit_active (hy : y < x) (u : Line n) :
    omitVertex E x ((y,x)::u).length (edge E ((y,x)::u)) = 0 := by
  funext σ s
  change (if ∀ i : Fin ((y,x)::u).length, s i.val ≠ σ x then _ else (0:E)) = 0
  split
  next hh =>
    apply edge_absent (x:=x)
    · exact max_eq_right ((place_last σ n hy).mpr (σ y).isLt).le
    intro i he
    have hg : σ.symm (s i.val) = x := (place σ x n).injective he
    exact hh i ((Equiv.symm_apply_eq σ).mp hg)
  rfl
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}

abbrev Plan (n : ℕ) := (j : Fin n) → Option (Fin j.val)

def parent (x : Fin n) (k : Fin x.val) : Fin n := ⟨k.val,k.isLt.trans x.isLt⟩

lemma parent_lt (x : Fin n) (k : Fin x.val) : parent x k < x := k.isLt

lemma parent_inj (x : Fin n) : Function.Injective (parent x) :=
  fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)

def edges (p : Plan n) : List (Fin n) → Line n
  | [] => []
  | x::l => match p x with
    | none => edges p l
    | some j => (parent x j,x)::edges p l

lemma edges_valid (p : Plan n) (L : List (Fin n)) (e : Arc n) (he : e ∈ edges p L) :
    e.1 < e.2 ∧ e.2 ∈ L := by
  induction L with
  | nil => simp [edges] at he
  | cons x L ih =>
    rw [edges] at he
    split at he
    · exact ⟨(ih he).1,List.mem_cons_of_mem _ (ih he).2⟩
    rcases List.mem_cons.mp he with rfl|he'
    · exact ⟨parent_lt _ _,by simp⟩
    exact ⟨(ih he').1,List.mem_cons_of_mem _ (ih he').2⟩

lemma edges_below (p : Plan n) (hl : ∀ i ∈ L, x > i) :
    below x (edges p L) := by
  intro e he
  obtain ⟨hu,hv⟩ := edges_valid p L _ he
  exact ⟨hu.trans (hl _ hv),hl _ hv⟩

def levels (n : ℕ) := (List.finRange n).reverse

def forest (p : Plan n) := edges p (levels n)

lemma forest_valid (p : Plan n) (e : Arc n) (he : e ∈ forest p) : e.1 ≠ e.2 :=
  (edges_valid p _ _ he).1.ne

def mark (x : Fin n) (k : Option (Fin x.val)) : ℕ :=
  match k with
  | none => 0
  | some _ => 1

lemma edges_len (p : Plan n) (L : List (Fin n)) :
    (edges p L).length = (L.map fun j => mark j (p j)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [edges,List.map_cons,List.sum_cons]
    cases p x <;> simp [ih,mark,add_comm]

lemma forest_len (p : Plan n) : (forest p).length = ∑ j, mark j (p j) := by
  rw [forest,edges_len,levels,List.map_reverse,List.sum_reverse,
    ← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}

def readAt (E : Type) [Field E] (σ : Equiv.Perm (Fin n)) (s : ℕ → Fin n) :
    Chart E n →ₗ[E] E where
  toFun f := f σ s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma peel (E : Type) [Field E] (hn : 0 < n) (p : Plan n)
    (hl : L.Pairwise (· > ·)) :
    ∃ U : Chart E n →ₗ[E] E, ∀ q : Plan n, (edges q L).length = (edges p L).length →
      U (edge E (edges q L)) = if ∀ j ∈ L, q j = p j then 1 else 0 := by
  induction L with
  | nil =>
    refine ⟨readAt E 1 (fun _ => ⟨0,hn⟩),?_⟩
    intro q _
    simp [edges,readAt,edge,blade]
  | cons x L ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp hl
    obtain ⟨U,hU⟩ := ih hs
    cases hp : p x with
    | none =>
      refine ⟨U.comp (omitVertex E x (edges p L).length),?_⟩
      intro q hq
      rw [edges,edges,hp] at hq
      rw [LinearMap.comp_apply,edges]
      simp only [List.forall_mem_cons,hp]
      cases he : q x with
      | none =>
        simp only [he] at hq
        rw [← hq,omit_skip (edges_below q hx),hU _ hq]
        simp
      | some i =>
        simp only [he] at hq
        rw [← hq,omit_active (parent_lt _ _),map_zero]
        simp
    | some i =>
      refine ⟨U.comp (jump E x (parent x i)),?_⟩
      intro q hq
      rw [edges,edges,hp] at hq
      rw [LinearMap.comp_apply,edges]
      simp only [List.forall_mem_cons,hp]
      cases he : q x with
      | none =>
        rw [jump_skip (edges_below q hx),map_zero]
        simp
      | some j =>
        simp only [he,List.length_cons,Nat.succ.injEq] at hq
        rw [jump_edge (edges_below q hx) (parent_lt _ _),apply_ite U,map_zero,hU _ hq]
        simp [(parent_inj x).eq_iff,ite_and]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}

lemma peel_forest (E : Type) [Field E] (hn : 0 < n) (p : Plan n) :
    ∃ U : Chart E n →ₗ[E] E, ∀ q : Plan n, (forest q).length = (forest p).length →
      U (edge E (forest q)) = if q = p then 1 else 0 := by
  obtain ⟨U,hu⟩ := peel E hn p (show (levels n).Pairwise (· > ·) from
    List.pairwise_reverse.mpr (List.pairwise_lt_finRange n))
  refine ⟨U,?_⟩
  intro q hq
  have h : (∀ j ∈ levels n, q j = p j) ↔ q = p :=
    ⟨fun he => funext fun i => he i (by simp [levels]),fun he _ _ => by rw [he]⟩
  rw [forest,hu _ hq]
  simp only [h]

lemma forest_lt (hn : 0 < n) (p : Plan n) : (forest p).length < n := by
  rw [forest_len]
  calc
    _ < ∑ _ : Fin n, (1:ℕ) := by
      apply sum_lt_sum
      · intro j _
        cases p j <;> simp [mark]
      refine ⟨⟨0,hn⟩,mem_univ _,?_⟩
      cases p ⟨0,hn⟩ with
      | none => exact zero_lt_one
      | some k => exact Fin.elim0 k
    _ = n := by simp

open Polynomial

lemma forest_poly (n : ℕ) :
    (∏ j ∈ range n, (1 + C j * X : Polynomial ℕ)) =
    ∑ p : Plan n, (X : Polynomial ℕ)^(forest p).length := by
  have hh (j : Fin n) : 1 + C j.val * X =
      ∑ k : Option (Fin j.val), (X : Polynomial ℕ)^(mark j k) := by
    rw [Fintype.sum_option]
    simp [mark,nsmul_eq_mul]
  rw [prod_range]
  simp_rw [hh]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro p _
  rw [prod_pow_eq_pow_sum,forest_len]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}

abbrev Paint (n : ℕ) := Fin n → Fin 6
abbrev Slot (n : ℕ) (t : ℤ → ℕ) (h : ℤ) :=
  Paint n × Σ p : Plan n, Fin (t (h - ((forest p).length:ℤ)))

open Polynomial

lemma slot_count (hn : 0 < n) (t : ℤ → ℕ) (h : ℤ) :
    Fintype.card (Slot n t h) = 6^n * (∑ r ∈ range n,
      lcoeff ℕ r (∏ j ∈ range n, (1 + C j * X : Polynomial ℕ)) * t (h-(r:ℤ))) := by
  rw [Fintype.card_prod,Fintype.card_sigma]
  simp only [Paint,Fintype.card_fun,Fintype.card_fin,forest_poly,map_sum,
    lcoeff_apply,coeff_X_pow,Finset.sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  simp [ite_mul,forest_lt hn]

lemma rank_via [FiniteDimensional E Z] {ι : Type} [Fintype ι]
    (v : ι → Z) (hv : ∀ i, ∃ u : Z →ₗ[E] E, ∀ j, u (v j) = if j = i then 1 else 0) :
    Fintype.card ι ≤ Module.finrank E Z := by
  suffices LinearIndependent E v from this.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨u,hu⟩ := hv i
  have ht := congrArg u hc
  simpa [map_sum,hu,mul_ite] using ht

def raise (x : Paint n) : Word n := fun j => Fin.castLE (by decide : 6 ≤ 78) (x j)

lemma raise_cart (x : Paint n) : cart (raise x) := fun i => (x i).isLt

lemma raise_inj : Function.Injective (@raise n) := by
  intro x y h
  exact funext fun i => Fin.ext (congrArg (@Fin.val 78) (congrFun h i))

def atWord (E : Type) [Field E] (r a : ℕ) (x : Word n) :
    Port E n →ₗ[E] Chart E n where
  toFun g := g r a x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def single (E : Type) [Field E] (x : Word n) : Tensor E n :=
  fun y => if y = x then 1 else 0
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}

lemma rank_main [FiniteDimensional E Z] (hn : 0 < n)
    (lift : ∀ (w : Line n), (∀ e ∈ w, e.1 ≠ e.2) →
      ∀ a : ℕ, a < t₀ (h - (w.length:ℤ)) → ∀ v : Tensor E n, pure w a v ∈ lifts f) :
    Fintype.card (Slot n t₀ h) ≤ Module.finrank E Z := by
  have hs (i : Slot n t₀ h) : ∃ z : Z, ∀ r b x σ s, cart x →
      f z r b x σ s = pure (forest i.2.1) i.2.2.val (single E (raise i.1)) r b x σ s :=
    lift _ (forest_valid i.2.1) _ i.2.2.isLt _
  choose z hz using hs
  apply rank_via (E:=E) z
  rintro ⟨w,p,a⟩
  obtain ⟨U,hu⟩ := peel_forest E hn p
  refine ⟨U.comp ((atWord E (forest p).length a.val (raise w)).comp f),?_⟩
  rintro ⟨w',q,b⟩
  have he : atWord E (forest p).length a.val (raise w) (f (z (w',⟨q,b⟩))) =
      if (forest p).length = (forest q).length ∧ a.val = b.val ∧ w' = w
      then edge E (forest q) else 0 := by
    funext σ s
    rw [show atWord E (forest p).length a.val (raise w) (f (z (w',⟨q,b⟩))) =
      f (z (w',⟨q,b⟩)) (forest p).length a.val (raise w) from rfl,
      hz _ _ _ _ _ _ (raise_cart _),pure_eval]
    simp only [single,raise_inj.eq_iff]
    split_ifs <;> simp_all
  rw [LinearMap.comp_apply,LinearMap.comp_apply,he]
  split
  next hh =>
    rw [hu _ hh.1.symm]
    rw [hh.2.2]
    by_cases hp : q = p
    · subst q
      have hb : a = b := Fin.ext hh.2.1
      simp [hb]
    simp [hp]
  next hh =>
    rw [map_zero]
    symm
    apply ite_eq_right
    rintro heq
    cases heq
    exact hh ⟨rfl,rfl,rfl⟩
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}

def chainPack (m : ℕ) : Pack (m+1) m := fun i => (i.castSucc,i.succ)
def chain (m : ℕ) : Line (m+1) := List.ofFn (chainPack m)
def walk (m : ℕ) (i : ℕ) : Fin (m+1) := if h : i < m then (⟨i,h⟩ : Fin m).succ else 0

lemma chain_len (m : ℕ) : (chain m).length = m := List.length_ofFn

lemma chain_valid (e : Arc (m+1)) (he : e ∈ chain m) : e.1 ≠ e.2 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  exact (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne

lemma chain_one (E : Type) [Field E] (m : ℕ) :
    edge E (chain m) 1 (walk m) = 1 := by
  have hs : strip (walk m) m = Fin.succ := by
    funext i
    simp [strip,walk,i.isLt]
  have ht : tip (1 : Equiv.Perm (Fin (m+1))) ∘ chainPack m = Fin.succ := by
    funext i
    simp [chainPack,tip,max_eq_right (show i.castSucc < i.succ from Fin.castSucc_lt_succ).le]
  rw [chain,edge_ofFn,blade,hs,ht]
  exact det_diag (Fin.succ_injective m)

lemma increasing_id (σ : Equiv.Perm (Fin n)) (hs : StrictMono σ) : σ = 1 := by
  have ht : StrictMono σ.symm := by
    intro x y h
    rw [← hs.lt_iff_lt,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact h
  ext i
  have hv := ht.id_le (σ i)
  rw [id_eq,Equiv.symm_apply_apply] at hv
  exact le_antisymm hv (hs.id_le i)

lemma chain_unique {π : Equiv.Perm (Fin (m+1))} (hp : π 0 = 0)
    (he : edge E (chain m) π (walk m) ≠ 0) : π = 1 := by
  rw [chain,edge_ofFn,blade] at he
  have hi := det_inj he
  apply increasing_id π
  apply Fin.strictMono_iff_lt_succ.mpr
  cases m with
  | zero => intro i;exact Fin.elim0 i
  | succ m =>
    intro i
    induction i using Fin.induction with
    | zero =>
      have h0 := π.injective.ne (show (0:Fin (m+1)).castSucc < (0:Fin (m+1)).succ from Fin.castSucc_lt_succ).ne
      rw [Fin.castSucc_zero,hp] at h0 ⊢
      exact lt_of_le_of_ne (Fin.zero_le _) h0
    | succ i ih =>
      by_contra! hn
      have hj : i.castSucc.succ = i.succ.castSucc := rfl
      apply (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne
      apply hi
      simp only [Function.comp_apply,tip,chainPack,max_eq_right ih.le,max_eq_left hn]
      exact hj ▸ rfl
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}

abbrev Hue (m : ℕ) := Fin m → Fin 5

def tag (x : Hue m) : Word (m+1) :=
  Fin.cons (α:=fun _ => Fin 78) 5 fun i => Fin.castLE (by decide : 5 ≤ 78) (x i)

lemma tag_cart (x : Hue m) : cart (tag x) := by
  intro i
  cases i using Fin.cases with
  | zero => rw [tag,Fin.cons_zero];decide
  | succ i =>
    rw [tag,Fin.cons_succ]
    exact (x i).isLt.trans (by decide : 5 < 6)

lemma tag_root (x : Hue m) (j : Fin (m+1)) (h : tag x j = 5) : j = 0 := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    rw [tag,Fin.cons_succ] at h
    exact ((x j).isLt.ne (congrArg (@Fin.val 78) h)).elim

lemma tag_inj : Function.Injective (@tag m) := by
  intro x y h
  funext i
  have he := congrFun h i.succ
  rw [tag,tag,Fin.cons_succ,Fin.cons_succ] at he
  exact Fin.ext (congrArg (@Fin.val 78) he)

lemma path_test (E : Type) [Field E] (x y : Hue m) (a b : ℕ) :
    (∑ π : Equiv.Perm (Fin (m+1)),
      pure (chain m) b (single E (tag y)) m a (tag x ∘ π) π (walk m)) =
      if y = x ∧ b = a then 1 else 0 := by
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [pure_eval,chain_one]
    simp [single,chain_len,tag_inj.eq_iff,eq_comm (a:=x),eq_comm (a:=a),and_comm,ite_and]
  intro π _ hn
  rw [pure_eval,single]
  by_cases ht : tag x ∘ π = tag y
  · have h0 := tag_root x (π 0) (by change (tag x ∘ π) 0 = 5;rw [ht,tag,Fin.cons_zero])
    have he : edge E (chain m) π (walk m) = 0 :=
      by_contra fun h => hn (chain_unique h0 h)
    simp [he]
  simp [ht]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}
variable {ρ : Equiv.Perm (Fin n) →* Module.End E Z}

def fixed (ρ : Equiv.Perm (Fin n) →* Module.End E Z) : Submodule E Z :=
  ⨅ π, LinearMap.ker (ρ π - (1 : Module.End E Z))

def orbit (ρ : Equiv.Perm (Fin n) →* Module.End E Z) (z : Z) : fixed ρ := by
  refine ⟨∑ π, ρ π z,?_⟩
  rw [fixed,Submodule.mem_iInf]
  intro π
  rw [LinearMap.mem_ker,LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero,map_sum]
  simp_rw [← mul_apply_eq_comp,← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun σ => ρ σ z)

def Compatible (ρ : Equiv.Perm (Fin n) →* Module.End E Z) (f : Z →ₗ[E] Port E n) :=
  ∀ π z r a x σ s, f (ρ π z) r a x σ s = f z r a (x ∘ π) (σ * π) s

lemma orbit_test {ρ : Equiv.Perm (Fin (m+1)) →* Module.End E Z}
    {f : Z →ₗ[E] Port E (m+1)} (hf : Compatible ρ f)
    {z : Z} (a b : ℕ) (x y : Hue m) (hz : ∀ r a u σ s, cart u →
      f z r a u σ s = pure (chain m) b (single E (tag y)) r a u σ s) :
    f (orbit ρ z).val m a (tag x) 1 (walk m) =
      if y = x ∧ b = a then 1 else 0 := by
  change f (∑ π, ρ π z) _ _ _ _ _ = _
  rw [map_sum,← path_test E x y a b]
  simp only [Port,Chart,Finset.sum_apply]
  apply sum_congr rfl
  intro π _
  rw [hf,one_mul]
  exact hz _ _ _ _ _ (fun i => tag_cart x (π i))

lemma rank_fixed_succ [FiniteDimensional E Z]
    {ρ : Equiv.Perm (Fin (m+1)) →* Module.End E Z} {f : Z →ₗ[E] Port E (m+1)}
    (hf : Compatible ρ f)
    (lift : ∀ (w : Line (m+1)), (∀ e ∈ w, e.1 ≠ e.2) →
      ∀ a : ℕ, a < t₀ (h - (w.length:ℤ)) → ∀ v : Tensor E (m+1), pure w a v ∈ lifts f) :
    5^m * t₀ (h - (m:ℤ)) ≤ Module.finrank E (fixed ρ) := by
  let I := Hue m × Fin (t₀ (h-(m:ℤ)))
  have hs (i : I) : ∃ z : Z, ∀ r b u σ s, cart u →
      f z r b u σ s = pure (chain m) i.2.val (single E (tag i.1)) r b u σ s :=
    lift _ chain_valid _ (by rw [chain_len];exact i.2.isLt) _
  choose z hz using hs
  rw [show 5^m * t₀ (h-(m:ℤ)) = Fintype.card I by simp [I,Hue]]
  apply rank_via (E:=E) (fun i => orbit ρ (z i))
  intro i
  refine ⟨(readAt E 1 (walk m)).comp ((atWord E m i.2.val (tag i.1)).comp
    (f.comp (fixed ρ).subtype)),?_⟩
  intro j
  change f (orbit ρ (z j)).val m i.2.val (tag i.1) 1 (walk m) = _
  rw [orbit_test hf i.2.val j.2.val i.1 j.1 (hz j)]
  simp [I,Prod.ext_iff,Fin.val_inj]
end TreeWedge
end

noncomputable section
namespace TreeWedge
open Finset
open scoped Classical
variable {E : Type} [Field E] {n m r i j : ℕ}
  {σ π : Equiv.Perm (Fin n)} {x y : Fin n}
variable {t : Fin r → Fin n} {L : List (Fin n)} {w : Pack n r} {q : Fin n → Fin n}
variable {Ω : Op E} {h : ℤ} {a : ℕ} {v : Tensor E n}
  {Z : Type} [AddCommGroup Z] [Module E Z] {f : Z →ₗ[E] Port E n} {t₀ : ℤ → ℕ}
variable {b c d k : ℕ} {u : Line n} {s : ℕ → Fin n} {z : Fin n}
variable {ρ : Equiv.Perm (Fin n) →* Module.End E Z}

lemma rank_fixed [FiniteDimensional E Z] (hn : 0 < n)
    (hf : Compatible ρ f)
    (lift : ∀ (w : Line n), (∀ e ∈ w, e.1 ≠ e.2) →
      ∀ a : ℕ, a < t₀ (h - (w.length:ℤ)) → ∀ v : Tensor E n, pure w a v ∈ lifts f) :
    5^(n-1) * t₀ (h - ((n-1:ℕ):ℤ)) ≤ Module.finrank E (fixed ρ) := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ m => exact rank_fixed_succ hf lift

lemma rank_total [FiniteDimensional E Z] (hn : 0 < n)
    (lift : ∀ (w : Line n), (∀ e ∈ w, e.1 ≠ e.2) →
      ∀ a : ℕ, a < t₀ (h - (w.length:ℤ)) → ∀ v : Tensor E n, pure w a v ∈ lifts f) :
    6^n * (∑ r ∈ range n, Polynomial.lcoeff ℕ r (∏ j ∈ range n,
      (1 + Polynomial.C j * Polynomial.X : Polynomial ℕ)) * t₀ (h-(r:ℤ))) ≤
      Module.finrank E Z := by
  rw [← slot_count hn]
  exact rank_main hn lift
end TreeWedge
end


theorem Conjectures.LanglandsBridges.AdjointPureConfigurationProjections : (by
  classical
  exact
    ∀ (p n : ℕ) [Fact p.Prime],
      let E := AlgebraicClosure (Padic p)
      let G := Equiv.Perm (Fin n)
      let Word := Fin n → Fin 78
      let Port := ℕ → ℕ → Word → G → (ℕ → Fin n) → E
      let edge := fun (w : List (Fin n × Fin n)) (σ : G) (s : ℕ → Fin n) =>
        (Matrix.of (fun i j : Fin w.length =>
          let e := w.get j
          if s i.val = max (σ e.1) (σ e.2) then (1 : E) else 0)).det
      let pure := fun (w : List (Fin n × Fin n)) (a : ℕ) (v : Word → E) =>
        fun (r b : ℕ) (x : Word) (σ : G) (s : ℕ → Fin n) =>
          if r = w.length ∧ b = a then v x * edge w σ s else 0
      let cart := fun x : Word => ∀ i, (x i).val < 6
      p ≠ 2 → 0 < n →
      ∀ (Ω : Fin 78 → Fin 78 → Fin 78 → Fin 78 → E),
        (∀ i j a b : Fin 78, j.val < 6 → b.val < 6 → Ω i j a b = 0) →
        let pair := fun (i j : Fin n) (v : Word → E) (x : Word) =>
          ∑ a : Fin 78, ∑ b : Fin 78, Ω (x i) (x j) a b *
            v (Function.update (Function.update x i a) j b)
        ∀ (F : ℤ → Type) [∀ h, AddCommGroup (F h)] [∀ h, Module E (F h)]
          [∀ h, FiniteDimensional E (F h)] (t : ℤ → ℕ)
          (ρ : ∀ h, G →* Module.End E (F h)) (f : ∀ h, F h →ₗ[E] Port),
          (∀ h (π : G) z r a x σ s,
            f h (ρ h π z) r a x σ s = f h z r a (x ∘ π) (σ * π) s) →
          (∀ (h : ℤ) (π : G) (L : List (Fin n)), L.Pairwise (· < ·) →
            (∀ j ∈ L, 0 < j.val) →
            ∀ a : ℕ, a < t (h - (L.length : ℤ)) →
              ∀ v : Word → E,
                (∑ q ∈ Finset.univ.filter (fun q : Fin n → Fin n =>
                    ∀ j, if j ∈ L then q j < j else q j = j),
                  pure (L.reverse.map (fun j => (π (q j), π j))) a
                    (L.foldl (fun z j => z - pair (π (q j)) (π j) z) v))
                    ∈ LinearMap.range (f h)) →
          (∀ (h : ℤ) (w : List (Fin n × Fin n)),
            (∀ e ∈ w, e.1 ≠ e.2) →
            ∀ a : ℕ, a < t (h - (w.length : ℤ)) →
              ∀ v : Word → E,
                ((∀ i j, i ≠ j → pair i j v = (2 : E) • v) →
                  pure w a v ∈ LinearMap.range (f h)) ∧
                (∃ z : F h, ∀ r b x σ s, cart x →
                  f h z r b x σ s = pure w a v r b x σ s)) ∧
          (∀ h : ℤ, 6^n * (∑ r ∈ Finset.range n,
            Polynomial.lcoeff ℕ r (∏ j ∈ Finset.range n,
              (1 + Polynomial.C j * Polynomial.X : Polynomial ℕ)) *
            t (h - (r : ℤ))) ≤ Module.finrank E (F h)) ∧
          (∀ h : ℤ, 5^(n-1) * t (h - ((n-1 : ℕ) : ℤ)) ≤ Module.finrank E
            ↥(⨅ π : G, LinearMap.ker (ρ h π - (1 : Module.End E (F h))) : Submodule E (F h)))) := by
  intro p n _ E G Word Port edge pure cart _ hn Ω hΩ pair F _ _ _ t ρ f hf hu
  have ins (h : ℤ) : TreeWedge.Supplies Ω t (f h) h := hu h
  have lift (h : ℤ) (w : TreeWedge.Line n) (hw : ∀ e ∈ w, e.1 ≠ e.2)
      (a : ℕ) (ha : a < t (h - (w.length:ℤ))) (v : TreeWedge.Tensor E n) :
      TreeWedge.pure w a v ∈ TreeWedge.lifts (f h) :=
    (ins h).obtain_cart hΩ w hw ha v
  refine ⟨?_,fun h => TreeWedge.rank_total hn (lift h),?_⟩
  · intro h w hw a ha v
    exact ⟨fun hv => (ins h).obtain_eigen w hw ha hv,lift h w hw a ha v⟩
  exact fun h => TreeWedge.rank_fixed hn (ρ:=ρ h) (hf h) (lift h)
