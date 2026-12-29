import Mathlib

namespace WO
open Finset Classical
noncomputable section
abbrev K := ZMod 5
def spike {V : Type} (v : V) (c : K) (x : V) : K := if v = x then c else 0

def bi {V E : Type} [Fintype E] (t h : E → V) (f : E → K) (x : V) : K :=
  ∑ e, (spike (t e) (f e) x - spike (h e) (f e) x)

def full {V E : Type} [Fintype E] (t h : E → V) : Prop :=
  ∃ f : E → K, (∀ v, bi t h f v = 0) ∧ ∀ e, f e ≠ 0

def cut {V E : Type} [Fintype E] (t h : E → V) (S : Finset V) : ℕ :=
  ∑ e, if ¬(t e ∈ S ↔ h e ∈ S) then 1 else 0

def closed {V E : Type} [Fintype E] (t h : E → V) : Prop :=
  ∀ S, cut t h S ≠ 1

def deg {V E : Type} [Fintype E] (t h : E → V) (v : V) : ℕ :=
  ∑ e, ((if t e = v then 1 else 0) + (if h e = v then 1 else 0))

def patch {V E I : Type} [Fintype E] [Fintype I]
    (t h : E → V) (p : I → V) (b : I → K) : Prop :=
  ∃ f : E → K, (∀ e, f e ≠ 0) ∧
    ∀ v, bi t h f v = ∑ i, spike (p i) (b i) v

lemma patch_neg {V E I : Type} [Fintype E] [Fintype I]
    {t h : E → V} {p : I → V} {b : I → K} (H : patch t h p b) :
    patch t h p (fun i => -b i) := by
  obtain ⟨f, hn, hf⟩ := H
  refine ⟨fun e => -f e, fun e => neg_ne_zero.mpr (hn e), fun v => ?_⟩
  have sp (x : V) (c : K) : spike x (-c) v = -spike x c v := by
    by_cases hx : x = v <;> simp [spike, hx]
  calc
    bi t h (fun e => -f e) v = -bi t h f v := by
      simp only [bi, sp, ← sum_neg_distrib]
      apply sum_congr rfl
      intro e _
      ring
    _ = ∑ i, spike (p i) (-b i) v := by rw [hf]; simp only [sp, sum_neg_distrib]

lemma sum_spike {V : Type} [Fintype V] (v : V) (c : K) :
    ∑ x, spike v c x = c := by
  simp [spike]

lemma patch_sum {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    {t h : E → V} {p : I → V} {b : I → K} (H : patch t h p b) :
    ∑ i, b i = 0 := by
  obtain ⟨f, _, hf⟩ := H
  have H := congrArg (fun g : V → K => ∑ v, g v) (funext hf)
  change (∑ v, bi t h f v) = ∑ v, ∑ i, spike (p i) (b i) v at H
  simp only [bi, Finset.sum_comm (s := (univ : Finset V)),
    Finset.sum_sub_distrib, sum_spike, sub_self] at H
  exact H.symm

def count {I : Type} [Fintype I] (p : I → Prop) : ℕ :=
  ∑ i, if p i then 1 else 0

lemma count_eq {I : Type} [Fintype I] (p : I → Prop) :
    count p = (univ.filter p).card := by
  rw [card_eq_sum_ones, sum_filter]
  rfl

lemma count_mono {I : Type} [Fintype I] {p q : I → Prop}
    (H : ∀ i, p i → q i) : count p ≤ count q := by
  simp only [count_eq]
  exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _, H i (mem_filter.mp hi).2⟩)

lemma count_add_compl {I : Type} [Fintype I] (p : I → Prop) :
    count p + count (fun i => ¬ p i) = Fintype.card I := by
  unfold count
  rw [← sum_add_distrib, ← card_univ]
  conv_rhs => rw [card_eq_sum_ones]
  apply sum_congr rfl
  intro i _
  by_cases hi : p i <;> simp [hi]

lemma cut_eq {V E : Type} [Fintype E] (t h : E → V) (S : Finset V) :
    cut t h S = (univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))).card :=
  by
    rw [card_eq_sum_ones, sum_filter]
    unfold cut
    congr

lemma deg_eq {V E : Type} [Fintype E] (t h : E → V) (v : V) :
    deg t h v = (univ.filter (fun e => t e = v)).card +
      (univ.filter (fun e => h e = v)).card := by
  unfold deg
  rw [sum_add_distrib]
  exact congrArg₂ (· + ·) (count_eq _) (count_eq _)

def gT {V W E F I : Type} (t : E → V) (u : F → W) (p : I → V) :
    E ⊕ (F ⊕ I) → V ⊕ W :=
  Sum.elim (Sum.inl ∘ t) (Sum.elim (Sum.inr ∘ u) (Sum.inl ∘ p))

def gH {V W E F I : Type} (h : E → V) (w : F → W) (q : I → W) :
    E ⊕ (F ⊕ I) → V ⊕ W :=
  Sum.elim (Sum.inl ∘ h) (Sum.elim (Sum.inr ∘ w) (Sum.inr ∘ q))

section Glue
variable {V W E F I : Type} [Fintype E] [Fintype F] [Fintype I]
variable (t h : E → V) (u w : F → W) (p : I → V) (q : I → W)

lemma glue_full :
    full (gT t u p) (gH h w q) ↔
      ∃ b : I → K, (∀ i, b i ≠ 0) ∧ patch t h p b ∧ patch u w q (fun i => -b i) := by
  have left (f : E ⊕ (F ⊕ I) → K) (v : V) :
      bi (gT t u p) (gH h w q) f (Sum.inl v) =
        bi t h (fun e => f (Sum.inl e)) v +
          ∑ i, spike (p i) (f (Sum.inr (Sum.inr i))) v := by
    simp [bi, gT, gH, Fintype.sum_sum_type, spike]
    ring
  have right (f : E ⊕ (F ⊕ I) → K) (v : W) :
      bi (gT t u p) (gH h w q) f (Sum.inr v) =
        bi u w (fun e => f (Sum.inr (Sum.inl e))) v -
          ∑ i, spike (q i) (f (Sum.inr (Sum.inr i))) v := by
    simp [bi, gT, gH, Fintype.sum_sum_type, spike, sum_neg_distrib, sub_eq_add_neg]
  have sp (x v : V) (c : K) : spike x (-c) v = -spike x c v := by
    by_cases hx : x = v <;> simp [spike, hx]
  constructor
  · rintro ⟨f, hf, hn⟩
    refine ⟨fun i => -f (.inr (.inr i)), fun i => neg_ne_zero.mpr (hn _),
      ⟨fun e => f (.inl e), fun e => hn _, fun v => ?_⟩,
      ⟨fun e => f (.inr (.inl e)), fun e => hn _, fun v => ?_⟩⟩
    · have H := hf (.inl v)
      rw [left] at H
      rw [eq_neg_of_add_eq_zero_left H]
      simp only [sp, sum_neg_distrib]
    · have H := hf (.inr v)
      rw [right] at H
      simpa using sub_eq_zero.mp H
  · rintro ⟨b, hn, ⟨f, hfn, hf⟩, ⟨g, hgn, hg⟩⟩
    let j : E ⊕ (F ⊕ I) → K := Sum.elim f (Sum.elim g fun i => -b i)
    refine ⟨j, ?_, ?_⟩
    · rintro (v | v)
      · rw [left]
        change bi t h f v + (∑ i, spike (p i) (-b i) v) = 0
        rw [hf]
        simp only [sp, sum_neg_distrib, add_neg_cancel]
      · rw [right]
        exact sub_eq_zero.mpr (hg v)
    · rintro (e | e | i)
      · exact hfn e
      · exact hgn e
      · exact neg_ne_zero.mpr (hn i)

lemma glue_cut (S : Finset (V ⊕ W)) :
    cut (gT t u p) (gH h w q) S =
      count (fun e => ¬(Sum.inl (t e) ∈ S ↔ Sum.inl (h e) ∈ S)) +
      count (fun e => ¬(Sum.inr (u e) ∈ S ↔ Sum.inr (w e) ∈ S)) +
      count (fun i => ¬(Sum.inl (p i) ∈ S ↔ Sum.inr (q i) ∈ S)) := by
  unfold cut count
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gT, gH, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Nat.add_assoc]
  congr! <;> exact congrArg (fun d => @ite ℕ _ d) (Subsingleton.elim _ _)

lemma glue_degL (v : V) :
    deg (gT t u p) (gH h w q) (.inl v) = deg t h v + count (fun i => p i = v) := by
  simp [deg, count, Fintype.sum_sum_type, gT, gH]

lemma glue_degR (v : W) :
    deg (gT t u p) (gH h w q) (.inr v) = deg u w v + count (fun i => q i = v) := by
  simp [deg, count, Fintype.sum_sum_type, gT, gH]

end Glue
section Counting
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
variable (t h : E → V) (p : I → V)

def rhs (b : I → K) : V → K := fun v => ∑ i, spike (p i) (b i) v

def flowLinear (T : Finset E) : (E → K) →ₗ[K] (V → K) where
  toFun f v := bi t h (fun e => if e ∈ T then 0 else f e) v
  map_add' f g := by
    ext v
    simp only [bi, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ T <;> by_cases ht : t e = v <;> by_cases hh : h e = v <;>
      simp [spike, he, ht, hh]
    ring
  map_smul' c f := by
    ext v
    simp only [bi, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ T <;> by_cases ht : t e = v <;> by_cases hh : h e = v <;>
      simp [spike, he, ht, hh]

def eqFiber (T : Finset E) (b : I → K) : Finset (E → K) :=
  univ.filter fun f => (∀ e ∈ T, f e = 0) ∧ bi t h f = rhs p b

def active (T : Finset E) (S : Finset V) : Prop :=
  ∀ e, e ∉ T → (t e ∈ S ↔ h e ∈ S)

def admissible (T : Finset E) (b : I → K) : Prop :=
  ∀ S, active t h T S → ∑ i ∈ univ.filter (fun i => p i ∈ S), b i = 0

omit [Fintype V] in
lemma sum_bi_on (f : E → K) (S : Finset V) :
    ∑ v ∈ S, bi t h f v =
      ∑ e, ((if t e ∈ S then f e else 0) - (if h e ∈ S then f e else 0)) := by
  unfold bi
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [spike, sum_sub_distrib]

omit [Fintype V] in
lemma sum_rhs_on (b : I → K) (S : Finset V) :
    ∑ v ∈ S, rhs p b v = ∑ i ∈ univ.filter (fun i => p i ∈ S), b i := by
  unfold rhs
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro i _
  simp [spike]

omit [Fintype V] in
lemma ann (n : ℕ) [Fact (Nat.Prime n)] (U : Submodule (ZMod n) (V → ZMod n)) (v : V → ZMod n) :
    (∀ φ : Module.Dual (ZMod n) (V → ZMod n), φ ∈ U.dualAnnihilator → φ v = 0) ↔ v ∈ U :=
  Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U v

lemma eqFiber_nonempty (T : Finset E) (b : I → K) :
    (eqFiber t h p T b).Nonempty ↔ admissible t h p T b := by
  constructor
  · rintro ⟨f, hf⟩ S hS
    simp only [eqFiber, mem_filter, mem_univ, true_and] at hf
    rw [← sum_rhs_on, ← hf.2, sum_bi_on]
    apply sum_eq_zero
    intro e _
    by_cases he : e ∈ T
    · simp [hf.1 e he]
    · by_cases ht : t e ∈ S
      · simp [ht, (hS e he).mp ht]
      · have hh : h e ∉ S := fun hh => ht ((hS e he).mpr hh)
        simp [ht, hh]
  · intro hb
    have H : rhs p b ∈ (flowLinear t h T).range := by
      apply (@ann V 5 ⟨by decide⟩ (flowLinear t h T).range (rhs p b)).mp
      intro φ hφ
      let a : V → K := fun v => φ (spike v 1)
      have ha (e : E) (he : e ∉ T) : a (t e) = a (h e) := by
        have hf : flowLinear t h T (spike e 1) = spike (t e) 1 - spike (h e) 1 := by
          ext v
          change bi t h (fun d => if d ∈ T then 0 else spike e 1 d) v = _
          unfold bi
          rw [sum_eq_single e]
          · simp [he, spike]
          · intro d _ hd
            by_cases hdT : d ∈ T <;> simp [hdT, spike, Ne.symm hd]
          · simp
        have hz := (Submodule.mem_dualAnnihilator _).mp hφ _ ((flowLinear t h T).mem_range_self (spike e 1))
        rw [hf, map_sub] at hz
        exact sub_eq_zero.mp hz
      have sp (v : V) (c : K) : spike v c = c • spike v 1 := by
        ext x
        by_cases hx : v = x <;> simp [spike, hx]
      have hr : rhs p b = ∑ i, spike (p i) (b i) := by ext v; simp [rhs]
      rw [hr, map_sum]
      have hsp (i : I) : φ (spike (p i) (b i)) = b i * a (p i) := by
        rw [sp (p i) (b i), map_smul, smul_eq_mul]
      simp only [hsp]
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset K))
        (g := fun i => a (p i)) (fun _ _ => mem_univ _) (fun i => b i * a (p i))]
      apply sum_eq_zero
      intro c _
      let S : Finset V := univ.filter (fun v => a v = c)
      have hS : active t h T S := by
        intro e he
        simp [S, ha e he]
      have hc := hb S hS
      simp only [S, mem_filter, mem_univ, true_and] at hc
      calc
        (∑ i ∈ univ.filter (fun i => a (p i) = c), b i * a (p i)) =
            ∑ i ∈ univ.filter (fun i => a (p i) = c), b i * c := by
          apply sum_congr rfl
          intro i hi
          rw [(mem_filter.mp hi).2]
        _ = 0 := by rw [← sum_mul, hc, zero_mul]
    obtain ⟨f, hf⟩ := H
    refine ⟨fun e => if e ∈ T then 0 else f e, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, fun e he => by simp [he], hf⟩

omit [Fintype V] in
lemma bi_add (f g : E → K) : bi t h (f + g) = bi t h f + bi t h g := by
  simpa [flowLinear, Pi.add_def] using (flowLinear t h ∅).map_add f g

omit [Fintype V] in
lemma bi_sub (f g : E → K) : bi t h (f - g) = bi t h f - bi t h g := by
  simpa [flowLinear, Pi.sub_def] using (flowLinear t h ∅).map_sub f g

omit [Fintype V] in
lemma bi_zero : bi t h 0 = 0 := by
  simpa [flowLinear, Pi.zero_def] using (flowLinear t h ∅).map_zero

lemma fiber_card (T : Finset E) (b : I → K) :
    (eqFiber t h p T b).card =
      if admissible t h p T b then (eqFiber t h p T 0).card else 0 := by
  split_ifs with H
  · obtain ⟨f, hf⟩ := (eqFiber_nonempty t h p T b).mpr H
    simp only [eqFiber, mem_filter, mem_univ, true_and] at hf
    have hzero : rhs p (0 : I → K) = 0 := by
      ext v
      simp [rhs, spike, ite_self]
    refine card_bij' (fun g _ => g - f) (fun g _ => g + f) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [eqFiber, mem_filter, mem_univ, true_and] at hg ⊢
      exact ⟨fun e he => by simp [hg.1 e he, hf.1 e he],
        by rw [bi_sub, hg.2, hf.2, sub_self, hzero]⟩
    · intro g hg
      simp only [eqFiber, mem_filter, mem_univ, true_and] at hg ⊢
      exact ⟨fun e he => by simp [hg.1 e he, hf.1 e he],
        by rw [bi_add, hg.2, hzero, zero_add, hf.2]⟩
    · intro g _
      exact sub_add_cancel g f
    · intro g _
      exact add_sub_cancel_right g f
  · exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun hne =>
      H ((eqFiber_nonempty t h p T b).mp hne)))

-- Inclusion-exclusion expresses the count through fibers with specified zero edges.
def nflows (b : I → K) : ℤ :=
  ((univ.filter fun f : E → K => (∀ e, f e ≠ 0) ∧ bi t h f = rhs p b).card : ℤ)

lemma nflows_nonneg (b : I → K) : 0 ≤ nflows t h p b := by
  unfold nflows
  omega

lemma nflows_pos (b : I → K) : 0 < nflows t h p b ↔ patch t h p b := by
  rw [nflows, Int.natCast_pos, card_pos]
  simp [patch, rhs, funext_iff, Finset.Nonempty]

lemma nflows_expansion (b : I → K) :
    nflows t h p b =
      ∑ T ∈ (univ : Finset E).powerset,
        if admissible t h p T b then
          (-1 : ℤ) ^ T.card * (eqFiber t h p T 0).card else 0 := by
  let U : Type := {f : E → K // bi t h f = rhs p b}
  let Z (e : E) : Finset U := univ.filter (fun f => f.val e = 0)
  have heq (T : Finset E) : (T.inf Z).card = (eqFiber t h p T b).card := by
    refine card_bij' (fun f _ => f.val) (fun f hf => ⟨f, (mem_filter.mp hf).2.2⟩)
      ?_ ?_ (fun _ _ => Subtype.ext rfl) (fun _ _ => rfl)
    · intro f hf
      exact mem_filter.mpr ⟨mem_univ _, fun e he => (mem_filter.mp ((mem_inf.mp hf) e he)).2, f.prop⟩
    · intro f hf
      exact mem_inf.mpr (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1 e he⟩)
  have hAll :
      ((univ : Finset E).inf fun e => (Z e)ᶜ).card =
        (univ.filter fun f : E → K => (∀ e, f e ≠ 0) ∧ bi t h f = rhs p b).card := by
    refine card_bij' (fun f _ => f.val) (fun f hf => ⟨f, (mem_filter.mp hf).2.2⟩)
      ?_ ?_ (fun _ _ => Subtype.ext rfl) (fun _ _ => rfl)
    · intro f hf
      refine mem_filter.mpr ⟨mem_univ _, ?_, f.prop⟩
      simpa [Z] using (mem_inf.mp hf)
    · intro f hf
      refine mem_inf.mpr ?_
      simpa [Z] using (mem_filter.mp hf).2.1
  rw [nflows, ← hAll, inclusion_exclusion_card_inf_compl]
  apply sum_congr rfl
  intro T _
  rw [heq, fiber_card]
  split_ifs <;> simp

end Counting

def flipT {V E : Type} (t h : E → V) (s : E → Prop) (e : E) :=
  if s e then h e else t e

def flipH {V E : Type} (t h : E → V) (s : E → Prop) (e : E) :=
  if s e then t e else h e

lemma flipFull {V E : Type} [Fintype E] (t h : E → V) (s : E → Prop) :
    full (flipT t h s) (flipH t h s) ↔ full t h := by
  have H (f : E → K) (v : V) :
      bi (flipT t h s) (flipH t h s) (fun e => if s e then -f e else f e) v = bi t h f v := by
    unfold bi
    apply sum_congr rfl
    intro e _
    by_cases hs : s e <;> by_cases ht : t e = v <;> by_cases hh : h e = v <;>
      simp [flipT, flipH, spike, hs, ht, hh]
  constructor
  · rintro ⟨f, hf, hn⟩
    let g : E → K := fun e => if s e then -f e else f e
    have hh : (fun e => if s e then -g e else g e) = f := by
      funext e
      by_cases hs : s e <;> simp [g, hs]
    refine ⟨g, fun v => ?_, fun e => ?_⟩
    · rw [← H, hh]
      exact hf v
    · by_cases hs : s e <;> simp [g, hs, hn e]
  · rintro ⟨f, hf, hn⟩
    refine ⟨fun e => if s e then -f e else f e, fun v => (H f v).trans (hf v), fun e => ?_⟩
    by_cases hs : s e <;> simp [hs, hn e]

lemma flipCut {V E : Type} [Fintype E] (t h : E → V) (s : E → Prop) (S : Finset V) :
    cut (flipT t h s) (flipH t h s) S = cut t h S := by
  unfold cut
  apply sum_congr rfl
  intro e _
  by_cases hs : s e <;> by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;>
    simp [flipT, flipH, hs, ht, hh]

section Relabel
variable {V W E F : Type} [Fintype E] [Fintype F]
variable (a : V ≃ W) (b : E ≃ F) (t h : E → V)

lemma relabelBi (f : F → K) (v : V) :
    bi (a ∘ t ∘ b.symm) (a ∘ h ∘ b.symm) f (a v) = bi t h (f ∘ b) v := by
  unfold bi
  refine (Fintype.sum_equiv b _ _ fun e => ?_).symm
  simp [spike]

lemma relabelFull :
    full (a ∘ t ∘ b.symm) (a ∘ h ∘ b.symm) ↔ full t h := by
  constructor
  · rintro ⟨f, hf, hn⟩
    exact ⟨f ∘ b, fun v => (relabelBi a b t h f v).symm.trans (hf (a v)), fun e => hn (b e)⟩
  · rintro ⟨f, hf, hn⟩
    have H : (f ∘ b.symm) ∘ b = f := by funext e; simp
    refine ⟨f ∘ b.symm, fun v => ?_, fun e => hn (b.symm e)⟩
    obtain ⟨v, rfl⟩ := a.surjective v
    rw [relabelBi, H, hf]

lemma relabelCut (S : Finset V) :
    cut (a ∘ t ∘ b.symm) (a ∘ h ∘ b.symm) (S.map a.toEmbedding) = cut t h S := by
  unfold cut
  refine (Fintype.sum_equiv b _ _ fun e => ?_).symm
  by_cases Ht : t e ∈ S <;> by_cases Hh : h e ∈ S <;>
    simp [Ht, Hh]

end Relabel
section Split
variable {V E : Type} [Fintype V] [Fintype E] (t h : E → V) (S : Finset V)

abbrev LVert := {v : V // v ∈ S}
abbrev RVert := {v : V // v ∉ S}
abbrev LEdge := {e : E // t e ∈ S ∧ h e ∈ S}
abbrev REdge := {e : E // t e ∉ S ∧ h e ∉ S}
abbrev XEdge := {e : E // ¬(t e ∈ S ↔ h e ∈ S)}

def sV : LVert S ⊕ RVert S ≃ V := Equiv.sumCompl (· ∈ S)

def sE : LEdge t h S ⊕ (REdge t h S ⊕ XEdge t h S) ≃ E :=
  Equiv.ofBijective (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)) (by
    constructor
    · rintro (⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩) (⟨d, hd⟩ | ⟨d, hd⟩ | ⟨d, hd⟩) H <;>
        change e = d at H <;> subst d <;> first | rfl | (exfalso; tauto)
    · intro e
      by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S
      · exact ⟨.inl ⟨e, ht, hh⟩, rfl⟩
      · exact ⟨.inr (.inr ⟨e, fun H => hh (H.mp ht)⟩), rfl⟩
      · exact ⟨.inr (.inr ⟨e, fun H => ht (H.mpr hh)⟩), rfl⟩
      · exact ⟨.inr (.inl ⟨e, ht, hh⟩), rfl⟩)

def lt (e : LEdge t h S) : LVert S := ⟨t e, e.prop.1⟩
def lh (e : LEdge t h S) : LVert S := ⟨h e, e.prop.2⟩
def rt (e : REdge t h S) : RVert S := ⟨t e, e.prop.1⟩
def rh (e : REdge t h S) : RVert S := ⟨h e, e.prop.2⟩
def lp (e : XEdge t h S) : LVert S :=
  ⟨if t e ∈ S then t e else h e, by
    by_cases H : t e ∈ S
    · simp [H]
    · have hh : h e ∈ S := by by_contra hh; exact e.prop (by simp [H, hh])
      simp [H, hh]⟩
def rp (e : XEdge t h S) : RVert S :=
  ⟨if t e ∈ S then h e else t e, by
    by_cases H : t e ∈ S
    · have hh : h e ∉ S := fun hh => e.prop (by simp [H, hh])
      simp [H, hh]
    · simp [H]⟩

def swapOn (e : E) : Prop := t e ∉ S ∧ h e ∈ S

omit [Fintype V] [Fintype E] in
lemma sE_L (e : LEdge t h S) : sE t h S (.inl e) = e.val := rfl
omit [Fintype V] [Fintype E] in
lemma sE_R (e : REdge t h S) : sE t h S (.inr (.inl e)) = e.val := rfl
omit [Fintype V] [Fintype E] in
lemma sE_X (e : XEdge t h S) : sE t h S (.inr (.inr e)) = e.val := rfl

omit [Fintype V] [Fintype E] in
lemma splitT :
    (sV S) ∘ gT (lt t h S) (rt t h S) (lp t h S) ∘ (sE t h S).symm =
      flipT t h (swapOn t h S) := by
  funext e
  obtain ⟨e, rfl⟩ := (sE t h S).surjective e
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases e with e | e | e
  · simp [sV, sE_L, gT, lt, flipT, swapOn, e.prop.1]
  · simp [sV, sE_R, gT, rt, flipT, swapOn, e.prop.2]
  · by_cases H : t e ∈ S
    · simp [sV, sE_X, gT, lp, flipT, swapOn, H]
    · have hh : h e ∈ S := by by_contra hh; exact e.prop (by simp [H, hh])
      simp [sV, sE_X, gT, lp, flipT, swapOn, H, hh]

omit [Fintype V] [Fintype E] in
lemma splitH :
    (sV S) ∘ gH (lh t h S) (rh t h S) (rp t h S) ∘ (sE t h S).symm =
      flipH t h (swapOn t h S) := by
  funext e
  obtain ⟨e, rfl⟩ := (sE t h S).surjective e
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases e with e | e | e
  · simp [sV, sE_L, gH, lh, flipH, swapOn, e.prop.1]
  · simp [sV, sE_R, gH, rh, flipH, swapOn, e.prop.2]
  · by_cases H : t e ∈ S
    · simp [sV, sE_X, gH, rp, flipH, swapOn, H]
    · have hh : h e ∈ S := by by_contra hh; exact e.prop (by simp [H, hh])
      simp [sV, sE_X, gH, rp, flipH, swapOn, H, hh]

omit [Fintype V] in
lemma splitFull :
    full (gT (lt t h S) (rt t h S) (lp t h S)) (gH (lh t h S) (rh t h S) (rp t h S)) ↔ full t h := by
  rw [← relabelFull (sV S) (sE t h S), splitT, splitH, flipFull]

omit [Fintype V] in
lemma splitCut (U : Finset (LVert S ⊕ RVert S)) :
    cut (gT (lt t h S) (rt t h S) (lp t h S)) (gH (lh t h S) (rh t h S) (rp t h S)) U =
      cut t h (U.map (sV S).toEmbedding) := by
  rw [← flipCut t h (swapOn t h S), ← splitT, ← splitH, relabelCut]

omit [Fintype V] in
lemma cardL : Fintype.card (LVert S) = S.card := Fintype.card_coe S

lemma cardR : Fintype.card (RVert S) = ((univ : Finset V) \ S).card := by
  let U : Finset V := univ \ S
  let f : U → RVert S := fun x => ⟨x.val, (mem_sdiff.mp x.prop).2⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ H => Subtype.ext (congrArg (fun y => y.val) H),
      fun x => ⟨⟨x.val, mem_sdiff.mpr ⟨mem_univ _, x.prop⟩⟩, rfl⟩⟩
  exact (Fintype.card_of_bijective hf).symm.trans (Fintype.card_coe U)

omit [Fintype V] in
lemma cardX : Fintype.card (XEdge t h S) = cut t h S := by
  rw [cut_eq]
  let U : Finset E := univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
  let f : U → XEdge t h S := fun x => ⟨x.val, (mem_filter.mp x.prop).2⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ H => Subtype.ext (congrArg (fun y => y.val) H),
      fun x => ⟨⟨x.val, mem_filter.mpr ⟨mem_univ _, x.prop⟩⟩, rfl⟩⟩
  exact (Fintype.card_of_bijective hf).symm.trans (Fintype.card_coe U)

end Split
section Profiles
variable {V E I : Type} [Fintype E] [Fintype I] (t h : E → V) (p : I → V)

def imageCut (S : Finset V) : Finset I := univ.filter (fun i => p i ∈ S)
def occurs (T : Finset E) (A : Finset I) : Prop :=
  ∃ S, active t h T S ∧ imageCut p S = A

omit [Fintype E] in
lemma occurs_iff (T : Finset E) (b : I → K) :
    admissible t h p T b ↔ ∀ A, occurs t h p T A → ∑ i ∈ A, b i = 0 := by
  constructor
  · rintro H A ⟨S, hs, rfl⟩
    exact H S hs
  · intro H S hs
    exact H _ ⟨S, hs, rfl⟩

omit [Fintype E] in
lemma occurs_inter [DecidableEq I] {T : Finset E} {A B : Finset I}
    (hA : occurs t h p T A) (hB : occurs t h p T B) :
    occurs t h p T (A ∩ B) := by
  obtain ⟨S, hS, rfl⟩ := hA
  obtain ⟨U, hU, rfl⟩ := hB
  refine ⟨S ∩ U, fun e he => ?_, ?_⟩
  · simp only [mem_inter]
    rw [hS e he, hU e he]
  · ext i
    simp [imageCut]

omit [Fintype I] in
lemma zero_on_compl [DecidableEq I] {b : I → K} [Fintype I] {A : Finset I} (hb : ∑ i, b i = 0) :
    (∑ i ∈ univ \ A, b i = 0) ↔ ∑ i ∈ A, b i = 0 := by
  have H := sum_sdiff (f := b) (subset_univ A)
  rw [hb] at H
  constructor <;> intro h0 <;> simp_all

end Profiles

def valid {I : Type} [Fintype I] (b : I → K) : Prop :=
  (∀ i, b i ≠ 0) ∧ ∑ i, b i = 0
lemma small_agree {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (t h : E → V) (p : I → V) (hI : Fintype.card I ≤ 3)
    {a b : I → K} (ha : valid a) (hb : valid b) :
    patch t h p a ↔ patch t h p b := by
  have H : nflows t h p a = nflows t h p b := by
    rw [nflows_expansion, nflows_expansion]
    apply sum_congr rfl
    intro T _
    have hcond (S : Finset I) : (∑ i ∈ S, a i = 0) ↔ ∑ i ∈ S, b i = 0 := by
      let U : Finset I := univ \ S
      have hc : S.card + U.card = Fintype.card I := by
        have hh := card_le_card (subset_univ S)
        rw [card_univ] at hh
        simp only [U, card_sdiff_of_subset (subset_univ S), card_univ]
        omega
      have zero_agree (A : Finset I) (hA : A.card ≤ 1) :
          (∑ i ∈ A, a i = 0) ↔ ∑ i ∈ A, b i = 0 := by
        rcases (show A.card = 0 ∨ A.card = 1 by omega) with h0 | h1
        · simp [card_eq_zero.mp h0]
        · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
          simp [ha.1 i, hb.1 i]
      by_cases hS : S.card ≤ 1
      · exact zero_agree S hS
      · rw [← zero_on_compl ha.2, ← zero_on_compl hb.2]
        exact zero_agree U (by omega)
    have hiff : admissible t h p T a ↔ admissible t h p T b := by
      simp_rw [admissible, hcond]
    simp only [hiff]
  rw [← nflows_pos, ← nflows_pos, H]


section Port
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]

def pairs (o : I) := (univ : Finset (Finset I)).filter fun A =>
  A.card = 2 ∧ (Fintype.card I = 5 ∨ o ∈ A)

def opp (b : I → K) (A : Finset I) := ∑ i ∈ A, b i = 0

def Form (o : I) (n : (I → K) → ℤ) (c : ℤ) (w : Finset I → ℤ) :=
  ∀ b, valid b → n b = c + ∑ A ∈ (pairs o).filter (opp b), w A

lemma profile (t h : E → V) (p : I → V) (o : I)
    (d : Fintype.card I = 4 ∨ Fintype.card I = 5) :
    ∃ c w, Form o (nflows t h p) c w := by
  let D (T : Finset E) (b : I → K) := if admissible t h p T b then
    (-1 : ℤ) ^ T.card * (eqFiber t h p T 0).card else 0
  have step (T : Finset E) : ∃ c w, Form o (D T) c w := by
    let P := occurs t h p T
    have hc (A : Finset I) (ha : P A) : P (univ \ A) := by
      obtain ⟨S, hs, rfl⟩ := ha
      refine ⟨univ \ S, fun e he => by simp [hs e he], ?_⟩
      ext i
      simp [imageCut]
    by_cases bad : ∃ i, P {i}
    · obtain ⟨i, hi⟩ := bad
      refine ⟨0, fun _ => 0, fun b hb => ?_⟩
      have hn : ¬admissible t h p T b := fun H =>
        hb.1 i (by simpa using (occurs_iff t h p T b).mp H _ hi)
      simp [D, hn]
    have sz (A : Finset I) (ha : P A) : A.card ≠ 1 := by
      intro H
      obtain ⟨i, rfl⟩ := card_eq_one.mp H
      exact bad ⟨i, ha⟩
    have classify (A : Finset I) (ha : P A) :
        A = ∅ ∨ A = univ ∨ A ∈ pairs o ∨ univ \ A ∈ pairs o := by
      have h1 := sz A ha
      have h2 := sz _ (hc A ha)
      have h3 := card_le_univ A
      rw [card_sdiff_of_subset (subset_univ _), card_univ] at h2
      by_cases h0 : A.card = 0
      · exact .inl (card_eq_zero.mp h0)
      by_cases hu : A.card = Fintype.card I
      · exact .inr (.inl (eq_univ_of_card A hu))
      simp only [pairs, mem_filter, mem_univ, true_and, card_sdiff_of_subset (subset_univ _),
        card_univ, mem_sdiff]
      right; right
      by_cases ho : o ∈ A <;> simp [ho] <;> omega
    have uniq (A B : Finset I) (ha : P A) (hb : P B)
        (a : A ∈ pairs o) (b : B ∈ pairs o) : A = B := by
      obtain ⟨a1, a2⟩ := (mem_filter.mp a).2
      obtain ⟨b1, b2⟩ := (mem_filter.mp b).2
      have hi := sz _ (occurs_inter t h p ha hb)
      have hu := sz _ (occurs_inter t h p (hc A ha) (hc B hb))
      rw [← sdiff_union_distrib, card_sdiff_of_subset (subset_univ _), card_univ] at hu
      have hU := card_union_add_card_inter A B
      have hx : 0 < (A ∩ B).card := by
        rcases a2 with ha5 | hA <;> rcases b2 with hb5 | hB
        · omega
        · omega
        · omega
        · exact card_pos.mpr ⟨_, mem_inter.mpr ⟨hA, hB⟩⟩
      exact (eq_of_subset_of_card_le inter_subset_left (by omega : A.card ≤ (A ∩ B).card)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega))
    have rule (b : I → K) (hb : valid b) :
        admissible t h p T b ↔ ∀ A ∈ pairs o, P A → opp b A := by
      rw [occurs_iff]
      refine ⟨fun H A _ => H A, fun H A hA => ?_⟩
      rcases classify A hA with rfl | rfl | e | e
      · simp
      · exact hb.2
      · exact H A e hA
      · exact (zero_on_compl hb.2).mp (H _ e (hc _ hA))
    let y := (-1 : ℤ) ^ T.card * (eqFiber t h p T 0).card
    by_cases hp : ∃ A ∈ pairs o, P A
    · obtain ⟨A, ha, hA⟩ := hp
      refine ⟨0, fun B => if A = B then y else 0, fun b hb => ?_⟩
      have e : admissible t h p T b ↔ opp b A := (rule b hb).trans
        ⟨fun H => H _ ha hA, fun H B hb' hB => uniq A B hA hB ha hb' ▸ H⟩
      simp [D, e, ha, y]
    · refine ⟨y, fun _ => 0, fun b hb => ?_⟩
      have e := (rule b hb).mpr fun A hA ha => (hp ⟨A, hA, ha⟩).elim
      simp [D, e, y]
  choose c w hw using step
  refine ⟨∑ T, c T, fun A => ∑ T, w T A, fun b hb => ?_⟩
  rw [nflows_expansion, powerset_univ, sum_comm (s := (pairs o).filter (opp b)),
    ← sum_add_distrib]
  exact sum_congr rfl fun T _ => hw T b hb

omit [Fintype I] in
lemma opp2 {i j : I} (h : i ≠ j) (b : I → K) :
    opp b {i,j} ↔ b i + b j = 0 := by simp [opp, h]

lemma form_eval {o : I} {n : (I → K) → ℤ} {c : ℤ} {w : Finset I → ℤ}
    (H : Form o n c w) {b : I → K} (hb : valid b) (i : I)
    (hi : Fintype.card I = 5 ∨ i = o) (S : Finset I) (hs : i ∉ S)
    (eq : ∀ j, b i + b j = 0 ↔ j ∈ S)
    (ctr : ∀ j k, j ≠ k → b j + b k = 0 → Fintype.card I = 5 → j = i ∨ k = i) :
    n b = c + ∑ j ∈ S, w {i,j} := by
  rw [H b hb]
  congr 1
  symm
  apply sum_bij (fun j _ => ({i,j} : Finset I))
  · intro j hj
    have ne : i ≠ j := by grind
    simp [pairs, ne, opp2 ne, eq, hj]
    grind
  · intro a ha b' hb' e
    have m : a ∈ ({i,b'} : Finset I) := e ▸ (by simp : a ∈ ({i,a} : Finset I))
    simp at m
    grind
  · intro A hA
    simp only [mem_filter, pairs, mem_univ, true_and] at hA
    obtain ⟨⟨ha, hc⟩, he⟩ := hA
    obtain ⟨j,k,hjk,rfl⟩ := card_eq_two.mp ha
    rw [opp2 hjk] at he
    have hor : j = i ∨ k = i := by
      simp only [mem_insert, mem_singleton] at hc
      grind
    rcases hor with rfl | rfl
    · exact ⟨k,(eq k).mp he,rfl⟩
    · exact ⟨j,(eq j).mp (by rwa [add_comm]), pair_comm _ _⟩
  · intros; rfl


lemma star (i : I) (S : Finset I) (hs : i ∉ S)
    (d : Fintype.card I = 4 ∧ S.card ≤ 2 ∨
      Fintype.card I = 5 ∧ (S.card = 0 ∨ S.card = 2 ∨ S.card = 3)) :
    ∃ b : I → K, valid b ∧ (∀ j, b i + b j = 0 ↔ j ∈ S) ∧
      ∀ j k, j ≠ k → b j + b k = 0 → Fintype.card I = 5 → j = i ∨ k = i := by
  obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i S).card < (univ : Finset I).card by rw [card_insert_of_notMem hs, card_univ]; omega)
  simp only [mem_insert, not_or] at hk
  let z : K := if Fintype.card I = 4 then 3 - S.card else if S.card = 0 then 1 else 5 - S.card
  let a : K := if Fintype.card I = 5 ∧ S.card = 0 then 1 else 3
  let b (x : I) : K := if x = i then 1 else if x ∈ S then -1 else if x = k then z else a
  have ha : a = 1 ∨ a = 3 := by unfold a; split <;> simp
  have hz : z = 1 ∨ z = 2 ∨ z = 3 := by
    rcases d with ⟨hd,h⟩ | ⟨hd,h⟩
    · interval_cases hS : S.card <;> simp [z, hd, hS] <;> decide
    · rcases h with h|h|h <;> simp [z, hd, h] <;> decide
  have vals (x : I) : b x = 1 ∨ b x = -1 ∨ b x = 2 ∨ b x = 3 := by unfold b; grind
  refine ⟨b, ⟨fun x => ?_, ?_⟩, fun j => ?_, fun j l _ h hd => ?_⟩
  · rcases vals x with e|e|e|e <;> rw [e] <;> decide
  · let U := (univ : Finset I) \ insert k (insert i S)
    have hu : U.card = Fintype.card I - 1 - 1 - S.card := by
      unfold U
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem (by simp [hk]),
        card_insert_of_notMem hs]
      omega
    have h1 : ∑ x ∈ U, b x = U.card • a := by
      rw [← sum_const]
      refine sum_congr rfl fun x hx => ?_
      simp only [U, mem_sdiff, mem_insert] at hx
      unfold b; grind
    have h2 : ∑ x ∈ S, b x = S.card • (-1 : K) := by
      rw [← sum_const]
      exact sum_congr rfl fun x hx => by unfold b; grind
    rw [← sum_sdiff (f := b) (subset_univ (insert k (insert i S))), h1,
      sum_insert (by simp [hk]), sum_insert hs, h2, hu]
    have e : b k = z := by simp [b,hk]
    rw [e, show b i = 1 by simp [b]]
    rcases d with ⟨hd,h⟩ | ⟨hd,h⟩
    · interval_cases hS : S.card <;> simp only [z,a,hd,hS] <;> decide
    · rcases h with h|h|h <;> simp only [z,a,hd,h] <;> decide
  · have H : ∀ x : K, (1 + x = 0 ↔ x = -1) := by decide
    rw [show b i = 1 by simp [b], H]
    have : (1 : K) ≠ -1 ∧ (2 : K) ≠ -1 ∧ (3 : K) ≠ -1 := by decide
    unfold b
    grind
  · by_contra! he
    have h0 : ∀ x y : K, (x = -1 ∨ x = 3) → (y = -1 ∨ y = 3) → x + y ≠ 0 := by decide
    have h1 : ∀ x y : K, (x = -1 ∨ x = 2) → (y = -1 ∨ y = 2) → x + y ≠ 0 := by decide
    have ds : S.card = 0 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases ds with e|e|e
    · simp [b, a, z, hd, card_eq_zero.mp e] at h
      exact (by decide : (1 : K) + 1 ≠ 0) h
    · have ez : z = 3 := by simp only [z,hd,e]; decide
      have ea : a = 3 := by simp [a,hd,e]
      apply h0 _ _ _ _ h <;> unfold b <;> grind
    · have ez : z = 2 := by simp only [z,hd,e]; decide
      have hu : insert k (insert i S) = univ :=
        eq_univ_of_card _ (by rw [card_insert_of_notMem (by simp [hk]), card_insert_of_notMem hs]; omega)
      have all (x : I) : x = k ∨ x = i ∨ x ∈ S := by
        simpa only [mem_insert] using (show x ∈ insert k (insert i S) by rw [hu]; simp)
      apply h1 _ _ _ _ h <;> unfold b <;> grind


def Covered (o : I) (n : (I → K) → ℤ) (w : Finset I → ℤ) : Prop :=
  ∀ b, valid b → 0 < n b → ∃ A ∈ pairs o, w A ≠ 0 ∧ opp b A

lemma cover {o : I} {n : (I → K) → ℤ} {w : Finset I → ℤ}
    (h : Form o n 0 w) : Covered o n w := by
  intro b hb hp
  rw [h b hb, zero_add] at hp
  obtain ⟨A,hA,he⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  exact ⟨A,(mem_filter.mp hA).1,he,(mem_filter.mp hA).2⟩

lemma force {o : I} {n m : (I → K) → ℤ} {w u : Finset I → ℤ} {c : ℤ}
    (hn : Form o n 0 w) (hm : Form o m c u)
    (hd : Fintype.card I = 4 ∨ Fintype.card I = 5)
    (dis : ∀ b, valid b → 0 ≤ n b ∧ (n b = 0 ∨ m b = 0))
    {i j k : I} (hi : Fintype.card I = 5 ∨ i = o) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (hw : w {i,j} ≠ 0) : u {i,j} = -c ∧ u {i,k} = 0 := by
  have eval (S : Finset I) (hs : i ∉ S)
      (ds : S.card + 3 = Fintype.card I ∨ S.card + 2 = Fintype.card I) :
      0 ≤ ∑ l ∈ S, w {i,l} ∧ ((∑ l ∈ S, w {i,l}) = 0 ∨ c + ∑ l ∈ S, u {i,l} = 0) := by
    obtain ⟨b,hb,e,f⟩ := star i S hs (by omega)
    have r := dis b hb
    rwa [form_eval hn hb i hi S hs e f, form_eval hm hb i hi S hs e f, zero_add] at r
  rcases hd with d|d
  · have h1 := eval {j} (by simp [ij]) (by simp [d])
    have h2 := eval {k} (by simp [ik]) (by simp [d])
    have h3 := eval {j,k} (by simp [ij,ik]) (by simp [d,jk])
    simp only [sum_insert (notMem_singleton.mpr jk), sum_singleton] at h1 h2 h3
    omega
  obtain ⟨l,-,hl⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j,k} : Finset I).card < (univ : Finset I).card by simp [ij,ik,jk,d])
  obtain ⟨r,-,hr⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert l {i,j,k} : Finset I).card < (univ : Finset I).card by
       rw [card_insert_of_notMem hl]; simp [ij,ik,jk,d])
  simp only [mem_insert, mem_singleton, not_or] at hl hr
  have a := eval {j,k} (by grind) (by simp [jk,d])
  have b := eval {l,j} (by grind) (by simp [hl,d])
  have f := eval {r,j} (by grind) (by simp [hr,d])
  have g := eval {l,k} (by grind) (by simp [hl,d])
  have h := eval {r,k} (by grind) (by simp [hr,d])
  have q := eval {r,l} (by grind) (by simp [hr,d])
  have x := eval {l,j,k} (by grind) (by simp [hl,jk,d])
  have y := eval {r,j,k} (by grind) (by simp [hr,jk,d])
  have z := eval {r,l,j} (by grind) (by simp [hr,hl,d])
  have t := eval {r,l,k} (by grind) (by simp [hr,hl,d])
  simp [hr,hl,jk] at a b f g h q x y z t
  by_cases neg : w {i,j} < 0
  · omega
  by_cases neg' : w {i,k} < 0
  · omega
  by_cases neg'' : w {i,l} < 0
  · omega
  by_cases neg''' : w {i,r} < 0 <;> omega


lemma meet {o : I} {A B : Finset I} (d : Fintype.card I = 4 ∨ Fintype.card I = 5)
    (a : A ∈ pairs o) (b : B ∈ pairs o) {x : I → K} (hx : valid x)
    (ea : opp x A) (eb : opp x B) : ∃ i ∈ A, i ∈ B ∧ (Fintype.card I = 5 ∨ i = o) := by
  obtain ⟨a1,a2⟩ := (mem_filter.mp a).2
  obtain ⟨b1,b2⟩ := (mem_filter.mp b).2
  rcases d with d|d
  · exact ⟨o,a2.resolve_left (by omega), b2.resolve_left (by omega),.inr rfl⟩
  by_contra H
  have hd := disjoint_left.mpr (show ∀ i ∈ A, i ∉ B from fun i hi hi' =>
    H ⟨i,hi,hi',.inl d⟩)
  obtain ⟨i,he⟩ := card_eq_one.mp (show (univ \ (A ∪ B)).card = 1 by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_disjoint hd]; omega)
  have hs := (zero_on_compl hx.2 (A := A ∪ B)).mpr (by
    rw [sum_union hd, show ∑ j ∈ A, x j = 0 from ea, show ∑ j ∈ B, x j = 0 from eb, zero_add])
  rw [he,sum_singleton] at hs
  exact hx.1 i hs

def realizes (n : (I → K) → ℤ) (A : Finset I) :=
  ∃ b, valid b ∧ 0 < n b ∧ opp b A

set_option maxHeartbeats 1600000 in
lemma separate {o : I} {n m : (I → K) → ℤ} {w u : Finset I → ℤ} {c : ℤ}
    (hn : Form o n 0 w) (hm : Form o m c u)
    (hd : Fintype.card I = 4 ∨ Fintype.card I = 5)
    (dis : ∀ b, valid b → 0 ≤ n b ∧ (n b = 0 ∨ m b = 0))
    (pos : ∃ b, valid b ∧ 0 < n b) (pos' : ∃ b, valid b ∧ 0 < m b)
    (tri : Fintype.card I = 5 → ∃ T : Finset I, T.card = 3 ∧
      ∀ A : Finset I, A.card = 2 → A ⊆ T → realizes n A ∧ realizes m A) :
    ∃ P : Finset (Finset I), P.Nonempty ∧ P ⊆ pairs o ∧
      (∀ A ∈ P, ¬realizes m A) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      ∀ b, valid b → 0 < n b → ∃ A ∈ P, opp b A := by
  let P := (pairs o).filter fun A => w A ≠ 0
  have hit (b) (hb : valid b) (he : 0 < n b) : ∃ A ∈ P, opp b A := by
    obtain ⟨A,a,z,e⟩ := cover hn b hb he
    exact ⟨A,mem_filter.mpr ⟨a,z⟩,e⟩
  obtain ⟨x,hx,px⟩ := pos
  obtain ⟨A,hA,-⟩ := hit x hx px
  have sub : P ⊆ pairs o := filter_subset _ _
  have coeff {A B : Finset I} (a : A ∈ P) (b : B ∈ pairs o)
      (i : I) (ia : i ∈ A) (ib : i ∈ B) (hi : Fintype.card I = 5 ∨ i = o) :
      u B = if A = B then -c else 0 := by
    have split (C) (hc : C ∈ pairs o) (ic : i ∈ C) : ∃ j, i ≠ j ∧ C = {i,j} := by
      obtain ⟨j,k,hjk,rfl⟩ := card_eq_two.mp (mem_filter.mp hc).2.1
      simp at ic
      rcases ic with rfl|rfl
      · exact ⟨k,hjk,rfl⟩
      · exact ⟨j,hjk.symm,pair_comm _ _⟩
    obtain ⟨j,ij,rfl⟩ := split A (sub a) ia
    obtain ⟨k,ik,rfl⟩ := split B b ib
    have hw := (mem_filter.mp a).2
    by_cases e : j = k
    · subst k
      obtain ⟨k,-,hk⟩ := exists_mem_notMem_of_card_lt_card
        (show ({i,j} : Finset I).card < (univ : Finset I).card by rw [card_univ,show ({i,j} : Finset I).card = 2 by simp [ij]]; rcases hd with e|e <;> rw [e] <;> decide)
      simp at hk
      rw [ite_eq_left rfl]
      exact (force hn hm hd dis hi ij (Ne.symm hk.1) (Ne.symm hk.2) hw).1
    · have ne : ({i,j} : Finset I) ≠ {i,k} := by
        intro he
        have : j ∈ ({i,k} : Finset I) := he ▸ (by simp : j ∈ ({i,j} : Finset I))
        simp [e,ij.symm] at this
      rw [ite_eq_right ne]
      exact (force hn hm hd dis hi ij ik e hw).2
  have no (A) (a : A ∈ P) : ¬ realizes m A := by
    rintro ⟨b,hb,hp,he⟩
    rw [hm b hb, sum_eq_single_of_mem A (mem_filter.mpr ⟨sub a,he⟩)] at hp
    · obtain ⟨i,ia,ib,hi⟩ := meet hd (sub a) (sub a) hb he he
      rw [coeff a (sub a) i ia ib hi,ite_eq_left rfl] at hp
      omega
    · intro B hB ne
      obtain ⟨b',eb⟩ := mem_filter.mp hB
      obtain ⟨i,ia,ib,hi⟩ := meet hd (sub a) b' hb he eb
      exact (coeff a b' i ia ib hi).trans (ite_eq_right ne.symm)
  refine ⟨P,⟨A,hA⟩,sub,no,?_,hit⟩
  have cn : c ≠ 0 := by
    intro e
    subst c
    let L (i : I) := ∃ B ∈ P, i ∈ B
    have excl (i : I) (hl : L i) (B : Finset I) (hb : B ∈ pairs o)
        (ib : i ∈ B) (hi : Fintype.card I = 5 ∨ i = o) : u B = 0 := by
      obtain ⟨C,hC,ic⟩ := hl
      simp [coeff hC hb i ic ib hi]
    rcases hd with d|d
    · have lab (B) (hb : B ∈ pairs o) : o ∈ B := (mem_filter.mp hb).2.2.resolve_left (by omega)
      obtain ⟨y,hy,py⟩ := pos'
      obtain ⟨B,b,z,-⟩ := cover hm y hy py
      exact z (excl o ⟨A,hA,lab _ (sub hA)⟩ B b (lab _ b) (.inr rfl))
    obtain ⟨T,ht,H⟩ := tri d
    have different (i j) (it : i ∈ T) (jt : j ∈ T) (ne : i ≠ j) : ¬(L i ↔ L j) := by
      have q : ({i,j} : Finset I) ∈ pairs o := by simp [pairs,d,ne]
      obtain ⟨⟨b,hb,pb,eb⟩,⟨r,hr,pr,er⟩⟩ := H {i,j} (by simp [ne]) (insert_subset it (singleton_subset_iff.mpr jt))
      obtain ⟨C,hC,ec⟩ := hit b hb pb
      obtain ⟨B,hB,z,ez⟩ := cover hm r hr pr
      obtain ⟨k,hk,ck,-⟩ := meet (.inr d) q (sub hC) hb eb ec
      obtain ⟨l,hl,bl,-⟩ := meet (.inr d) q hB hr er ez
      have lk : L k := ⟨C,hC,ck⟩
      have nl : ¬ L l := fun hh => z (excl l hh B hB bl (.inl d))
      simp at hk hl
      grind
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp ht
    exact (different i j (by simp) (by simp) ij) (by
      have := different i k (by simp) (by simp) ik
      have := different j k (by simp) (by simp) jk
      grind)
  intro B b C c' ne
  have aux (i : I) (ib : i ∈ B) (ic : i ∈ C) (hi : Fintype.card I = 5 ∨ i = o) : False := by
    have h1 := coeff b (sub c') i ib ic hi
    have h2 := coeff c' (sub c') i ic ic hi
    rw [ite_eq_right ne] at h1
    rw [ite_eq_left rfl] at h2
    omega
  rcases hd with d|d
  · exact (aux o ((mem_filter.mp (sub b)).2.2.resolve_left (by omega))
      ((mem_filter.mp (sub c')).2.2.resolve_left (by omega)) (.inr rfl)).elim
  exact disjoint_left.mpr fun i ib ic => aux i ib ic (.inl d)

end Port


section Graph
variable {V W E J I : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype J] [Fintype I]

def wt (t h : E → V) (f : E → ℕ) (v : V) :=
  ∑ e, ((if t e = v then f e else 0) + (if h e = v then f e else 0))

def val (p : I → V) (r : I → ℕ) (v : V) := ∑ i, if p i = v then r i else 0

def bits (f g : E → ℕ) := ∀ e, f e ≤ 1 ∧ g e ≤ 1 ∧ 1 ≤ f e + g e

def ok (t h : E → V) (f g : E → ℕ) :=
  bits f g ∧ (∀ v, deg t h v ≤ 3 ∧ wt t h f v % 2 = 0) ∧
    ∑ v, wt t h g v % 2 ≤ 4

def IH (n : ℕ) := ∀ {V E : Type} [Fintype V] [Fintype E] (t h : E → V)
    (f g : E → ℕ), Fintype.card V < n → closed t h → ok t h f g → full t h

def side (t h : E → V) (p : I → V) (f g : E → ℕ) (r _s : I → ℕ) :=
  bits f g ∧ ∀ v, deg t h v + count (fun i => p i = v) ≤ 3 ∧
    (wt t h f v + val p r v) % 2 = 0

def cost (t h : E → V) (p : I → V) (g : E → ℕ) (s : I → ℕ) :=
  ∑ v, (wt t h g v + val p s v) % 2

variable (t h : E → V) (u w : J → W) (p : I → V) (q : I → W)

omit [Fintype V] [Fintype W] in
lemma wtL (f : E → ℕ) (a : J → ℕ) (r : I → ℕ) (v : V) :
    wt (gT t u p) (gH h w q) (Sum.elim f (Sum.elim a r)) (.inl v) =
      wt t h f v + val p r v := by
  simp [wt,val,gT,gH,Fintype.sum_sum_type]

omit [Fintype V] [Fintype W] in
lemma wtR (f : E → ℕ) (a : J → ℕ) (r : I → ℕ) (v : W) :
    wt (gT t u p) (gH h w q) (Sum.elim f (Sum.elim a r)) (.inr v) =
      wt u w a v + val q r v := by
  simp [wt,val,gT,gH,Fintype.sum_sum_type]

lemma ok_glue (f g : E → ℕ) (a b : J → ℕ) (r s : I → ℕ) :
    ok (gT t u p) (gH h w q) (Sum.elim f (Sum.elim a r)) (Sum.elim g (Sum.elim b s)) ↔
    side t h p f g r s ∧ side u w q a b r s ∧ bits r s ∧
      cost t h p g s + cost u w q b s ≤ 4 := by
  simp only [ok, bits, side, cost, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    glue_degL,glue_degR,Fintype.sum_sum_type,wtL,wtR]
  tauto

lemma side_par (g : E → ℕ) (s : I → ℕ) :
    cost t h p g s % 2 = (∑ i, s i) % 2 := by
  have a : ∑ v, wt t h g v = 2 * ∑ e, g e := by
    unfold wt
    rw [sum_comm, two_mul, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp [sum_add_distrib]
  have b : ∑ v, val p s v = ∑ i, s i := by
    unfold val
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => by simp
  unfold cost
  rw [← Finset.sum_nat_mod, sum_add_distrib,a,b]
  omega

lemma factor_par {f g : E → ℕ} {r s : I → ℕ} (hs : side t h p f g r s) :
    (∑ i, r i) % 2 = 0 := by
  rw [← side_par t h p f r, cost, sum_eq_zero (fun v _ => (hs.2 v).2)]
  rfl

lemma refl_cut (A : Finset V) : cut t h (univ \ A) = cut t h A := by
  unfold cut; apply sum_congr rfl; intro e _
  by_cases a : t e ∈ A <;> by_cases b : h e ∈ A <;> simp [a,b]

def hits (p : I → V) (A : Finset V) := count fun i => p i ∈ A

omit [Fintype V] [Fintype W] in
lemma cutL (A : Finset V) :
    cut (gT t u p) (gH h w q) (A.map Function.Embedding.inl) = cut t h A + hits p A := by
  rw [glue_cut]
  simp [cut,hits,count,mem_map]
  rw [card_eq_sum_ones,sum_filter]
  congr!

omit [Fintype V] [Fintype W] in
lemma cutR (A : Finset W) :
    cut (gT t u p) (gH h w q) (A.map Function.Embedding.inr) = cut u w A + hits q A := by
  rw [glue_cut]
  simp [cut,hits,count,mem_map]
  rw [card_eq_sum_ones,sum_filter]
  congr!

def deep (t h : E → V) :=
  ∀ A : Finset V, A.Nonempty → (univ \ A).Nonempty → 2 ≤ cut t h A

def safeCap (u w : J → W) (q : I → W) :=
  ∀ B, cut u w B + hits q B ≠ 1

lemma closedGlue (hd : deep t h) (hs : safeCap u w q) :
    closed (gT t u p) (gH h w q) := by
  intro X
  let A := univ.filter fun v => Sum.inl v ∈ X
  let B := univ.filter fun v => Sum.inr v ∈ X
  by_cases ha : A = ∅
  · have e : X = B.map Function.Embedding.inr := by
      ext x; cases x with
      | inl v =>
        have : v ∉ A := by simp [ha]
        simpa [A] using this
      | inr v => simp [B]
    rw [e,cutR]; exact hs _
  by_cases ha' : univ \ A = ∅
  · have e : univ \ X = (univ \ B).map Function.Embedding.inr := by
      ext x; cases x with
      | inl v =>
        have : v ∉ univ \ A := by simp [ha']
        simpa [A] using this
      | inr v => simp [B]
    rw [← refl_cut]
    have ee : (univ : Finset (V ⊕ W)) \ X = (univ \ B).map Function.Embedding.inr := e
    convert (show cut (gT t u p) (gH h w q) (univ \ X) ≠ 1 by rw [ee,cutR]; exact hs _) using 4
  have hh := hd A (nonempty_iff_ne_empty.mpr ha) (nonempty_iff_ne_empty.mpr ha')
  rw [glue_cut]
  have e : cut t h A =
      count fun e => ¬(Sum.inl (t e) ∈ X ↔ Sum.inl (h e) ∈ X) := by
    simp [cut,A,count]
    congr!
  rw [e] at hh
  omega


lemma starCap {n : ℕ} (ih : IH n) (sz : Fintype.card V + 1 < n)
    {f g : E → ℕ} {r s : I → ℕ} (hr : bits r s)
    (a : side t h p f g r s) (le : cost t h p g s ≤ 4)
    (cl : ∀ X, cut t h X + hits p X ≠ 1) (d : Fintype.card I ≤ 3) :
    ∃ b, valid b ∧ patch t h p b := by
  let z : Empty → Unit := Empty.elim
  let l : Empty → ℕ := Empty.elim
  let y : I → Unit := fun _ => ()
  have comp : side z z y l l r s := by
    refine ⟨(fun e => nomatch e),fun v => ?_⟩
    cases v
    simpa [deg,wt,count,val,y] using And.intro d (factor_par t h p a)
  have price : cost z z y l s = cost t h p g s % 2 := by
    rw [side_par]; simp [cost,wt,val,y]
  have cl' : closed (gT t z p) (gH h z y) := by
    intro X
    have H (U : Finset (V ⊕ Unit)) (hu : Sum.inr () ∉ U) :
        cut (gT t z p) (gH h z y) U ≠ 1 := by
      have ee : U = (univ.filter fun v => Sum.inl v ∈ U).map Function.Embedding.inl := by
        ext x; rcases x with v|⟨⟩ <;> simp [hu]
      rw [ee,cutL]; exact cl _
    by_cases e : Sum.inr () ∈ X
    · rw [← refl_cut]; exact H _ (by simp [e])
    exact H _ e
  have G := ih _ _ _ _ (by rw [Fintype.card_sum,Fintype.card_unit]; exact sz) cl'
    ((ok_glue t h z z p y f g l l r s).mpr ⟨a,comp,hr,by omega⟩)
  obtain ⟨b,hb,hp,-⟩ := (glue_full t h z z p y).mp G
  exact ⟨b,⟨hb,patch_sum hp⟩,hp⟩

def rich (t h : E → V) (p : I → V) (r s : I → ℕ) (k m : ℕ) :=
  ∀ {W J : Type} [Fintype W] [Fintype J] (u w : J → W) (q : I → W) (a b : J → ℕ),
    Fintype.card W < m → side u w q a b r s → cost u w q b s + k ≤ 4 →
    safeCap u w q → ∃ x, valid x ∧ 0 < nflows t h p x ∧ patch u w q x

lemma getRich (ih : IH (Fintype.card V + Fintype.card W)) {f g : E → ℕ} {r s : I → ℕ}
    (hr : bits r s) (a : side t h p f g r s) (dh : deep t h) :
    rich t h p r s (cost t h p g s) (Fintype.card W) := by
  intro Y F _ _ v z y c e sz b k hs
  have G := ih _ _ _ _ (by rw [Fintype.card_sum]; omega) (closedGlue t h v z p y dh hs)
    ((ok_glue t h v z p y f g c e r s).mpr ⟨a,b,hr,by omega⟩)
  obtain ⟨x,hx,hp,hq⟩ := (glue_full t h v z p y).mp G
  exact ⟨x,⟨hx,patch_sum hp⟩,(nflows_pos t h p x).mpr hp, by simpa using patch_neg hq⟩

omit [Fintype W] in
lemma safeOf (H : ∀ v, 2 ≤ count fun i => q i = v) : safeCap u w q := by
  intro B
  rcases eq_empty_or_nonempty B with rfl|⟨v,hv⟩
  · simp [cut,hits,count]
  have := (H v).trans (count_mono (q := fun i => q i ∈ B) (fun i hi => hi.symm ▸ hv))
  unfold hits
  omega

def port (A : Finset I) (i : I) : Bool := decide (i ∈ A)

lemma pv (A : Finset I) (r : I → ℕ) :
    val (port A) r true = ∑ i ∈ A, r i ∧
    val (port A) r false + ∑ i ∈ A, r i = ∑ i, r i := by
  simp only [val,port,decide_eq_true_eq,decide_eq_false_iff_not]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_filter]
  exact ⟨rfl, by simpa using sum_filter_add_sum_filter_not (univ : Finset I) (fun i => i ∉ A) r⟩

omit [Fintype V] in
lemma val_one (q : I → V) (v : V) :
    val q (fun _ => 1) v = count (fun i => q i = v) := by
  unfold val count; congr!

lemma pc (A : Finset I) :
    count (fun i => port A i = true) = A.card ∧
    count (fun i => port A i = false) + A.card = Fintype.card I := by
  simpa [val_one] using pv A (fun _ => 1)

lemma paircap {r s : I → ℕ} {k m : ℕ} (D : rich t h p r s k m)
    (sz : 3 ≤ m) (d : Fintype.card I = 4 ∨ Fintype.card I = 5)
    (fr : (∑ i, r i) % 2 = 0) (gs : (∑ i, s i) % 2 = k % 2)
    (le : k ≤ 4) (A : Finset I) (ha : A.card = 2)
    (ar : (∑ i ∈ A, r i) % 2 = 0)
    (ak : k < 4 ∨ (∑ i ∈ A, s i) % 2 = 0) :
    realizes (nflows t h p) A := by
  let z : Empty → Bool := Empty.elim
  let l : Empty → ℕ := Empty.elim
  obtain ⟨ct,cf⟩ := pc A
  obtain ⟨rt,rf⟩ := pv A r
  obtain ⟨st,sf⟩ := pv A s
  have H : side z z (port A) l l r s := by
    refine ⟨(fun e => nomatch e),fun v => ?_⟩
    cases v <;> simp only [deg,wt,Fintype.sum_empty,zero_add] <;> omega
  have hh : cost z z (port A) l s + k ≤ 4 := by
    simp [cost,wt]; omega
  obtain ⟨x,hx,hp,y,_,hy⟩ := D z z (port A) l l (by simp;omega) H hh
    (safeOf z z (port A) (by intro v; cases v <;> omega))
  refine ⟨x,hx,hp,?_⟩
  simpa [bi,spike,port,← sum_filter,opp] using (hy true).symm

lemma treecap {r s : I → ℕ} {k m : ℕ} (D : rich t h p r s k m)
    (sz : 3 ≤ m) (d : Fintype.card I = 4)
    (fr : (∑ i, r i) % 2 = 0) (gs : (∑ i, s i) % 2 = k % 2)
    (le : k ≤ 4) (A : Finset I) (ha : A.card = 2)
    (ar : (∑ i ∈ A, r i) % 2 ≠ 0 ∨ k ≤ 2) :
    ∃ x, valid x ∧ 0 < nflows t h p x ∧ ¬opp x A := by
  let z : Unit → Bool := fun _ => true
  let l : Unit → Bool := fun _ => false
  let a := (∑ i ∈ A, r i) % 2
  let b := if a = 0 then 1 else (∑ i ∈ A, s i) % 2
  obtain ⟨ct,cf⟩ := pc A
  obtain ⟨rt,rf⟩ := pv A r
  obtain ⟨st,sf⟩ := pv A s
  have H : side z l (port A) (fun _ => a) (fun _ => b) r s := by
    refine ⟨fun _ => ?_,fun v => ?_⟩
    · simp only [b,a]; split <;> omega
    · cases v <;> simp [deg,wt,z,l] <;> omega
  have hh : cost z l (port A) (fun _ => b) s + k ≤ 4 := by
    simp [cost,wt,z,l,b]
    split <;> omega
  obtain ⟨x,hx,hp,y,hn,hy⟩ := D z l (port A) _ _ (by simp;omega) H hh
    (safeOf z l (port A) (by intro v; cases v <;> omega))
  refine ⟨x,hx,hp,fun e => hn () ?_⟩
  have := hy true
  simp [bi,spike,z,l,port] at this
  exact this.trans e


lemma pathcap {r s : I → ℕ} {k m : ℕ} (D : rich t h p r s k m)
    (sz : 4 ≤ m) (d : Fintype.card I = 5)
    (fr : (∑ i, r i) % 2 = 0) (gs : ∀ i, s i = 1)
    (le : k ≤ 3) (A B : Finset I) (ha : A.card = 2) (hb : B.card = 2)
    (ab : Disjoint A B) (ar : (∑ i ∈ A, r i) % 2 ≠ 0) (br : (∑ i ∈ B, r i) % 2 ≠ 0) :
    ∃ x, valid x ∧ 0 < nflows t h p x ∧ ¬opp x A ∧ ¬opp x B := by
  let q' (i : I) : Fin 3 := if i ∈ A then 0 else if i ∈ B then 1 else 2
  let z : Bool → Fin 3 := fun j => if j then 0 else 1
  let l : Bool → Fin 3 := fun _ => 2
  have h0 (i) : q' i = 0 ↔ i ∈ A := by unfold q'; split_ifs <;> grind
  have h1 (i) : q' i = 1 ↔ i ∈ B := by
    have hi : i ∈ A → i ∉ B := fun hi => disjoint_left.mp ab hi
    unfold q'; split_ifs <;> grind
  have pv' (f : I → ℕ) : val q' f 0 = ∑ i ∈ A, f i ∧ val q' f 1 = ∑ i ∈ B, f i ∧
      val q' f 0 + val q' f 1 + val q' f 2 = ∑ i, f i := by
    refine ⟨by simp [val,h0],by simp [val,h1],?_⟩
    unfold val
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    generalize q' i = x; fin_cases x <;> simp
  obtain ⟨e0,e1,e2⟩ := pv' r
  have hc : count (fun i => q' i = 0) = 2 ∧ count (fun i => q' i = 1) = 2 ∧
      count (fun i => q' i = 2) = 1 := by
    have h := pv' (fun _ => 1)
    simp [val_one,ha,hb,d] at h
    omega
  have safe : safeCap z l q' := by
    intro X
    have hi (v) (hv : v ∈ X) : count (fun i => q' i = v) ≤ hits q' X :=
      count_mono fun i he => he.symm ▸ hv
    by_cases x0 : (0 : Fin 3) ∈ X
    · have := hi 0 x0; omega
    by_cases x1 : (1 : Fin 3) ∈ X
    · have := hi 1 x1; omega
    by_cases x2 : (2 : Fin 3) ∈ X
    · simp [cut,z,l,x0,x1,x2]; omega
    · have : X = ∅ := by ext x; fin_cases x <;> simp [x0,x1,x2]
      simp [this,cut,hits,count]
  have H : side z l q' (fun _ => 1) (fun _ => 0) r s := by
    refine ⟨by intro; simp, fun v => ?_⟩
    fin_cases v <;> simp [wt,deg,z,l] <;> omega
  have hh : cost z l q' (fun _ => 0) s + k ≤ 4 := by
    have hs : ∀ v, val q' s v = count (fun i => q' i = v) := by intro v; rw [funext gs]; exact val_one _ _
    simp [cost,wt,Fin.sum_univ_succ,hs,hc]
    omega
  obtain ⟨x,hx,hp,y,hn,hy⟩ := D z l q' _ _ (by simp;omega) H hh safe
  refine ⟨x,hx,hp,fun e => hn true ?_,fun e => hn false ?_⟩
  · have := hy 0
    simp [bi,spike,z,l,h0] at this
    exact this.trans e
  · have := hy 1
    simp [bi,spike,z,l,h1] at this
    exact this.trans e

lemma nonmix {r s : I → ℕ} (hr : bits r s) (d : Fintype.card I = 5) :
    ∃ T : Finset I, T.card = 3 ∧ ∀ A : Finset I, A.card = 2 → A ⊆ T →
      (∑ i ∈ A, r i) % 2 = 0 := by
  let U := univ.filter fun i => r i = 0
  have H : ∃ W : Finset I, 3 ≤ W.card ∧ ∃ a, ∀ i ∈ W, r i = a := by
    by_cases h : 3 ≤ U.card
    · exact ⟨U,h,0,fun i hi => (mem_filter.mp hi).2⟩
    refine ⟨univ \ U, by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega,1,?_⟩
    intro i hi
    have ne : r i ≠ 0 := fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i,e⟩)
    have := hr i; omega
  obtain ⟨W,hw,a,ha⟩ := H
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hw
  refine ⟨T,hc,fun A hA h => ?_⟩
  rw [sum_congr rfl (show ∀ i ∈ A, r i = a from fun i hi => ha i (ht (h hi))),sum_const,hA]
  simp

set_option maxHeartbeats 2000000 in
lemma block {r s : I → ℕ} (hr : bits r s)
    (d : Fintype.card I = 4 ∨ Fintype.card I = 5)
    (fr : (∑ i, r i) % 2 = 0)
    (hs : Fintype.card I = 5 → ∀ i, s i = 1)
    {k l m n : ℕ} (budget : k + l ≤ 4)
    (gs : (∑ i, s i) % 2 = k % 2) (gt : (∑ i, s i) % 2 = l % 2)
    (z : Fintype.card I ≤ m + 1) (y : Fintype.card I ≤ n + 1)
    (L : rich t h p r s k m) (R : rich u w q r s l n)
    (o : I) (dis : ∀ b, valid b → nflows t h p b = 0 ∨ nflows u w q b = 0)
    {a b : Finset I → ℤ} {c : ℤ} (la : Form o (nflows t h p) 0 a)
    (lb : Form o (nflows u w q) c b) : False := by
  have five (dd : Fintype.card I = 5) : k ≤ 3 ∧ l ≤ 3 := by
    have he : (∑ i, s i) = 5 := by simp [hs dd,dd]
    omega
  have tri (dd : Fintype.card I = 5) :
      ∃ T : Finset I, T.card = 3 ∧ ∀ A : Finset I, A.card = 2 → A ⊆ T →
        realizes (nflows t h p) A ∧ realizes (nflows u w q) A := by
    obtain ⟨T,ht,hT⟩ := nonmix hr dd
    have := five dd
    exact ⟨T,ht,fun A ha he => ⟨paircap t h p L (by omega) d fr gs (by omega) A ha (hT A ha he)
      (.inl (by omega)),paircap u w q R (by omega) d fr gt (by omega) A ha (hT A ha he) (.inl (by omega))⟩⟩
  have pos {Y F : Type} [Fintype Y] [Fintype F] (v z' : F → Y) (e : I → Y) {j M : ℕ}
      (D : rich v z' e r s j M) (gj : (∑ i, s i) % 2 = j % 2) (bj : j ≤ 4)
      (M' : Fintype.card I ≤ M + 1) (bj' : Fintype.card I = 5 → j ≤ 3) :
      ∃ x, valid x ∧ 0 < nflows v z' e x := by
    by_cases dd : Fintype.card I = 5
    · obtain ⟨T,ht,hT⟩ := nonmix hr dd
      obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
      obtain ⟨x,hx,px,-⟩ := paircap v z' e D (by omega) d fr gj bj A ha (hT _ ha hA)
        (.inl (by have := bj' dd; omega))
      exact ⟨x,hx,px⟩
    have d4 := d.resolve_right dd
    obtain ⟨A,-,ha⟩ := exists_subset_card_eq
      (show 2 ≤ (univ : Finset I).card by rw [card_univ]; omega)
    by_cases mix : ∃ B : Finset I, B.card = 2 ∧ (∑ i ∈ B, r i) % 2 ≠ 0
    · obtain ⟨B,hB,ne⟩ := mix
      obtain ⟨x,hx,px,-⟩ := treecap v z' e D (by omega) d4 fr gj bj B hB (.inl ne)
      exact ⟨x,hx,px⟩
    by_cases pick : ∃ B : Finset I, B.card = 2 ∧ (∑ i ∈ B, s i) % 2 = 0
    · obtain ⟨B,hB,he⟩ := pick
      obtain ⟨x,hx,px,-⟩ := paircap v z' e D (by omega) d fr gj bj B hB
        (Classical.byContradiction fun hn => mix ⟨B,hB,hn⟩) (.inr he)
      exact ⟨x,hx,px⟩
    obtain ⟨T,-,ht⟩ := exists_subset_card_eq
      (show 3 ≤ (univ : Finset I).card by rw [card_univ]; omega)
    obtain ⟨i,j',l',ij,il,jl,rfl⟩ := card_eq_three.mp ht
    have H (x y : I) (xy : x ≠ y) : (s x + s y) % 2 ≠ 0 := fun eq =>
      pick ⟨{x,y},by simp [xy],by simpa [xy] using eq⟩
    have := H i j' ij; have := H i l' il; have := H j' l' jl
    omega
  obtain ⟨P,⟨A,hA⟩,sub,no,sep,hit⟩ := separate la lb d
    (fun x hx => ⟨nflows_nonneg _ _ _ _,dis x hx⟩)
    (pos t h p L gs (by omega) z fun e => (five e).1)
    (pos u w q R gt (by omega) y fun e => (five e).2) tri
  have mem (B) (hb : B ∈ P) := (mem_filter.mp (sub hb)).2
  have cond (B) (hb : B ∈ P) : (∑ i ∈ B, r i) % 2 ≠ 0 ∨ l = 4 := by
    by_contra! he
    exact no B hb (paircap u w q R (by omega) d fr gt (by omega) B (mem _ hb).1
      he.1 (.inl (by omega)))
  have ha := (mem _ hA).1
  rcases d with dd|dd
  · obtain ⟨x,hx,px,hn⟩ := treecap t h p L (by omega) dd fr gs (by omega) A ha (by
      have := cond A hA; omega)
    obtain ⟨B,hB,he⟩ := hit x hx px
    by_cases e : A = B
    · exact hn (e.symm ▸ he)
    exact disjoint_left.mp (sep A hA B hB e)
      ((mem _ hA).2.resolve_left (by omega)) ((mem _ hB).2.resolve_left (by omega))
  have low := five dd
  have diff (B) (hb : B ∈ P) := (cond B hb).resolve_right (by omega)
  have he : ∃ B : Finset I, B.card = 2 ∧ Disjoint A B ∧ (∑ i ∈ B, r i) % 2 ≠ 0 ∧
      ∀ C ∈ P, C = A ∨ C = B := by
    by_cases e : ∃ B ∈ P, B ≠ A
    · obtain ⟨B,hB,ne⟩ := e
      refine ⟨B,(mem _ hB).1,sep A hA B hB ne.symm,diff _ hB,fun C hC => ?_⟩
      by_contra! nc
      have := card_le_univ ((C ∪ A) ∪ B)
      rw [card_union_of_disjoint (disjoint_union_left.mpr
        ⟨sep C hC B hB nc.2,sep A hA B hB ne.symm⟩),
        card_union_of_disjoint (sep C hC A hA nc.1),(mem _ hC).1,ha,(mem _ hB).1] at this
      omega
    let U := univ \ A
    have hU : U.card = 3 := by simp [U,card_sdiff_of_subset,ha,dd]
    obtain ⟨x,y',z',xy,xz,yz,hxyz⟩ := card_eq_three.mp hU
    exfalso
    have neq (i j : I) (ij : i ≠ j) (hi : i ∈ U) (hj : j ∈ U) : (r i + r j) % 2 ≠ 0 := by
      intro eq
      have hc : ({i,j} : Finset I).card = 2 := by simp [ij]
      obtain ⟨v,hv,pv,ev⟩ := paircap t h p L (by omega) (.inr dd) fr gs (by omega) {i,j} hc
        (by simpa [ij] using eq) (.inl (by omega))
      obtain ⟨B,hB,eb⟩ := hit v hv pv
      have eB : B = A := Classical.byContradiction fun ne => e ⟨_,hB,ne⟩
      subst B
      obtain ⟨t',ht',hct,-⟩ := meet (.inr dd) (sub hA)
        (show ({i,j} : Finset I) ∈ pairs o by simp [pairs,ij,dd]) hv eb ev
      have hh : ({i,j} : Finset I) ⊆ U := insert_subset hi (singleton_subset_iff.mpr hj)
      exact (mem_sdiff.mp (hh hct)).2 ht'
    rw [hxyz] at neq
    have := neq x y' xy (by simp) (by simp)
    have := neq x z' xz (by simp) (by simp)
    have := neq y' z' yz (by simp) (by simp)
    omega
  obtain ⟨B,hB,hd,hm,all⟩ := he
  obtain ⟨x,hx,px,ha',hb'⟩ := pathcap t h p L (by omega) dd fr (hs dd) low.1 A B ha hB hd
    (diff _ hA) hm
  obtain ⟨C,hC,hc⟩ := hit x hx px
  rcases all C hC with rfl|rfl
  · exact ha' hc
  · exact hb' hc


lemma sideDeep (D : Fintype.card I = 4 ∨ Fintype.card I = 5)
    (sz : Fintype.card I ≤ Fintype.card V + 1)
    (low : ∀ A : Finset V, A.Nonempty → 3 ≤ cut t h A + hits p A ∧
      (2 ≤ A.card → 4 ≤ cut t h A + hits p A) ∧
      (Fintype.card I = 5 → 3 ≤ A.card → 5 ≤ cut t h A + hits p A)) :
    deep t h := by
  intro A ha hb
  have h1 := low A ha
  have h2 := low _ hb
  rw [refl_cut] at h2
  have eq : hits p A + hits p (univ \ A) = Fintype.card I := by
    simpa [hits] using count_add_compl (fun i => p i ∈ A)
  have hc := card_sdiff_of_subset (subset_univ A)
  rw [card_univ] at hc
  have := card_pos.mpr ha
  have := card_pos.mpr hb
  omega

omit [Fintype V] in
lemma cut_pair (x y : V) :
    cut t h {x,y} ≤ cut t h {x} + cut t h {y} := by
  unfold cut; rw [← sum_add_distrib]
  apply sum_le_sum; intro e _
  simp only [mem_insert, mem_singleton]
  split_ifs <;> first | decide | grind

omit [Fintype V] in
lemma cut_pair_edge (e : E) (ne : t e ≠ h e) :
    cut t h {t e,h e} + 2 ≤ cut t h {t e} + cut t h {h e} := by
  unfold cut
  rw [← sum_add_distrib]
  generalize eq : t e = x
  generalize eq' : h e = y
  rw [show (2 : ℕ) = ∑ i, if i = e then 2 else 0 by simp,← sum_add_distrib]
  apply sum_le_sum; intro i _
  by_cases hi : i = e
  · subst i
    simp [eq,eq',show x ≠ y by grind,show y ≠ x by grind]
  · simp only [mem_insert,mem_singleton, ite_eq_right hi,add_zero]
    split_ifs <;> first | decide | grind

omit [Fintype V] in
lemma single_le (v : V) : cut t h {v} ≤ deg t h v := by
  apply sum_le_sum; intro i _
  simp only [mem_singleton]
  split_ifs <;> first | decide | grind

lemma single (sz : 4 ≤ Fintype.card V) (lim : ∀ v, deg t h v ≤ 3)
    (low : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card → 4 ≤ cut t h A)
    (x : V) : cut t h {x} = 3 := by
  have pair (v w : V) (ne : v ≠ w) : 4 ≤ cut t h {v,w} := by
    apply low
    · simp [ne]
    · rw [card_sdiff_of_subset (subset_univ _),card_univ,show ({v,w} : Finset V).card = 2 by simp [ne]]
      omega
  obtain ⟨y,-,hy⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < univ.card by rw [card_singleton,card_univ]; omega)
  have h1 := pair y x (notMem_singleton.mp hy)
  have h2 := cut_pair t h y x
  have h3 := (single_le t h y).trans (lim y)
  have h4 := (single_le t h x).trans (lim x)
  have he : 0 < cut t h {x} := by omega
  rw [cut_eq] at he
  obtain ⟨e,he⟩ := card_pos.mp he
  simp only [mem_filter,mem_univ,true_and,mem_singleton] at he
  have hn : t e ≠ h e := by grind
  have h5 := pair _ _ hn
  have h6 := cut_pair_edge t h e hn
  have h7 := (single_le t h (t e)).trans (lim _)
  have h8 := (single_le t h (h e)).trans (lim _)
  by_cases hx : t e = x
  · rw [hx] at h6 h5; omega
  have : h e = x := by grind
  rw [this] at h6 h5; omega

def lower (t h : E → V) (d : ℕ) := ∀ A : Finset V, A.Nonempty → 2 ≤ (univ \ A).card →
  3 ≤ cut t h A ∧ (2 ≤ A.card → 4 ≤ cut t h A) ∧ (d = 5 → 3 ≤ A.card → 3 ≤ (univ \ A).card → 5 ≤ cut t h A)

set_option maxHeartbeats 1000000 in
lemma reduction {f g : E → ℕ} {a b : J → ℕ} {r s : I → ℕ}
    (ih : IH (Fintype.card V + Fintype.card W))
    (good : ok (gT t u p) (gH h w q) (Sum.elim f (Sum.elim a r)) (Sum.elim g (Sum.elim b s)))
    (cl : closed (gT t u p) (gH h w q))
    (d : Fintype.card I ≤ 5)
    (sv : 2 ≤ Fintype.card V ∧ Fintype.card I ≤ Fintype.card V + 1)
    (sw : 2 ≤ Fintype.card W ∧ Fintype.card I ≤ Fintype.card W + 1)
    (hs : Fintype.card I = 5 → ∀ i, s i = 1)
    (prior : 4 ≤ Fintype.card I → lower (gT t u p) (gH h w q) (Fintype.card I)) :
    full (gT t u p) (gH h w q) := by
  obtain ⟨L,R,hr,le⟩ := (ok_glue t h u w p q f g a b r s).mp good
  rw [glue_full]
  by_cases dl : Fintype.card I ≤ 3
  · obtain ⟨x,hx,hL⟩ := starCap t h p ih (by omega) hr L (by omega)
      (fun X => by rw [← cutL t h u w p q]; exact cl _) dl
    obtain ⟨y,hy,hR⟩ := starCap u w q ih (by omega) hr R (by omega)
      (fun X => by rw [← cutR t h u w p q]; exact cl _) dl
    exact ⟨x,hx.1,hL,patch_neg ((small_agree u w q dl hy hx).mp hR)⟩
  have dd : Fintype.card I = 4 ∨ Fintype.card I = 5 := by omega
  have pr := prior (by omega)
  simp only [lower,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_sum] at pr
  have left : deep t h := by
    apply sideDeep t h p dd sv.2
    intro A ha
    have hA := card_le_univ A
    have H := pr (A.map Function.Embedding.inl) ha.map (by rw [card_map]; omega)
    rw [cutL,card_map] at H
    omega
  have right : deep u w := by
    apply sideDeep u w q dd sw.2
    intro A ha
    have hA := card_le_univ A
    have H := pr (A.map Function.Embedding.inr) ha.map (by rw [card_map]; omega)
    rw [cutR,card_map] at H
    omega
  have D : rich t h p r s (cost t h p g s) (Fintype.card W) := getRich t h p (W := W) ih hr L left
  have D' : rich u w q r s (cost u w q b s) (Fintype.card V) := getRich u w q (W := V) (by rw [Nat.add_comm]; exact ih) hr R right
  have fr := factor_par t h p L
  have gs := (side_par t h p g s).symm
  have gt := (side_par u w q b s).symm
  obtain ⟨o,-⟩ := card_pos.mp (show 0 < (univ : Finset I).card by rw [card_univ]; omega)
  obtain ⟨c1,w1,e1⟩ := profile t h p o dd
  obtain ⟨c2,w2,e2⟩ := profile u w q o dd
  by_contra no
  have dis (x) (hx : valid x) : nflows t h p x = 0 ∨ nflows u w q x = 0 := by
    by_contra! bad
    have := nflows_nonneg t h p x
    have := nflows_nonneg u w q x
    exact no ⟨x,hx.1,(nflows_pos _ _ _ _).mp (by omega),patch_neg ((nflows_pos _ _ _ _).mp (by omega))⟩
  obtain ⟨x,hx,h1,h2⟩ := star o ∅ (by simp) (by rw [card_empty]; omega)
  have e := dis x hx
  rw [form_eval e1 hx o (.inr rfl) ∅ (by simp) h1 h2,
      form_eval e2 hx o (.inr rfl) ∅ (by simp) h1 h2] at e
  simp only [sum_empty,add_zero] at e
  rcases e with rfl|rfl
  · exact block t h u w p q hr dd fr hs le gs gt sw.2 sv.2 D D' o dis e1 e2
  exact block u w t h q p hr dd fr hs (by omega) gt gs sv.2 sw.2 D' D o
    (fun x hx => (dis x hx).symm) e2 e1


omit [Fintype V] in
lemma splitWt (S : Finset V) (f : E → ℕ) (v : LVert S ⊕ RVert S) :
    wt (gT (lt t h S) (rt t h S) (lp t h S)) (gH (lh t h S) (rh t h S) (rp t h S))
      (f ∘ sE t h S) v = wt t h f (sV S v) := by
  unfold wt
  apply Fintype.sum_equiv (sE t h S)
  intro e
  have ht := congrFun (splitT t h S) (sE t h S e)
  have hh := congrFun (splitH t h S) (sE t h S e)
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at ht hh
  have inj (x) : x = v ↔ sV S x = sV S v := (sV S).injective.eq_iff.symm
  simp only [Function.comp_apply, inj, ht, hh, flipT, flipH]
  split <;> first | rfl | apply Nat.add_comm

lemma exclude {f g : E → ℕ} (ih : IH (Fintype.card V))
    (cl : closed t h) (good : ok t h f g) (no : ¬ full t h)
    (S : Finset V) (d : cut t h S ≤ 5)
    (sv : 2 ≤ S.card ∧ cut t h S ≤ S.card + 1)
    (sw : 2 ≤ (univ \ S).card ∧ cut t h S ≤ (univ \ S).card + 1)
    (hs : cut t h S = 5 → ∀ e, ¬(t e ∈ S ↔ h e ∈ S) → g e = 1)
    (prior : 4 ≤ cut t h S → lower t h (cut t h S)) : False := by
  let T := gT (lt t h S) (rt t h S) (lp t h S)
  let H := gH (lh t h S) (rh t h S) (rp t h S)
  have G : ok T H (f ∘ sE t h S) (g ∘ sE t h S) := by
    refine ⟨fun i => good.1 _,fun v => ?_,?_⟩
    · have hd : deg T H v = deg t h (sV S v) := by
        exact splitWt t h S (fun _ => 1) v
      rw [hd,splitWt]
      exact good.2.1 _
    · refine le_trans (le_of_eq (Fintype.sum_equiv (sV S) _
        (fun x => wt t h g x % 2) (fun v => congrArg (· % 2) (splitWt t h S g v)))) good.2.2
  have m : Fintype.card (LVert S) + Fintype.card (RVert S) = Fintype.card V :=
    (Fintype.card_sum).symm.trans (Fintype.card_congr (sV S))
  have G' : ok T H (Sum.elim (fun i => f i.val) (Sum.elim (fun i => f i.val) (fun i => f i.val)))
      (Sum.elim (fun i => g i.val) (Sum.elim (fun i => g i.val) (fun i => g i.val))) := by
    have E' (j : E → ℕ) : j ∘ sE t h S =
        Sum.elim (fun i => j i.val) (Sum.elim (fun i => j i.val) (fun i => j i.val)) := by
      funext i; rcases i with i|i|i <;> rfl
    rwa [← E' f,← E' g]
  apply no
  apply (splitFull t h S).mp
  refine reduction _ _ _ _ _ _ (by rwa [m]) G' (fun A => by rw [splitCut]; exact cl _)
    (by rwa [cardX]) (by rwa [cardL,cardX]) (by rwa [cardR,cardX])
    (fun e i => hs (by rwa [cardX] at e) i i.prop) ?_
  rw [cardX]
  intro hd
  have H0 := prior hd
  simp only [lower,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_sum,m] at H0 ⊢
  intro A ha hb
  rw [splitCut]
  have hh := H0 (A.map (sV S).toEmbedding) ha.map (by rwa [card_map])
  rwa [card_map] at hh

lemma shortCut {f g : E → ℕ} (ih : IH (Fintype.card V))
    (cl : closed t h) (good : ok t h f g) (no : ¬ full t h) (sz : 4 ≤ Fintype.card V) :
    lower t h 5 := by
  have low (A : Finset V) (ha : 2 ≤ A.card) (hb : 2 ≤ (univ \ A).card) :
      4 ≤ cut t h A := by
    by_contra! e
    exact exclude t h ih cl good no A (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have h3 (A : Finset V) (ha : A.Nonempty) (hb : 2 ≤ (univ \ A).card) : 3 ≤ cut t h A := by
    have := card_pos.mpr ha
    by_cases eq : A.card = 1
    · obtain ⟨v,rfl⟩ := card_eq_one.mp eq
      exact (single t h sz (fun v => (good.2.1 v).1) low v).ge
    exact le_trans (by decide : 3 ≤ 4) (low A (by omega) hb)
  intro A ha hb
  refine ⟨h3 A ha hb, fun h => low A h hb,fun _ a b => ?_⟩
  have h4 := low A (by omega) hb
  by_contra! y
  apply exclude t h ih cl good no A (by omega) (by omega) (by omega) (by omega)
  exact fun _ X hx hX => ⟨h3 X hx hX, fun j => low X j hX,by omega⟩

end Graph


section Weights
variable {V E : Type} [Fintype E] [Fintype V] (t h : E → V)

def bd (f : E → ℕ) (A : Finset V) :=
  ∑ e, if ¬(t e ∈ A ↔ h e ∈ A) then f e else 0

def divi (y : E → ℤ) (v : V) :=
  ∑ e, ((if t e = v then y e else 0) - (if h e = v then y e else 0))

omit [Fintype V] in
lemma parity (f : E → ℕ) (A : Finset V) :
    (∑ v ∈ A, wt t h f v) % 2 = bd t h f A % 2 := by
  unfold wt bd
  rw [sum_comm,Finset.sum_nat_mod,Finset.sum_nat_mod (univ : Finset E) 2
    (fun e => if ¬(t e ∈ A ↔ h e ∈ A) then f e else 0)]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib]
  by_cases a : t e ∈ A <;> by_cases b : h e ∈ A <;> simp [a,b]
  omega

omit [Fintype V] in
lemma submod (f : E → ℕ) (A B : Finset V) :
    bd t h f (A ∩ B) + bd t h f (A ∪ B) ≤ bd t h f A + bd t h f B := by
  unfold bd; rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum; intro e _
  by_cases a : t e ∈ A <;> by_cases b : h e ∈ A <;>
    by_cases c : t e ∈ B <;> by_cases d : h e ∈ B <;> simp [a,b,c,d]

omit [Fintype V] in
lemma ipar {f : E → ℕ} {y : E → ℤ}
    (hy : ∀ e, y e % 2 = (f e : ℤ) % 2) (v : V) :
    divi t h y v % 2 = (wt t h f v : ℤ) % 2 := by
  unfold divi wt
  rw [Nat.cast_sum, Finset.sum_int_mod,Finset.sum_int_mod (univ : Finset E) 2
    (fun e => ((if t e = v then f e else 0) + (if h e = v then f e else 0) : ℕ))]
  congr 1
  apply sum_congr rfl; intro e _
  have := hy e
  by_cases a : t e = v <;> by_cases b : h e = v <;> simp [a,b] <;> omega

omit [Fintype V] in
lemma flux {y : E → ℤ} {f : E → ℕ} (hf : ∀ e, |y e| ≤ (f e : ℤ)) (A : Finset V) :
    |∑ v ∈ A, divi t h y v| ≤ (bd t h f A : ℤ) := by
  unfold divi bd
  rw [sum_comm,Nat.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro e _
  by_cases a : t e ∈ A <;> by_cases b : h e ∈ A <;> simp [sum_sub_distrib,a,b,hf e]

set_option maxHeartbeats 1500000 in
lemma route (f : E → ℕ) (d : V → ℤ) (sz : ∑ v, d v = 0)
    (par : ∀ v, d v % 2 = (wt t h f v : ℤ) % 2)
    (cutb : ∀ A : Finset V, ∑ v ∈ A, d v ≤ (bd t h f A : ℤ)) :
    ∃ y, (∀ e, |y e| ≤ (f e : ℤ) ∧ y e % 2 = (f e : ℤ) % 2) ∧ divi t h y = d := by
  induction hn : ∑ e, f e using Nat.strong_induction_on generalizing f d with
  | ind n ih =>
  by_cases nz : ∃ e, 0 < f e
  · obtain ⟨e,he⟩ := nz
    let a := t e
    let b := h e
    let g i := f i - (if e = i then 1 else 0)
    have diff (i) : f i = g i + (if e = i then 1 else 0) := by
      unfold g; split <;> grind
    have less : (∑ i, g i) < n := by
      rw [← hn, funext diff, sum_add_distrib]
      simp
    have dg (v) : wt t h f v = wt t h g v +
        ((if a = v then 1 else 0) + (if b = v then 1 else 0)) := by
      have e1 : ∀ i, ((if t i = v then f i else 0) + (if h i = v then f i else 0)) =
          ((if t i = v then g i else 0) + (if h i = v then g i else 0)) +
            (if e = i then ((if a = v then 1 else 0) + (if b = v then 1 else 0)) else 0) := by
        intro i; rw [diff]; by_cases ei : e = i
        · subst i; unfold a b; split_ifs <;> omega
        simp [ei]
      unfold wt; simp_rw [e1]; rw [sum_add_distrib]; simp
    have bg (A) : bd t h f A = bd t h g A + (if ¬(a ∈ A ↔ b ∈ A) then 1 else 0) := by
      have e1 (i) : (if ¬(t i ∈ A ↔ h i ∈ A) then f i else 0) =
          (if ¬(t i ∈ A ↔ h i ∈ A) then g i else 0) +
            (if e = i then (if ¬(a ∈ A ↔ b ∈ A) then 1 else 0) else 0) := by
        rw [diff]; by_cases ei : e = i
        · subst i; unfold a b; simp; split <;> simp
        simp [ei]
      unfold bd; simp_rw [e1]; rw [sum_add_distrib]; simp
    have tight (A : Finset V) : (∑ v ∈ A, d v) % 2 = (bd t h f A : ℤ) % 2 := by
      have hh := parity t h f A
      have eq : (∑ v ∈ A, d v) % 2 = ((∑ v ∈ A, wt t h f v : ℕ) : ℤ) % 2 := by
        rw [Nat.cast_sum,Finset.sum_int_mod,Finset.sum_int_mod A 2 (fun v => (wt t h f v : ℤ))]
        simp_rw [par]
      omega
    let P (x y : V) := ∃ A : Finset V, x ∈ A ∧ y ∉ A ∧ ∑ v ∈ A, d v = (bd t h f A : ℤ)
    have anti : P a b → ¬ P b a := by
      rintro ⟨A,ha,hb,hA⟩ ⟨B,hb',ha',hB⟩
      have u := cutb (A ∪ B)
      have i := cutb (A ∩ B)
      have eq := sum_union_inter (s₁ := A) (s₂ := B) (f := d)
      have sm := submod t h g A B
      simp only [bg,mem_union,mem_inter,ha,hb,ha',hb'] at hA hB u i
      simp at hA hB u i
      omega
    let z : ℤ := if P a b then 1 else -1
    let r v := d v - (if a = v then z else 0) + (if b = v then z else 0)
    have sr : ∑ v, r v = 0 := by simp [r,sum_add_distrib,sum_sub_distrib,sz]
    have pr (v) : r v % 2 = (wt t h g v : ℤ) % 2 := by
      have hh := par v; rw [dg] at hh
      unfold r z; split_ifs at * <;> omega
    have cr (A : Finset V) : ∑ v ∈ A, r v ≤ (bd t h g A : ℤ) := by
      have H := cutb A
      have E := tight A
      have ha : a ∈ A → b ∉ A → ∑ v ∈ A, d v = (bd t h f A : ℤ) → z = 1 :=
        fun aa bb e => ite_eq_left (show P a b from ⟨A,aa,bb,e⟩)
      have hb : b ∈ A → a ∉ A → ∑ v ∈ A, d v = (bd t h f A : ℤ) → z = -1 :=
        fun bb aa e => ite_eq_right (fun he' => anti he' ⟨A,bb,aa,e⟩)
      have hz : z = 1 ∨ z = -1 := by unfold z; split <;> simp
      by_cases aa : a ∈ A <;> by_cases bb : b ∈ A <;>
        simp [r,sum_add_distrib,sum_sub_distrib,bg,aa,bb] at H E ha hb ⊢ <;> omega
    obtain ⟨y,hy,dy⟩ := ih _ less g r sr pr cr rfl
    refine ⟨fun i => y i + if e = i then z else 0,fun i => ?_,?_⟩
    · have h1 := (abs_le.mp (hy i).1)
      have h2 := (hy i).2
      dsimp only; rw [diff,abs_le]; unfold z; split_ifs <;> omega
    · funext v
      have eq (i) : ((if t i = v then y i + (if e = i then z else 0) else 0) -
          (if h i = v then y i + (if e = i then z else 0) else 0)) =
          ((if t i = v then y i else 0) - (if h i = v then y i else 0)) +
            (if e = i then (if a = v then z else 0) - (if b = v then z else 0) else 0) := by
        by_cases hi : e = i
        · subst i; unfold a b; split_ifs <;> omega
        simp [hi]
      unfold divi; simp_rw [eq]; rw [sum_add_distrib]
      rw [show (∑ i, ((if t i = v then y i else 0) - (if h i = v then y i else 0))) = r v from
        congrFun dy v]
      simp [r]
  push Not at nz
  have hz : f = fun _ => 0 := funext fun e => Nat.eq_zero_of_le_zero (nz e)
  subst f
  have hh (v) : d v ≤ 0 := by simpa [bd] using cutb {v}
  have hd := (sum_eq_zero_iff_of_nonpos (fun v _ => hh v)).mp sz
  exact ⟨fun _ => 0, by simp,funext fun v => by simp [divi,hd v (mem_univ _)]⟩


set_option maxHeartbeats 1000000 in
lemma bad {f g : E → ℕ} (okg : ok t h f g) (no : ¬ full t h)
    (d : V → ℤ) (s : ∑ v, d v = 0) (p : ∀ v, d v % 2 = (wt t h g v : ℤ) % 2)
    (hcut : ∀ A : Finset V, ∑ v ∈ A, d v ≤ (bd t h g A : ℤ)) :
    ∃ A : Finset V, ∃ z : ℤ, 3 * (cut t h A : ℤ) < 5 * z ∧ z % 2 = (cut t h A : ℤ) % 2 ∧
      z + bd t h f A ≤ (cut t h A : ℤ) ∧ z + cut t h A ≤
        (∑ v ∈ A, d v) + bd t h f A + bd t h g A := by
  obtain ⟨y,hy,rfl⟩ := route t h g d s p hcut
  let m e := 1 - f e
  let a e := if f e = 0 then y e else 0
  have ab (e) : |a e| ≤ (m e : ℤ) ∧ a e % 2 = (m e : ℤ) % 2 ∧
      |y e - a e| ≤ ((f e + g e - 1 : ℕ) : ℤ) := by
    have := okg.1 e
    have := hy e
    unfold a m; split <;> simp <;> omega
  have wp (v) : divi t h a v % 2 = (deg t h v : ℤ) % 2 := by
    have e : wt t h m v + wt t h f v = deg t h v := by
      unfold wt deg; rw [← sum_add_distrib]
      apply sum_congr rfl; intro i _
      have := okg.1 i; unfold m; split_ifs <;> omega
    have := ipar t h (f := m) (y := a) (fun i => (ab i).2.1) v
    have := (okg.2.1 v).2; omega
  have contra : ¬ ∀ A : Finset V, ∑ v ∈ A, 5 * divi t h a v ≤
      (bd t h (fun _ => 3) A : ℤ) := by
    intro H
    have hz : ∑ v, 5 * divi t h a v = 0 := by
      rw [← mul_sum]; unfold divi; rw [sum_comm]; simp [sum_sub_distrib]
    have hp (v) : 5 * divi t h a v % 2 = (wt t h (fun _ => 3) v : ℤ) % 2 := by
      have hh : wt t h (fun _ => 3) v = 3 * deg t h v := by
        unfold wt deg; rw [mul_sum]
        apply sum_congr rfl; intro i _; split_ifs <;> simp
      have := wp v; omega
    obtain ⟨r,hr,er⟩ := route t h _ _ hz hp H
    apply no
    refine ⟨fun e => (r e : K),fun v => ?_,fun e => ?_⟩
    · have he := congrArg (fun z : ℤ => (z : K)) (congrFun er v)
      change ((divi t h r v : ℤ) : K) = ((5 * divi t h a v : ℤ) : K) at he
      rw [Int.cast_mul,show ((5 : ℤ) : K) = 0 by decide,zero_mul] at he
      rw [← he]
      unfold divi bi
      rw [Int.cast_sum]
      apply sum_congr rfl
      intro i _
      by_cases ht : t i = v <;> by_cases hh : h i = v <;> simp [spike,ht,hh]
    · have := abs_le.mp (hr e).1
      have := (hr e).2
      have HH : r e = -3 ∨ r e = -1 ∨ r e = 1 ∨ r e = 3 := by omega
      change (r e : K) ≠ 0
      rcases HH with HH|HH|HH|HH <;> rw [HH] <;> decide
  push Not at contra
  obtain ⟨A,hA⟩ := contra
  rw [← mul_sum] at hA
  have cap : bd t h (fun _ => 3) A = 3 * cut t h A := by
    unfold bd cut; rw [mul_sum]; apply sum_congr rfl; intros; split <;> simp
  have h1 := flux t h (y := a) (f := m) (fun i => (ab i).1) A
  have h2 := flux t h (y := fun i => y i - a i) (f := fun i => f i + g i - 1)
    (fun i => (ab i).2.2) A
  have hm : bd t h m A + bd t h f A = cut t h A := by
    unfold bd cut; rw [← sum_add_distrib]; apply sum_congr rfl
    intro e _; have := okg.1 e; unfold m; split <;> omega
  have hn : bd t h (fun i => f i + g i - 1) A + cut t h A = bd t h f A + bd t h g A := by
    unfold bd cut; rw [← sum_add_distrib,← sum_add_distrib]; apply sum_congr rfl
    intro e _; have := okg.1 e; dsimp only; split <;> omega
  have eq (v) : divi t h (fun e => y e - a e) v = divi t h y v - divi t h a v := by
    unfold divi; rw [← sum_sub_distrib]; apply sum_congr rfl; intros; dsimp only; split_ifs <;> omega
  simp_rw [eq,sum_sub_distrib] at h2
  have := (abs_le.mp h1).2
  have := (abs_le.mp h2).1
  refine ⟨A,∑ v ∈ A, divi t h a v, by omega,?_,by omega,by omega⟩
  have hh : (∑ v ∈ A, divi t h a v) % 2 = ((∑ v ∈ A, deg t h v : ℕ) : ℤ) % 2 := by
    rw [Nat.cast_sum, Finset.sum_int_mod,Finset.sum_int_mod A 2 (fun v => (deg t h v : ℤ))]
    simp_rw [wp]
  have := parity t h (fun _ => 1) A
  change (∑ v ∈ A, deg t h v) % 2 = cut t h A % 2 at this
  omega


def term (g : E → ℕ) := univ.filter fun v => wt t h g v % 2 = 1

lemma size (g : E → ℕ) (A : Finset V) :
    (A ∩ term t h g).card = ∑ v ∈ A, wt t h g v % 2 := by
  rw [show A ∩ term t h g = A.filter (fun v => wt t h g v % 2 = 1) by ext; simp [term]]
  rw [card_eq_sum_ones,sum_filter]
  apply sum_congr rfl; intros; split <;> omega

lemma parT (g : E → ℕ) (A : Finset V) :
    (A ∩ term t h g).card % 2 = bd t h g A % 2 := by
  rw [size,← Finset.sum_nat_mod,parity]

lemma evenT (g : E → ℕ) : (term t h g).card % 2 = 0 := by
  simpa [bd] using parT t h g univ

omit [Fintype V] in
lemma bd0 (g : E → ℕ) (A : Finset V) : bd t h g A = 0 ↔
    ∀ e, 0 < g e → (t e ∈ A ↔ h e ∈ A) := by
  rw [bd,sum_eq_zero_iff]
  simp only [mem_univ,true_implies]
  apply forall_congr'; intro e; split <;> grind

def adj (f : E → ℕ) (x y : V) := ∃ e, 0 < f e ∧
  ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))

def comp (f : E → ℕ) (x : V) := univ.filter (Relation.ReflTransGen (adj t h f) x)

omit [Fintype E] in
lemma selfC (f : E → ℕ) (x : V) : x ∈ comp t h f x :=
  mem_filter.mpr ⟨mem_univ _,.refl⟩

lemma zeroC (f : E → ℕ) (x : V) : bd t h f (comp t h f x) = 0 := by
  apply (bd0 t h _ _).mpr
  intro e he
  simp only [comp,mem_filter,mem_univ,true_and]
  exact ⟨fun a => .tail a ⟨e,he,.inl ⟨rfl,rfl⟩⟩,fun a => .tail a ⟨e,he,.inr ⟨rfl,rfl⟩⟩⟩

lemma subC {f : E → ℕ} {A : Finset V} (e : bd t h f A = 0) {x} (hA : x ∈ A) :
    comp t h f x ⊆ A := by
  intro y hy
  have r := (mem_filter.mp hy).2
  clear hy
  induction r with
  | refl => exact hA
  | tail _ a ih =>
    obtain ⟨i,hi,b|b⟩ := a
    · rw [← b.2,← (bd0 t h _ _).mp e i hi,b.1]; exact ih
    · rw [← b.2,(bd0 t h _ _).mp e i hi,b.1]; exact ih

lemma sameC {f : E → ℕ} {x y} (a : y ∈ comp t h f x) :
    comp t h f y = comp t h f x := by
  refine Subset.antisymm (subC t h (zeroC t h f x) a) (subC t h (zeroC t h f y) ?_)
  by_contra n
  have z : bd t h f (univ \ comp t h f y) = 0 := by
    rw [bd0]
    intro e he
    simp [(bd0 t h _ _).mp (zeroC t h f y) e he]
  exact (mem_sdiff.mp (subC t h z (mem_sdiff.mpr ⟨mem_univ x,n⟩) a)).2 (selfC t h _ _)

omit [Fintype V] in
lemma modwt {f g q : E → ℕ} (H : ∀ i, q i % 2 = (f i + g i) % 2) (v : V) :
    wt t h q v % 2 = (wt t h f v + wt t h g v) % 2 := by
  unfold wt
  rw [← sum_add_distrib]
  rw [Finset.sum_nat_mod,Finset.sum_nat_mod (univ : Finset E) 2
    (fun i => ((if t i = v then f i else 0) + (if h i = v then f i else 0)) +
      ((if t i = v then g i else 0) + (if h i = v then g i else 0)))]
  congr 1; apply sum_congr rfl
  intro i _
  have := H i
  split_ifs <;> omega

lemma moveT {f g : E → ℕ} (b : bits f g) {x y} (a : y ∈ comp t h f x) :
    ∃ q, bits f q ∧ ∀ v, wt t h q v % 2 =
      (wt t h g v + (if x = v then 1 else 0) + (if y = v then 1 else 0)) % 2 := by
  have r := (mem_filter.mp a).2
  clear a
  induction r with
  | refl =>
    refine ⟨g,b,fun v => ?_⟩; split <;> omega
  | @tail z y _ a ih =>
    obtain ⟨q,hq,e⟩ := ih
    obtain ⟨i,hi,hxy⟩ := a
    let u (j : E) : ℕ := if i = j then 1 else 0
    refine ⟨fun j => (q j + u j) % 2, fun j => ?_,fun v => ?_⟩
    · have := hq j
      unfold u; by_cases eq : i = j
      · subst j; simp only [ite_true]; omega
      simp only [ite_eq_right eq]; omega
    · rw [modwt t h (f := q) (g := u) (fun j => Nat.mod_mod _ _)]
      have hu : wt t h u v = (if z = v then 1 else 0) + (if y = v then 1 else 0) := by
        unfold wt u; rw [sum_eq_single i]
        · rcases hxy with h|h <;> simp [h,add_comm]
        · intro j _ ne; simp [Ne.symm ne]
        · simp
      have := e v
      rw [hu]; split_ifs at * <;> omega

lemma least {α : Type*} (P : α → Prop) (n : α → ℕ) (H : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → n a ≤ n b := by
  have e : ∃ k, ∃ a, P a ∧ n a = k := ⟨_,H.choose,H.choose_spec,rfl⟩
  obtain ⟨a,ha,eq⟩ := Nat.find_spec e
  exact ⟨a,ha,fun b hb => eq.le.trans (Nat.find_min' e ⟨_,hb,rfl⟩)⟩

def sepT (f g : E → ℕ) := ∀ x ∈ term t h g, ∀ y ∈ term t h g,
    y ∈ comp t h f x → x = y

lemma bestT (f : E → ℕ) (hf : ∀ i, f i ≤ 1) (L : V → ℕ) :
    ∃ g, bits f g ∧ sepT t h f g ∧ (∀ q, bits f q → (term t h g).card ≤ (term t h q).card) ∧
      ∀ x ∈ term t h g, ∀ y ∈ comp t h f x, L x ≤ L y := by
  obtain ⟨a,ha,ma⟩ := least (bits f) (fun g => (term t h g).card)
    ⟨fun _ => 1,fun i => ⟨hf i,le_rfl,by simp⟩⟩
  obtain ⟨g,⟨hg,eg⟩,mg⟩ := least (fun g => bits f g ∧ (term t h g).card = (term t h a).card)
    (fun g => ∑ v ∈ term t h g, L v) ⟨a,ha,rfl⟩
  have aux (x) (hx : x ∈ term t h g) (y) (hy : y ∈ comp t h f x) (ne : x ≠ y) :
      y ∉ term t h g ∧ L x ≤ L y := by
    obtain ⟨q,hq,e⟩ := moveT t h hg hy
    have sub : term t h q ⊆ insert y ((term t h g).erase x) := by
      have := (mem_filter.mp hx).2
      intro v hv; have := e v
      simp only [term,mem_filter,mem_univ,true_and,mem_insert,mem_erase] at hv ⊢
      by_cases h1 : x = v
      · subst v; simp [Ne.symm ne] at this; have := (mem_filter.mp hx).2; omega
      by_cases h2 : y = v
      · exact .inl h2.symm
      simp [h1,h2] at this
      exact .inr ⟨Ne.symm h1,by omega⟩
    have m := ma q hq
    have k := card_le_card sub
    have l := card_insert_le y ((term t h g).erase x)
    have c := card_erase_add_one hx
    have hn : y ∉ term t h g := by
      intro h
      rw [insert_eq_of_mem (mem_erase.mpr ⟨ne.symm,h⟩)] at k
      omega
    have u := mg q ⟨hq,by omega⟩
    rw [eq_of_subset_of_card_le sub (by omega),sum_insert (by simp [hn])] at u
    have := add_sum_erase _ L hx
    exact ⟨hn,by omega⟩
  exact ⟨g,hg,fun x hx y hy hC => Classical.byContradiction fun ne =>
    (aux x hx y hC ne).1 hy,fun q hq => eg.le.trans (ma q hq),
    fun x hx y hy => by by_cases ne : x = y; exact ne ▸ le_rfl; exact (aux x hx y hy ne).2⟩


omit [Fintype V] in
lemma wm {a b : E → ℕ} (e : ∀ i, a i ≤ b i) (v : V) : wt t h a v ≤ wt t h b v := by
  apply sum_le_sum; intro i _; have := e i; split_ifs <;> omega

omit [Fintype V] in
lemma wa (a b : E → ℕ) (v : V) :
    wt t h (fun i => a i + b i) v = wt t h a v + wt t h b v := by
  unfold wt; rw [← sum_add_distrib]; apply sum_congr rfl
  intros; dsimp only; split_ifs <;> omega

omit [Fintype V] in
lemma joinwt {a b : E → ℕ} (e : bits a b) (v : V) :
    deg t h v ≤ wt t h a v + wt t h b v := by
  rw [← wa]
  exact wm t h (a := fun _ => 1) (fun i => (e i).2.2) v

lemma ts (g : E → ℕ) : (term t h g).card = ∑ v, wt t h g v % 2 := by
  simpa using size t h g univ

set_option maxHeartbeats 800000 in
lemma coeff3 {f g : E → ℕ} (cub : ∀ v, deg t h v = 3) (okg : ok t h f g)
    (sp : sepT t h f g) :
    ∃ q, ok t h f q ∧ term t h q = term t h g ∧ ∀ v, wt t h q v = 3 → wt t h f v = 0 := by
  obtain ⟨q,⟨oq,eq⟩,mn⟩ := least (fun q => ok t h f q ∧ term t h q = term t h g)
    (fun q => ∑ v, wt t h q v) ⟨g,okg,rfl⟩
  refine ⟨q,oq,eq,fun x hx => ?_⟩
  by_contra badx
  let C := comp t h f x
  let z i := if t i ∈ C then 2 - f i - q i else q i
  have H (v) : wt t h z v + wt t h q v =
      if v ∈ C then 2 * deg t h v - wt t h f v else 2 * wt t h q v := by
    have F (i) := (bd0 t h _ _).mp (zeroC t h f x) i
    by_cases hv : v ∈ C
    · rw [ite_eq_left hv]
      have eqv : wt t h z v + wt t h q v + wt t h f v = 2 * deg t h v := by
        unfold wt deg; rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
        apply sum_congr rfl; intro i _
        have := oq.1 i
        have e : 0 < f i → (t i ∈ C ↔ h i ∈ C) := F i
        unfold z; split_ifs <;> grind
      omega
    · rw [ite_eq_right hv,two_mul]
      congr 1; apply sum_congr rfl; intro i _
      have := oq.1 i
      have e : 0 < f i → (t i ∈ C ↔ h i ∈ C) := F i
      unfold z; split_ifs <;> grind
  have hz (v) : wt t h z v ≤ wt t h q v ∧ wt t h z v % 2 = wt t h q v % 2 := by
    have h1 := H v; rw [cub] at h1
    have h2 := (oq.2.1 v).2
    have h3 := joinwt t h oq.1 v
    have h4 := wm t h (a := f) (b := fun _ => 1) (fun i => (oq.1 i).1) v
    change wt t h f v ≤ deg t h v at h4
    have h5 := cub v
    split at h1
    · rename_i hv
      have hh : wt t h q v % 2 = 1 → x = v := fun h' =>
        sp x (by rw [← eq]; simp [term,hx]) v (by rw [← eq]; simp [term,h']) hv
      by_cases ne : x = v
      · subst v; omega
      have : wt t h q v % 2 ≠ 1 := fun h => ne (hh h)
      omega
    omega
  have hq : term t h z = term t h q := by ext v; simp [term,(hz v).2]
  have oz : ok t h f z := by
    refine ⟨fun i => ?_,oq.2.1,?_⟩
    · have := oq.1 i; unfold z; split <;> omega
    · rw [← ts,hq,ts]; exact oq.2.2
  have u := mn z ⟨oz,hq.trans eq⟩
  apply (not_lt_of_ge u)
  refine sum_lt_sum (fun v _ => (hz v).1) ⟨x,mem_univ _,?_⟩
  have h1 := H x; rw [ite_eq_left (selfC t h f x),cub] at h1; omega

def iso (f : E → ℕ) := univ.filter fun v => wt t h f v = 0

omit [Fintype V] in
lemma wsum (A : Finset V) (a : E → ℕ) :
    ∑ v ∈ A, wt t h a v =
    ∑ i, ((if t i ∈ A then a i else 0) + (if h i ∈ A then a i else 0)) := by
  unfold wt; rw [sum_comm]
  apply sum_congr rfl; intro i _; simp [sum_add_distrib]

set_option maxHeartbeats 800000 in
lemma forest (q : E → ℕ) (b : ∀ i, q i ≤ 1)
    (mn : ∀ u : E → ℕ, (∀ i, u i ≤ q i) → term t h u = ∅ → ∀ i, u i = 0)
    (A : Finset V) (eq : bd t h q A = 0) {x} (hx : x ∈ A) (px : wt t h q x = 3) :
    (A ∩ term t h q).card ≥ ((A.filter fun v => wt t h q v = 3).card * 2) + 2 := by
  let U := A.filter fun v => 0 < wt t h q v
  let B := univ.filter fun i => t i ∈ A ∧ q i = 1
  let w (S : Finset E) i : ℕ := if i ∈ S then 1 else 0
  have edge (i) (hi : i ∈ B) : t i ∈ U ∧ h i ∈ U := by
    obtain ⟨a,e⟩ := (mem_filter.mp hi).2
    have y (v) (hv : t i = v ∨ h i = v) : 0 < wt t h q v := by
      apply sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨i,mem_univ _,?_⟩
      split_ifs <;> grind
    exact ⟨mem_filter.mpr ⟨a,y _ (.inl rfl)⟩,mem_filter.mpr
      ⟨((bd0 t h _ _).mp eq i (by omega)).mp a,y _ (.inr rfl)⟩⟩
  have sub (S) (hs : S ⊆ B) : term t h (w S) ⊆ U := by
    intro v hv
    by_contra H
    have hz : wt t h (w S) v = 0 := by
      apply sum_eq_zero; intro i _
      by_cases hi : i ∈ S
      · have := edge i (hs hi); split_ifs <;> grind
      simp [w,hi]
    simp [term,hz] at hv
  have lt : B.card < U.card := by
    have cs : B.powerset.card < U.powerset.card := by
      let R := U.powerset.erase {x}
      have sm (S) (hS : S ∈ B.powerset) : term t h (w S) ∈ R := by
        refine mem_erase.mpr ⟨fun e => ?_,mem_powerset.mpr (sub _ (mem_powerset.mp hS))⟩
        have := evenT t h (w S); simp [e] at this
      have inj : Set.InjOn (fun S => term t h (w S)) (B.powerset : Set (Finset E)) := by
        intro S hS T hT st
        let u i := (w S i + w T i) % 2
        have le (i) : u i ≤ q i := by
          by_cases h : i ∈ B
          · have := (mem_filter.mp h).2.2; unfold u; omega
          simp [u,w,show i ∉ S from fun a => h (mem_powerset.mp hS a),
            show i ∉ T from fun a => h (mem_powerset.mp hT a)]
        have e : term t h u = ∅ := by
          ext v
          have hv := Finset.ext_iff.mp st v
          have hm := modwt t h (f := w S) (g := w T) (q := u) (fun i => Nat.mod_mod _ _) v
          simp [term] at hv ⊢
          omega
        ext i
        have := mn u le e i
        by_cases a : i ∈ S <;> by_cases c : i ∈ T <;> simp [u,w,a,c] at this ⊢
      exact (card_le_card_of_injOn _ (fun S hS => sm S hS) inj).trans_lt
        (card_erase_lt_of_mem (mem_powerset.mpr (singleton_subset_iff.mpr
          (show x ∈ U by simp [U,hx,px]))))
    rw [card_powerset,card_powerset] at cs
    exact lt_of_not_ge (fun h => cs.not_ge (Nat.pow_le_pow_right (by decide) h))
  have hsum : ∑ v ∈ A, wt t h q v = 2 * B.card := by
    rw [wsum]; unfold B; rw [card_eq_sum_ones,sum_filter,mul_sum]
    apply sum_congr rfl; intro i _
    have := b i; have := (bd0 t h _ _).mp eq i
    split_ifs <;> grind
  have lo : 2 * U.card + (A.filter fun v => wt t h q v = 3).card * 2 ≤
      (∑ v ∈ A, wt t h q v) + (A ∩ term t h q).card := by
    unfold U; rw [size,card_eq_sum_ones,card_eq_sum_ones (s := A.filter _),sum_filter,sum_filter,
      mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum; intro v _; split_ifs <;> omega
  omega


set_option maxHeartbeats 800000 in
lemma branch {f g : E → ℕ} (cub : ∀ v, deg t h v = 3) (G : ok t h f g)
    (high : ∀ v, wt t h g v = 3 → wt t h f v = 0)
    (minf : ∀ a b, ok t h a b → (iso t h f).card ≤ (iso t h a).card)
    (A : Finset V) (eq : bd t h g A = 0) {x} (hx : x ∈ A) (e : wt t h f x = 0) :
    (A ∩ term t h g).card = 4 ∧ ∀ y ∈ A, wt t h f y = 0 → x = y := by
  obtain ⟨q,⟨le,T⟩,mn⟩ := least (fun q => (∀ i, q i ≤ g i) ∧ term t h q = term t h g)
    (fun q => ∑ i, q i) ⟨g,fun _ => le_rfl,rfl⟩
  have sub (i) := (le i).trans (G.1 i).2.1
  have pe (v) : wt t h q v % 2 = wt t h g v % 2 := by
    have := Finset.ext_iff.mp T v; simp [term] at this; omega
  let a i := (f i + (g i - q i)) % 2
  have pa (v) : wt t h a v % 2 = 0 := by
    rw [modwt t h (f := f) (g := fun i => g i - q i) (fun _ => Nat.mod_mod _ _)]
    have hh := wa t h (fun i => g i - q i) q v
    rw [show (fun i => g i - q i + q i) = g from funext fun i => Nat.sub_add_cancel (le i)] at hh
    have := pe v; have := (G.2.1 v).2; omega
  have Ga : ok t h a g := by
    refine ⟨fun i => ?_,fun v => ⟨(G.2.1 v).1,pa v⟩,G.2.2⟩
    have := G.1 i; have := le i; unfold a; omega
  have hsub : iso t h a ⊆ iso t h f := by
    intro v hv
    have z := (mem_filter.mp hv).2
    have := joinwt t h Ga.1 v
    have ub : wt t h g v ≤ deg t h v := wm t h (b := fun _ => 1) (fun i => (G.1 i).2.1) v
    exact mem_filter.mpr ⟨mem_univ _,high v (by have := cub v; omega)⟩
  have same := eq_of_subset_of_card_le hsub (minf a g Ga)
  have hh (v) (h0 : wt t h f v = 0) : wt t h q v = 3 := by
    have hz : v ∈ iso t h a := by rw [same]; simp [iso,h0]
    have ha := (mem_filter.mp hz).2
    have H : wt t h g v ≤ wt t h f v + wt t h a v + wt t h q v := by
      rw [← wa,← wa]
      apply wm; intro i; have := G.1 i; have := le i; unfold a; omega
    have := joinwt t h G.1 v
    have ub : wt t h q v ≤ deg t h v := wm t h (b := fun _ => 1) sub v
    have := cub v; omega
  have hq : bd t h q A = 0 := (bd0 t h _ _).mpr fun i hi => (bd0 t h _ _).mp eq i (hi.trans_le (le i))
  have F := forest t h q sub (by
    intro u hu eu i
    let r j := q j - u j
    have er : term t h r = term t h g := by
      rw [← T]; ext v
      have h0 : v ∉ term t h u := by simp [eu]
      have h1 := wa t h r u v
      have h2 : (fun i => r i + u i) = q := funext fun j => Nat.sub_add_cancel (hu j)
      rw [h2] at h1
      simp [term] at h0 ⊢; omega
    have H := mn r ⟨fun j => (Nat.sub_le _ _).trans (le j),er⟩
    by_contra ne
    exact H.not_gt (sum_lt_sum (fun _ _ => Nat.sub_le _ _) ⟨i,mem_univ _,by
      unfold r; have := hu i; omega⟩)) A hq hx (hh x e)
  rw [T] at F
  have l := (card_le_card (inter_subset_right (s₁ := A) (s₂ := term t h g))).trans
    ((ts t h g).le.trans G.2.2)
  have hx' : x ∈ A.filter (fun v => wt t h q v = 3) := mem_filter.mpr ⟨hx,hh x e⟩
  have := card_pos.mpr ⟨x,hx'⟩
  exact ⟨by omega,fun y hy he => card_le_one.mp (show (A.filter fun v => wt t h q v = 3).card ≤ 1 by omega) x hx' y (mem_filter.mpr ⟨hy,hh y he⟩)⟩

def GoodCut (f g : E → ℕ) (A : Finset V) :=
  cut t h A = 6 ∧ bd t h f A = 2 ∧ bd t h g A = 6

set_option maxHeartbeats 800000 in
lemma obstruction {f g : E → ℕ} (G : ok t h f g) (no : ¬full t h) (cl : closed t h)
    (ih : IH (Fintype.card V)) (P N : Finset V)
    (T : term t h g = P ∪ N) (dis : Disjoint P N) (eq : P.card = N.card)
    (avoid : ∀ A, P ⊆ A → Disjoint N A → 0 < bd t h g A ∨ P.card < 2) :
    P.card = 2 ∧ ∃ A, P ⊆ A ∧ Disjoint N A ∧ GoodCut t h f g A := by
  let d (v : V) : ℤ := (if v ∈ P then 1 else 0) - (if v ∈ N then 1 else 0)
  have sum (A : Finset V) : ∑ v ∈ A, d v = ((P ∩ A).card : ℤ) - (N ∩ A).card := by
    simp [d,sum_sub_distrib,inter_comm]
  have card := G.2.2
  rw [← ts,T,card_union_of_disjoint dis] at card
  have p (v) : d v % 2 = (wt t h g v : ℤ) % 2 := by
    have h1 : v ∈ term t h g ↔ v ∈ P ∨ v ∈ N := by rw [T,mem_union]
    have h2 : v ∈ P → v ∉ N := fun hv => disjoint_left.mp dis hv
    simp [term] at h1; unfold d; by_cases hP : v ∈ P <;> by_cases hN : v ∈ N <;> simp [hP,hN] at h1 h2 ⊢ <;> omega
  have extrem (A : Finset V) (a : 2 ≤ ∑ v ∈ A, d v) :
      P.card = 2 ∧ P ⊆ A ∧ Disjoint N A := by
    rw [sum] at a
    have := card_le_card (inter_subset_left (s₁ := P) (s₂ := A))
    exact ⟨by omega, (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega :
      P.card ≤ (P ∩ A).card))),disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
  have cap (A) : ∑ v ∈ A, d v ≤ (bd t h g A : ℤ) := by
    have hp := parT t h g A
    rw [T,inter_union_distrib_left,card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right),
      inter_comm A P,inter_comm A N] at hp
    have u := card_le_card (inter_subset_left (s₁ := P) (s₂ := A))
    by_contra! e
    have HH := sum A
    obtain ⟨a,b,c⟩ := extrem A (by omega)
    have := avoid A b c; omega
  obtain ⟨A,z,lt,par,upper,w⟩ := bad t h G no d (by rw [sum]; simp [eq]) p cap
  have hh : bd t h g A ≤ cut t h A := by
    apply sum_le_sum; intro i _; have := G.1 i; split <;> omega
  have dig := sum A
  have sub := card_le_card (inter_subset_left (s₁ := P) (s₂ := A))
  have := cl A
  obtain ⟨hP,ha,hb⟩ := extrem A (by omega)
  have ha' := card_le_card ha
  have hb' := card_le_card (show N ⊆ univ \ A from fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hb hi⟩)
  have sz := card_le_univ (term t h g)
  rw [T,card_union_of_disjoint dis] at sz
  have low := (shortCut t h ih cl G no (by omega) A (card_pos.mp (by omega)) (by omega)).2.1 (by omega)
  exact ⟨hP,A,ha,hb,by unfold GoodCut; omega⟩

lemma fourT {f g : E → ℕ} (G : ok t h f g) (no : ¬full t h) (cl : closed t h)
    (ih : IH (Fintype.card V)) : (term t h g).card = 4 := by
  have := evenT t h g
  have le := G.2.2
  rw [← ts] at le
  by_contra ne
  by_cases z : (term t h g).card = 0
  · have H := obstruction t h G no cl ih ∅ ∅ (by simp [card_eq_zero.mp z]) (by simp)
      rfl (by simp)
    simp at H
  obtain ⟨i,j,ij,e⟩ := card_eq_two.mp (show (term t h g).card = 2 by omega)
  have H := obstruction t h G no cl ih {i} {j} (by simp [e]) (by simp [ij]) (by simp) (by simp)
  simp at H


def nb (a : E → ℕ) (x y : V) := ∑ i, ((if t i = x ∧ h i = y then a i else 0) +
    (if h i = x ∧ t i = y then a i else 0))

def disk (f : E → ℕ) (x : V) := insert x (univ.filter fun y => 0 < nb t h f x y)

lemma nsum (a : E → ℕ) (x : V) : ∑ y, nb t h a x y = wt t h a x := by
  unfold nb wt; rw [sum_comm]
  apply sum_congr rfl; intro i _
  by_cases hx : t i = x <;> by_cases hy : h i = x <;> simp [hx,hy,sum_add_distrib]

omit [Fintype V] in
lemma nsym (a : E → ℕ) (x y : V) : nb t h a x y = nb t h a y x := by
  unfold nb; apply sum_congr rfl; intro i _; simp [and_comm,add_comm]

omit [Fintype V] in
lemma nm {a b : E → ℕ} (H : ∀ i, a i ≤ b i) (x y : V) :
    nb t h a x y ≤ nb t h b x y := by
  apply sum_le_sum; intro i _; have := H i; split_ifs <;> omega

omit [Fintype V] in
lemma nbr {a : E → ℕ} {x y : V} (H : 0 < nb t h a x y) : adj t h a x y := by
  by_contra e
  apply H.ne'
  unfold nb
  apply sum_eq_zero; intro i _
  unfold adj at e
  split_ifs <;> grind

omit [Fintype V] in
lemma expand (x : V) (A : Finset V) (hx : x ∉ A) :
    cut t h (insert x A) + 2 * ∑ y ∈ A, nb t h (fun _ => 1) x y =
      cut t h A + cut t h {x} := by
  unfold cut nb
  rw [sum_comm (s := A),mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [sum_add_distrib]
  by_cases a : t i = x <;> by_cases b : h i = x <;>
    by_cases c : t i ∈ A <;> by_cases d : h i ∈ A <;> simp [a,b,c,d,hx]

lemma unitNb (sz : 4 ≤ Fintype.card V) (sg : ∀ x, cut t h {x} = 3)
    (lo : lower t h 5) (dg : ∀ v, deg t h v = 3) (x y) :
    nb t h (fun _ => 1) x y ≤ 1 ∧ (x = y → nb t h (fun _ => 1) x y = 0) := by
  by_cases xy : x = y
  · subst y
    have e : cut t h {x} + nb t h (fun _ => 1) x x = deg t h x := by
      unfold cut nb deg; rw [← sum_add_distrib]; apply sum_congr rfl
      intro i _; by_cases a : t i = x <;> by_cases b : h i = x <;> simp [a,b]
    rw [sg,dg] at e; omega
  have ha : ({x,y} : Finset V).card = 2 := by simp [xy]
  have h1 := (lo {x,y} (by simp) (by rw [card_sdiff_of_subset (subset_univ _),card_univ,ha]; omega)).2.1 ha.ge
  have h2 := expand t h x {y} (by simp [xy])
  rw [sum_singleton,sg,sg] at h2; exact ⟨by omega,fun e => (xy e).elim⟩

lemma diskS (f : E → ℕ) (x) : disk t h f x ⊆ comp t h f x := by
  intro y hy
  rcases mem_insert.mp hy with rfl|a
  · exact selfC _ _ _ _
  exact mem_filter.mpr ⟨mem_univ _,.single (nbr t h (mem_filter.mp a).2)⟩

lemma diskSize {f : E → ℕ} (hf : ∀ i, f i ≤ 1)
    (un : ∀ x y, nb t h (fun _ => 1) x y ≤ 1 ∧ (x = y → nb t h (fun _ => 1) x y = 0))
    (x) : (disk t h f x).card = wt t h f x + 1 := by
  have h1 := (nm t h (b := fun _ => 1) hf x x).trans_eq ((un x x).2 rfl)
  unfold disk
  rw [card_insert_of_notMem (by simp [show nb t h f x x = 0 by omega]),card_eq_sum_ones,sum_filter,
    ← nsum]
  congr 1
  apply sum_congr rfl; intro y _
  have := (nm t h (b := fun _ => 1) hf x y).trans (un x y).1
  split <;> omega

def sealed (g : E → ℕ) (S : Finset V) := ∀ i, ¬(t i ∈ S ↔ h i ∈ S) → g i = 1

omit [Fintype V] in
lemma sealed_iff {g : E → ℕ} (le : ∀ i, g i ≤ 1) (S : Finset V) :
    sealed t h g S ↔ bd t h g S = cut t h S := by
  constructor
  · intro H; unfold bd cut; apply sum_congr rfl; intro i _; split; exact H _ (by assumption); rfl
  · intro eq i he
    by_contra ne
    have : bd t h g S < cut t h S := by
      apply sum_lt_sum
      · intro j _; have := le j; split <;> omega
      · exact ⟨i,mem_univ _,by rw [ite_eq_left he,ite_eq_left he]; have := le i; omega⟩
    omega

omit [Fintype V] in
lemma sealedDisk {f g : E → ℕ} (G : bits f g) (x : V) (dx : deg t h x = 3) (df : wt t h f x = 2)
    (dg : wt t h g x = 1) (A : Finset V) (sa : sealed t h g A) (hx : x ∈ A) :
    ∀ y, 0 < nb t h f x y → y ∈ A := by
  have eq (i) : f i + g i = 1 ∨ ¬(t i = x ∨ h i = x) := by
    by_contra! hn
    have e : deg t h x < wt t h f x + wt t h g x := by
      rw [← wa]; apply sum_lt_sum
      · intro j _; have := G j; dsimp only; split_ifs <;> omega
      · have := G i; exact ⟨i,mem_univ _,by split_ifs <;> grind⟩
    omega
  intro y hy
  obtain ⟨i,hi,hxy⟩ := nbr t h hy
  have := eq i
  by_contra n
  have hh := sa i (by grind)
  grind


def near (f : E → ℕ) (x u : V) := ∃ v ∈ disk t h f u, 0 < nb t h (fun _ => 1) x v

def load (f : E → ℕ) (x u : V) := ∑ v ∈ comp t h f u, nb t h (fun _ => 1) x v

structure Data (f g : E → ℕ) : Prop where
  G : ok t h f g
  cl : closed t h
  ih : IH (Fintype.card V)
  no : ¬ full t h
  dg : ∀ v, deg t h v = 3
  sg : ∀ v, cut t h {v} = 3
  sz : 4 ≤ Fintype.card V
  lo : lower t h 5
  sp : sepT t h f g
  high : ∀ v, wt t h g v = 3 → wt t h f v = 0
  mf : ∀ a b, ok t h a b → (iso t h f).card ≤ (iso t h a).card
  best : ∀ x, wt t h f x = 0 → ∀ u ∈ term t h g, near t h f x u →
    ∀ v ∈ comp t h f u, near t h f x v

variable {t h} {f g : E → ℕ}

lemma Data.four (D : Data t h f g) : (term t h g).card = 4 :=
  fourT t h D.G D.no D.cl D.ih

lemma Data.one (D : Data t h f g) {x y} (hx : wt t h f x = 0) (hy : wt t h f y = 0) :
    x = y :=
  (branch t h D.dg D.G D.high D.mf univ (by simp [bd]) (mem_univ x) hx).2 y (mem_univ y) hy

lemma Data.apart (D : Data t h f g) {x y} (hx : x ∈ term t h g)
    (hy : y ∈ term t h g) (ne : x ≠ y) : Disjoint (comp t h f x) (comp t h f y) := by
  apply disjoint_left.mpr
  intro i hi hj
  apply ne; apply D.sp x hx y hy
  rw [← sameC t h hi,sameC t h hj]; exact selfC _ _ _ _

lemma Data.disk (D : Data t h f g) {x} (hx : x ∈ term t h g)
    (px : wt t h f x ≠ 0) :
    (disk t h f x).card = 3 ∧ 4 ≤ (comp t h f x).card ∧
    ∀ S, sealed t h g S → x ∈ S → disk t h f x ⊆ S := by
  have le (i) := (D.G.1 i).1
  have a : wt t h f x ≤ 3 := (wm t h (b := fun _ => 1) le x).trans_eq (D.dg x)
  have b : wt t h g x ≤ 3 := (wm t h (b := fun _ => 1) (fun i => (D.G.1 i).2.1) x).trans_eq (D.dg x)
  have df : wt t h f x = 2 := by have := (D.G.2.1 x).2; omega
  have hg := (mem_filter.mp hx).2
  have e : wt t h g x = 1 := by have := D.high x; omega
  have card := diskSize t h le (unitNb t h D.sz D.sg D.lo D.dg) x
  rw [df] at card
  refine ⟨card,?_, fun S hs hX => insert_subset hX (fun y hy =>
    sealedDisk t h D.G.1 x (D.dg x) df e S hs hX y (mem_filter.mp hy).2)⟩
  let C := comp t h f x
  have hC : 3 ≤ C.card := card.ge.trans (card_le_card (diskS t h f x))
  have sub : (term t h g).erase x ⊆ univ \ C := fun v hv =>
    mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_erase.mp hv).1
      (D.sp x hx v (mem_erase.mp hv).2 h).symm⟩
  have l := card_le_card sub
  have := card_erase_add_one hx
  have := D.four
  have low := (D.lo C (card_pos.mp (by omega)) (by omega)).2.2 rfl hC (by omega)
  have up : cut t h C + ∑ v ∈ C, wt t h f v ≤ ∑ v ∈ C, deg t h v := by
    rw [wsum,show (∑ v ∈ C,deg t h v) = ∑ v ∈ C,wt t h (fun _ => 1) v by rfl,wsum]
    unfold cut; rw [← sum_add_distrib]; apply sum_le_sum; intro i _
    have : 0 < f i → (t i ∈ C ↔ h i ∈ C) := (bd0 t h _ _).mp (zeroC t h f x) i
    have := le i; split_ifs <;> grind
  have wt2 (v) (hv : v ∈ C) : wt t h f v = 2 := by
    have l : wt t h f v ≤ 3 := (wm t h (b := fun _ => 1) le v).trans_eq (D.dg v)
    have := (D.G.2.1 v).2
    have n : wt t h f v ≠ 0 := by
      intro he
      have a := joinwt t h D.G.1 v
      have b : wt t h g v ≤ 3 :=
        (wm t h (b := fun _ => 1) (fun i => (D.G.1 i).2.1) v).trans_eq (D.dg v)
      have := D.dg v
      have eq := D.sp x hx v (mem_filter.mpr ⟨mem_univ _,by omega⟩) hv
      exact px (eq.symm ▸ he)
    omega
  rw [sum_congr rfl wt2,sum_congr rfl (fun i _ => D.dg i),sum_const,sum_const] at up
  simp only [smul_eq_mul] at up
  change 4 ≤ C.card; omega

lemma Data.far (D : Data t h f g) {x u} (hx : wt t h f x = 0)
    (hu : u ∈ term t h g) (pu : wt t h f u ≠ 0) (l : load t h f x u ≤ 1) :
    ¬ near t h f x u := by
  intro H
  obtain ⟨v,hv,ev⟩ := H
  have vc := diskS t h f u hv
  have S : comp t h f u ⊆ WO.disk t h f v := by
    intro a ha
    obtain ⟨b,hb,eb⟩ := D.best x hx u hu ⟨v,hv,ev⟩ a ha
    have bc := diskS t h f a hb
    rw [sameC t h ha] at bc
    have eq : b = v := by
      by_contra ne
      have h := sum_le_sum_of_subset (s := ({b,v} : Finset V))
        (f := fun y => nb t h (fun _ => 1) x y) (insert_subset bc (singleton_subset_iff.mpr vc))
      rw [sum_insert (by simp [ne]),sum_singleton] at h
      unfold load at l; omega
    subst b
    rcases mem_insert.mp hb with rfl|e
    · simp [WO.disk]
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,by rw [nsym]; exact (mem_filter.mp e).2⟩)
  have h1 := (D.disk hu pu).2.1.trans (card_le_card S)
  rw [diskSize t h (fun i => (D.G.1 i).1) (unitNb t h D.sz D.sg D.lo D.dg)] at h1
  have l' : wt t h f v ≤ 3 := (wm t h (b := fun _ => 1) (fun i => (D.G.1 i).1) v).trans_eq (D.dg v)
  have := (D.G.2.1 v).2; omega

lemma Data.sm (D : Data t h f g) {A} (s : sealed t h g A)
    (ha : cut t h A ≤ 5) (hc : 4 ≤ (univ \ A).card) : A.card ≤ 3 := by
  by_contra! e
  apply exclude t h D.ih D.cl D.G D.no A ha (by omega) (by omega) (fun _ => s)
  intro i
  by_cases dd : cut t h A = 5
  · rw [dd]; exact D.lo
  intro S hs hS
  have hh := D.lo S hs hS
  exact ⟨hh.1,hh.2.1,by omega⟩


lemma Data.shut (D : Data t h f g) {A} (hA : GoodCut t h f g A) : sealed t h g A :=
  (WO.sealed_iff t h (fun i => (D.G.1 i).2.1) _).mpr (hA.2.2.trans hA.1.symm)

set_option maxHeartbeats 1600000 in
lemma Data.two (D : Data t h f g) {x y Q R}
    (hx : x ∈ term t h g) (hy : y ∈ term t h g) (a : x ∈ Q) (b : y ∈ R)
    (dis : Disjoint Q R) (s : sealed t h g Q) (r : sealed t h g R)
    (l : cut t h Q ≤ 5) (k : cut t h R ≤ 5) (G : GoodCut t h f g (Q ∪ R))
    (out : 3 ≤ (univ \ (Q ∪ R)).card)
    (far : wt t h f x = 0 → ¬near t h f x y)
    (far' : wt t h f y = 0 → ¬near t h f y x) : False := by
  wlog yn : wt t h f y ≠ 0 generalizing x y Q R
  · push Not at yn
    rw [union_comm] at G out
    exact this hy hx b a dis.symm r s k l G out far' far
      (fun e => disjoint_left.mp dis (D.one e yn ▸ a) b)
  have ne : x ≠ y := fun e => disjoint_left.mp dis (e ▸ a) b
  have o := card_sdiff_of_subset (subset_univ (Q ∪ R))
  rw [card_union_of_disjoint dis,card_univ] at o
  have q := card_pos.mpr ⟨_,a⟩
  have w := card_pos.mpr ⟨_,b⟩
  have c := D.sm s l (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  have d := D.sm r k (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  obtain ⟨yd,yc,ys⟩ := D.disk hy yn
  have ye := eq_of_subset_of_card_le (ys R r b) (by omega)
  have rr : R.card = 3 := by rw [← ye,yd]
  by_cases xn : wt t h f x = 0
  · have y0 : ∀ v ∈ R, nb t h (fun _ => 1) x v = 0 := by
      intro v hv
      exact Nat.eq_zero_of_not_pos fun h => far xn ⟨v,ye.symm ▸ hv,h⟩
    have u : sealed t h g {x} := by
      intro i hi
      have z := sum_eq_zero_iff.mp (show ∑ i, ((if t i = x then f i else 0) +
        (if h i = x then f i else 0)) = 0 from xn) i (mem_univ _)
      simp only [mem_singleton] at hi
      have := D.G.1 i; split_ifs at z <;> grind
    let A := Q.erase x
    have sa : sealed t h g A := by
      intro i he; by_contra n
      have := not_not.mp (mt (s i) n); have := not_not.mp (mt (u i) n)
      simp only [A,mem_erase,mem_singleton] at *; tauto
    have sr : sealed t h g (A ∪ R) := by
      intro i he; by_contra n
      exact he (by simp [not_not.mp (mt (sa i) n),not_not.mp (mt (r i) n)])
    have hd := dis.mono_left (erase_subset x Q)
    have hn : x ∉ R := disjoint_left.mp dis a
    have p1 := expand t h x A (notMem_erase _ _)
    have p2 := expand t h x (A ∪ R) (by simp [A,hn])
    have ee : insert x A = Q := insert_erase a
    rw [ee,D.sg] at p1
    rw [← insert_union,ee,G.1,sum_union hd,sum_eq_zero y0,add_zero,D.sg] at p2
    have card : A.card + 1 = Q.card := card_erase_add_one a
    have ca : cut t h A ≤ 2 * A.card := by
      have hsum : bd t h g A ≤ ∑ v ∈ A, wt t h g v := by
        rw [wsum]; apply sum_le_sum; intro i _; split_ifs <;> grind
      rw [(WO.sealed_iff t h (fun i => (D.G.1 i).2.1) A).mp sa] at hsum
      refine hsum.trans ?_
      rw [mul_comm,← smul_eq_mul,← sum_const]
      apply sum_le_sum; intro v hv
      have ub : wt t h g v ≤ 3 :=
        (wm t h (b := fun _ => 1) (fun i => (D.G.1 i).2.1) v).trans_eq (D.dg v)
      have h3 : wt t h g v ≠ 3 := fun e => (mem_erase.mp hv).1 (D.one (D.high v e) xn)
      omega
    have low := D.lo Q ⟨x,a⟩ (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
    have cr : (A ∪ R).card = A.card + R.card := card_union_of_disjoint hd
    have hc : 4 ≤ (univ \ (A ∪ R)).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega
    have lc := D.lo (A ∪ R) ⟨y,mem_union_right _ b⟩ (by omega)
    have sm := D.sm sr
    simp only [A] at p1 p2 ca cr card hc lc sm
    omega
  obtain ⟨xd,xc,xs⟩ := D.disk hx xn
  have xe := eq_of_subset_of_card_le (xs Q s a) (by omega)
  let C := comp t h f x
  have hC := zeroC t h f x
  have sq : Q ⊆ C := xe ▸ diskS t h f x
  have dr : Disjoint C R := (D.apart hx hy ne).mono_right (ye ▸ diskS t h f y)
  have eq : bd t h f Q + bd t h f R = bd t h f (Q ∪ R) := by
    unfold bd; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    have h1 : 0 < f i → (t i ∈ C ↔ h i ∈ C) := (bd0 t h _ _).mp hC i
    have h2 : ∀ v ∈ R, v ∉ C := fun _ hv => disjoint_left.mp dr.symm hv
    simp only [mem_union]; split_ifs <;> grind
  have pos (v) (S : Finset V) (hv : v ∈ S) (hs : S.card ≤ 3) (hc : 4 ≤ (comp t h f v).card) :
      2 ≤ bd t h f S := by
    have e : bd t h f S ≠ 0 := fun he => by have := card_le_card (subC t h he hv); omega
    have p := parity t h f S
    rw [Finset.sum_nat_mod,sum_eq_zero (fun v _ => (D.G.2.1 v).2)] at p
    omega
  have := pos x Q a c xc; have := pos y R b d yc; have := G.2.1; omega


def safe (t h : E → V) (f : E → ℕ) (x y : V) :=
  (wt t h f x = 0 → ¬near t h f x y) ∧ (wt t h f y = 0 → ¬near t h f y x)

set_option maxHeartbeats 2000000 in
lemma Data.cross (D : Data t h f g) {A B : Finset V} {x y z w : V}
    (a : GoodCut t h f g A) (b : GoodCut t h f g B)
    (T : term t h g = {x,y,z,w}) (ax : x ∈ A) (bx : x ∈ B)
    (ay : y ∈ A) (by' : y ∉ B) (az : z ∉ A) (bz : z ∈ B) (aw : w ∉ A) (bw : w ∉ B)
    (xy : safe t h f x y) (xz : safe t h f x z)
    (wy : safe t h f w y) (wz : safe t h f w z) : False := by
  let P := A ∩ B
  let Q := A \ B
  let R := B \ A
  let S := (univ : Finset V) \ (A ∪ B)
  have s1 := D.shut a; have s2 := D.shut b
  have sa : sealed t h g P ∧ sealed t h g Q ∧ sealed t h g R ∧ sealed t h g S := by
    refine ⟨?_,?_,?_,?_⟩ <;> intro i he <;> by_contra n <;>
      exact he (by simp [P,Q,R,S,not_not.mp (mt (s1 i) n),not_not.mp (mt (s2 i) n)])
  have odd (U) (s : sealed t h g U) (u : V) (e : U ∩ term t h g = {u}) :
      cut t h U % 2 = 1 := by
    rw [← (WO.sealed_iff t h (fun i => (D.G.1 i).2.1) _).mp s,← parT,e]; rfl
  have o1 := odd P sa.1 x (by rw [T]; ext v; simp [P]; grind)
  have o2 := odd Q sa.2.1 y (by rw [T]; ext v; simp [Q]; grind)
  have o3 := odd R sa.2.2.1 z (by rw [T]; ext v; simp [R]; grind)
  have o4 := odd S sa.2.2.2 w (by rw [T]; ext v; simp [S]; grind)
  have sub (U W) : cut t h (U ∩ W) + cut t h (U ∪ W) ≤ cut t h U + cut t h W :=
    submod t h (fun _ => 1) U W
  have l1 : cut t h P + cut t h S ≤ 12 := by
    unfold S; rw [refl_cut]; have := sub A B; rw [a.1,b.1] at this; exact this
  have l2 : cut t h Q + cut t h R ≤ 12 := by
    have e := sub A (univ \ B)
    rw [refl_cut,← refl_cut t h (A ∪ _),a.1,b.1,show A ∩ (univ \ B) = Q by ext; simp [Q],
      show univ \ (A ∪ (univ \ B)) = R by ext; simp [R,and_comm]] at e
    exact e
  have out (U : Finset V) (s : sealed t h g U) (i j) (hi : i ∈ term t h g)
      (hj : j ∈ term t h g) (ne : i ≠ j) (iu : i ∈ U) (ju : j ∈ U) : 3 ≤ U.card := by
    by_cases e : wt t h f i = 0
    · have hh := D.disk hj (fun h => ne (D.one e h))
      exact hh.1.ge.trans (card_le_card (hh.2.2 U s ju))
    have hh := D.disk hi e
    exact hh.1.ge.trans (card_le_card (hh.2.2 U s iu))
  have cp (U) (gU : GoodCut t h f g U) : GoodCut t h f g (univ \ U) := by
    have e (r : E → ℕ) : bd t h r (univ \ U) = bd t h r U := by
      unfold bd; apply sum_congr rfl; intro i _
      by_cases a : t i ∈ U <;> by_cases b : h i ∈ U <;> simp [a,b]
    exact ⟨(refl_cut _ _ _).trans gU.1,(e _).trans gU.2.1,(e _).trans gU.2.2⟩
  have xp : x ∈ P := mem_inter.mpr ⟨ax,bx⟩
  have yq : y ∈ Q := mem_sdiff.mpr ⟨ay,by'⟩
  have zr : z ∈ R := mem_sdiff.mpr ⟨bz,az⟩
  have ws : w ∈ S := by simp [S,aw,bw]
  have tx : x ∈ term t h g := by simp [T]
  have ty : y ∈ term t h g := by simp [T]
  have tz : z ∈ term t h g := by simp [T]
  have tw : w ∈ term t h g := by simp [T]
  have oa := out _ (D.shut (cp A a)) w z tw tz (by grind) (by simp [aw]) (by simp [az])
  have ob := out _ (D.shut (cp B b)) w y tw ty (by grind) (by simp [bw]) (by simp [by'])
  have ia := out _ s1 x y tx ty (by grind) ax ay
  have ib := out _ s2 x z tx tz (by grind) bx bz
  have op : cut t h P ≤ 5 ∨ cut t h S ≤ 5 := by omega
  have oq : cut t h Q ≤ 5 ∨ cut t h R ≤ 5 := by omega
  rcases op with p|p <;> rcases oq with q|q
  · have e : P ∪ Q = A := by ext; simp [P,Q]
    exact D.two tx ty xp yq (by simp [disjoint_left,P,Q]; grind) sa.1 sa.2.1 p q
      (by rwa [e]) (by rwa [e]) xy.1 xy.2
  · have e : P ∪ R = B := by ext; simp [P,R]; tauto
    exact D.two tx tz xp zr (by simp [disjoint_left,P,R]; grind) sa.1 sa.2.2.1 p q
      (by rwa [e]) (by rwa [e]) xz.1 xz.2
  · have e : S ∪ Q = univ \ B := by ext; simp [S,Q]; tauto
    exact D.two tw ty ws yq (by simp [disjoint_left,S,Q]; grind) sa.2.2.2 sa.2.1 p q
      (by rw [e]; exact cp B b) (by simpa [e] using ib) wy.1 wy.2
  · have e : S ∪ R = univ \ A := by ext; simp [S,R]; tauto
    exact D.two tw tz ws zr (by simp [disjoint_left,S,R]; grind) sa.2.2.2 sa.2.2.1 p q
      (by rw [e]; exact cp A a) (by simpa [e] using ia) wz.1 wz.2


set_option maxHeartbeats 1800000 in
lemma finish (D : Data t h f g) : False := by
  let T := term t h g
  have ct : T.card = 4 := D.four
  obtain ⟨x,hx,hrest⟩ : ∃ x ∈ T, ∀ y ∈ T, x ≠ y → wt t h f y ≠ 0 := by
    by_cases h : ∃ x ∈ T, wt t h f x = 0
    · obtain ⟨x,hx,e⟩ := h
      exact ⟨x,hx,fun _ _ ne e' => ne (D.one e e')⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨x,hx,fun y hy _ e => h ⟨y,hy,e⟩⟩
  let U := T.erase x
  have hU : U.card = 3 := by simp [U,card_erase_of_mem hx,ct]
  have mem (y) (hy : y ∈ U) : y ∈ T ∧ x ≠ y ∧ wt t h f y ≠ 0 := by
    obtain ⟨a,b⟩ := mem_erase.mp hy
    exact ⟨b,a.symm,hrest _ b a.symm⟩
  let P (y : V) := safe t h f x y ∧
    ∃ A, GoodCut t h f g A ∧ A ∩ T = {x,y}
  have almost (y) (hy : y ∈ U) (s : safe t h f x y) (n : ¬ P y) :
      ∃ A, bd t h g A = 0 ∧ A ∩ T = {x,y} := by
    let N := T \ {x,y}
    have sub : ({x,y} : Finset V) ⊆ T := insert_subset hx (singleton_subset_iff.mpr (mem _ hy).1)
    have eq : ({x,y} : Finset V).card = 2 := by simp [(mem _ hy).2.1]
    have ne : T = {x,y} ∪ N := (union_sdiff_of_subset sub).symm
    have hh (A) (ha : ({x,y} : Finset V) ⊆ A) (hb : Disjoint N A) : A ∩ T = {x,y} := by
      rw [ne,inter_union_distrib_left,inter_eq_right.mpr ha,
        disjoint_iff_inter_eq_empty.mp hb.symm,union_empty]
    by_contra no
    obtain ⟨-,A,ha,hb,G⟩ := obstruction t h D.G D.no D.cl D.ih {x,y} N ne
      disjoint_sdiff_self_left.symm (by unfold N; rw [card_sdiff_of_subset sub,ct,eq])
      (fun A ha hb => .inl (Nat.pos_of_ne_zero fun e => no ⟨_,e,hh A ha hb⟩))
    exact n ⟨s,A,G,hh A ha hb⟩
  have pair (y z) (hy : y ∈ U) (hz : z ∈ U) (ne : y ≠ z) : P y ∨ P z := by
    by_contra! hno
    obtain ⟨ty,xy,py⟩ := mem y hy
    obtain ⟨tz,xz,pz⟩ := mem z hz
    by_cases e : wt t h f x = 0
    · have low (u) (hu : u ∈ U) (n : ¬ P u) : 2 ≤ load t h f x u := by
        obtain ⟨tu,xu,pu⟩ := mem u hu
        by_contra! l
        obtain ⟨A,ha,hA⟩ := almost u hu ⟨fun _ => D.far e tu pu (by omega),fun h => (pu h).elim⟩ n
        have xa : x ∈ A := (mem_inter.mp (show x ∈ A ∩ T by simp [hA])).1
        have hh := (branch t h D.dg D.G D.high D.mf A ha xa e).1
        change (A ∩ T).card = 4 at hh
        simp [hA,xu] at hh
      have h1 := low _ hy hno.1
      have h2 := low _ hz hno.2
      have h3 := sum_le_sum_of_subset
        (f := fun v => nb t h (fun _ => 1) x v) (subset_univ (comp t h f y ∪ comp t h f z))
      rw [sum_union (D.apart ty tz ne),nsum] at h3
      change load t h f x y + load t h f x z ≤ deg t h x at h3
      rw [D.dg] at h3; omega
    obtain ⟨A,ha,hA⟩ := almost y hy ⟨fun h => (e h).elim,fun h => (py h).elim⟩ hno.1
    obtain ⟨B,hb,hB⟩ := almost z hz ⟨fun h => (e h).elim,fun h => (pz h).elim⟩ hno.2
    have u := submod t h g A B
    have v := parT t h g (A ∩ B)
    have q : A ∩ B ∩ T = {x} := by
      rw [show A ∩ B ∩ T = (A ∩ T) ∩ (B ∩ T) by ext; simp,hA,hB]
      ext; simp; grind
    change (A ∩ B ∩ T).card % 2 = _ at v
    rw [q,card_singleton] at v; omega
  have done (y z w) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
      (ne : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) (p : P y) (q : P z) : False := by
    obtain ⟨ty,xy,py⟩ := mem y hy
    obtain ⟨tz,xz,pz⟩ := mem z hz
    obtain ⟨tw,xw,pw⟩ := mem w hw
    obtain ⟨s,A,a,hA⟩ := p
    obtain ⟨r,B,b,hB⟩ := q
    have e : T = {x,y,z,w} := by
      symm; apply eq_of_subset_of_card_le
      · exact insert_subset hx (insert_subset ty (insert_subset tz (singleton_subset_iff.mpr tw)))
      · rw [ct]; exact (card_eq_four.mpr ⟨x,y,z,w,xy,xz,xw,ne,yw,zw,rfl⟩).ge
    have ea := Finset.ext_iff.mp hA; have eb := Finset.ext_iff.mp hB
    simp only [mem_inter,mem_insert,mem_singleton] at ea eb
    exact D.cross a b e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) s r ⟨fun h => (pw h).elim,fun h => (py h).elim⟩
      ⟨fun h => (pw h).elim,fun h => (pz h).elim⟩
  obtain ⟨y,z,w,yz,yw,zw,E⟩ := card_eq_three.mp hU
  have hy : y ∈ U := by rw [E]; simp
  have hz : z ∈ U := by rw [E]; simp
  have hw : w ∈ U := by rw [E]; simp
  rcases pair y z hy hz yz with p|p
  · exact (pair z w hz hw zw).elim (done y z w hy hz hw yz yw zw p)
      (done y w z hy hw hz yw yz zw.symm p)
  exact (pair y w hy hw yw).elim (done z y w hz hy hw yz.symm zw yw p)
    (done z w y hz hw hy zw yz.symm yw.symm p)

lemma solve (t h : E → V) (cl : closed t h) (ex : ∃ f g, ok t h f g) : full t h := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V E with
  | ind n ih =>
  have ih' : IH (Fintype.card V) := by
    intro W F _ _ u w a b sz c o
    exact ih _ (by omega) u w c ⟨a,b,o⟩ rfl
  by_contra no
  obtain ⟨f,⟨a,oa⟩,mf⟩ := least (fun f => ∃ g, ok t h f g) (fun f => (iso t h f).card) ex
  have sz := card_le_univ (term t h a)
  rw [fourT t h oa no cl ih'] at sz
  have lo := shortCut t h ih' cl oa no sz
  have sg := single t h sz (fun v => (oa.2.1 v).1)
    (fun S hS hS' => (lo S (card_pos.mp (by omega)) hS').2.1 hS)
  have dg (v) := le_antisymm (oa.2.1 v).1 ((sg v).ge.trans (single_le t h v))
  let L (v) : ℕ := if ∃ x, wt t h f x = 0 ∧ near t h f x v then 1 else 0
  obtain ⟨g,b,sp,le,opt⟩ := bestT t h f (fun i => (oa.1 i).1) L
  have G : ok t h f g := ⟨b,oa.2.1,by rw [← ts]; exact (le a oa.1).trans ((ts t h a).le.trans oa.2.2)⟩
  obtain ⟨q,Q,T,hq⟩ := coeff3 t h dg G sp
  have m (a b) (h : ok t h a b) := mf a ⟨b,h⟩
  have uniq (x y) (a : wt t h f x = 0) (b : wt t h f y = 0) : x = y :=
    (branch t h dg Q hq m univ (by simp [bd]) (mem_univ x) a).2 y (mem_univ y) b
  apply finish (t := t) (h := h) (f := f) (g := q)
  refine ⟨Q,cl,ih',no,dg,sg,sz,lo,by unfold sepT; rw [T]; exact sp,hq,m,?_⟩
  rw [T]
  intro x hx u hu he v hv
  have H := opt u hu v hv
  unfold L at H
  rw [ite_eq_left (show ∃ y, wt t h f y = 0 ∧ near t h f y u from ⟨x,hx,he⟩)] at H
  split at H
  · rename_i e
    obtain ⟨y,hy,hv⟩ := e
    rwa [uniq x y hx hy]
  omega

lemma componentOdd (b : bits f g) (sp : sepT t h f g) (d : ∀ v, deg t h v = 3)
    (v) (hv : v ∈ term t h g) : Odd (comp t h f v).card := by
      let A := comp t h f v
      have eq : A ∩ term t h g = {v} := by
        ext y; simp only [mem_inter,mem_singleton]
        exact ⟨fun e => (sp v hv y e.2 e.1).symm,fun e => e.symm ▸ ⟨selfC _ _ _ _,hv⟩⟩
      have s : sealed t h g A := by
        intro i hi
        have e := (bd0 t h _ _).mp (zeroC t h f v) i
        have := b i; unfold A at hi; grind
      have e := parT t h g A
      rw [eq,card_singleton,(WO.sealed_iff t h (fun i => (b i).2.1) A).mp s] at e
      have z := parity t h (fun _ => 1) A
      change (∑ i ∈ A,deg t h i) % 2 = cut t h A % 2 at z
      rw [sum_congr rfl (fun i _ => d i),sum_const,smul_eq_mul] at z
      change Odd A.card; exact ⟨A.card / 2,by omega⟩

end Weights
end
end WO

open WO Finset

theorem Conjectures.FiveFlow.WeakOddnessFourUnconditional : (by
  classical
  let K : Type := ZMod 5
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ f : E → K, (∀ v : V, BI V E t h f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, (Cut V E t h S).card ≠ 1
  let Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
  let Cubic (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ v : V, Deg V E t h v = 3
  let DegIn (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (F : Finset E) (v : V) : ℕ :=
    (F.filter (fun e : E => t e = v)).card + (F.filter (fun e : E => h e = v)).card
  let FAdj (V E : Type) (t h : E → V) (F : Finset E) (x y : V) : Prop :=
    ∃ e ∈ F, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)
  let Comp (V E : Type) [Fintype V] (t h : E → V) (F : Finset E) (v : V) : Finset V :=
    (Finset.univ : Finset V).filter (fun w : V => Relation.ReflTransGen (FAdj V E t h F) v w)
  let WeakOddLe4 (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ F : Finset E, (∀ v : V, Even (DegIn V E t h F v)) ∧
      (((Finset.univ : Finset V).image (Comp V E t h F)).filter (fun C : Finset V => Odd C.card)).card ≤ 4
  exact
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Closed V E t h → Cubic V E t h → WeakOddLe4 V E t h → Full V E t h) := by
  classical
  dsimp only
  intro V E _ _ _ _ t h cl dg weak
  obtain ⟨F,hF,hc⟩ := weak
  let f (i : E) : ℕ := if i ∈ F then 1 else 0
  have d (v) : deg t h v = 3 := by
    rw [deg_eq,← dg v]
    congr!
  have w (v) : wt t h f v % 2 = 0 := by
    rw [← Nat.even_iff]
    refine (Eq.mpr (congrArg Even (show wt t h f v =
        (F.filter fun i => t i = v).card + (F.filter fun i => h i = v).card from ?_)) (hF v))
    unfold wt; rw [sum_add_distrib]
    congr 1
    all_goals
      rw [card_eq_sum_ones,sum_filter, show F = univ.filter (fun i => i ∈ F) by simp,sum_filter]
      apply sum_congr rfl; intro i _; unfold f; split_ifs <;> grind
  obtain ⟨g,b,sp,-,-⟩ := bestT t h f (fun i => by unfold f; split <;> decide) (fun _ => 0)
  have low : (term t h g).card ≤ 4 := by
    have sub := componentOdd b sp d
    have eq : adj t h f = (fun x y => ∃ i ∈ F,
        (t i = x ∧ h i = y) ∨ (h i = x ∧ t i = y)) := by
      have hf (i) : 0 < f i ↔ i ∈ F := by by_cases hi : i ∈ F <;> simp [f,hi]
      funext x y; simp only [adj,hf]
    have out : ((univ.image (comp t h f)).filter (fun A => Odd A.card)).card ≤ 4 := by
      unfold comp; rw [eq]; exact hc
    apply le_trans _ out
    apply card_le_card_of_injOn (comp t h f)
    · exact fun v hv => mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ v),sub v hv⟩
    exact fun x hx y hy e => sp x hx y hy (by rw [e]; exact selfC _ _ _ _)
  have closed' : closed t h := by
    intro S hS
    apply cl S
    rw [cut_eq] at hS
    rw [← hS]
    congr 1
    ext i; simp only [mem_filter]
  obtain ⟨a,ha,hn⟩ := solve t h closed'
    ⟨f,g,b,fun v => ⟨(d v).le,w v⟩,by rwa [← ts]⟩
  refine ⟨a,fun v => ?_,hn⟩
  refine Eq.trans ?_ (ha v)
  apply sum_congr rfl
  intro i _
  by_cases ht : t i = v <;> by_cases hh : h i = v <;> simp [spike,ht,hh]
