import Conjectures.Bsd.PortErStripZeroFree.L065
import Conjectures.Bsd.PortErStripZeroFree.L066
import Conjectures.Bsd.PortErStripZeroFree.L076
import Conjectures.Bsd.PortErStripZeroFree.L080
import Conjectures.Bsd.PortErStripZeroFree.L081
import Conjectures.Bsd.PortErStripZeroFree.L087

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Digits/Registers.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
end GaussianFoundations.SlidingFunctions
section
open GaussianFoundations GaussianFoundations.SlidingFunctions
export GaussianFoundations.Motives.Boxes (Register)
end

namespace GaussianFoundations.Motives.Boxes.Register
end GaussianFoundations.Motives.Boxes.Register
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Boxes GaussianFoundations.Motives.Boxes.Register
open GaussianFoundations.SlidingFunctions Set Function MeasureTheory
variable {I A V W α : Type} {K : Register I A V} {K' : Register I A W} {f : (I → A) → α} {i : I} {S : Set I} {ℓ : ℕ}

theorem GaussianFoundations.Motives.Boxes.Register.finitary (K : Register I A V) : Finitary K.read := ⟨_, K.dependsOn⟩
theorem GaussianFoundations.Motives.Boxes.Register.Off.finitary (h : K.Off f) : Finitary f := h.imp fun _ => And.right

theorem GaussianFoundations.Motives.Boxes.Register.off_of_dependsOn (h : Finitary f) (s : DependsOn f S) (d : Disjoint S K.digits) : K.Off f :=
  (h.exists_subset s).imp fun _ => .imp_left fun u _ m => disjoint_left.1 d (u m)

theorem GaussianFoundations.Motives.Boxes.Register.off_read (d : Disjoint K.digits K'.digits) : K.Off K'.read := ⟨_, Finset.disjoint_right.1 d, K'.dependsOn⟩

theorem GaussianFoundations.Motives.Boxes.Register.Off.pair {g : (I → A) → W} (h : K.Off f) (k : K.Off g) : K.Off fun x => (f x, g x) := by
  classical
  obtain ⟨S, s, h⟩ := h; obtain ⟨T, t, k⟩ := k
  exact ⟨S ∪ T, by grind, by simpa using dependsOn_union h k⟩

def GaussianFoundations.Motives.Boxes.Register.map (K : Register I A V) (e : V ≃ W) : Register I A W :=
  ⟨K.digits, fun x => e (K.read x), by simp [K.read_eq], e.surjective.comp K.surjective⟩

def GaussianFoundations.Motives.Boxes.Register.prod [DecidableEq I] (K : Register I A V) (K' : Register I A W) (d : Disjoint K.digits K'.digits) : Register I A (V × W) where
  digits := K.digits ∪ K'.digits
  read x := (K.read x, K'.read x)
  read_eq := by simp [read_eq]
  surjective v := let ⟨x, e⟩ := K'.surjective v.2; ⟨K.write v.1 x, by simp [(off_read d).write, e]⟩

@[simp] theorem GaussianFoundations.Motives.Boxes.Register.map_digits (e : V ≃ W) : (K.map e).digits = K.digits := rfl
@[simp] theorem GaussianFoundations.Motives.Boxes.Register.map_read (e : V ≃ W) (x) : (K.map e).read x = e (K.read x) := rfl
@[simp] theorem GaussianFoundations.Motives.Boxes.Register.prod_digits [DecidableEq I] (d : Disjoint K.digits K'.digits) : (K.prod K' d).digits = K.digits ∪ K'.digits := rfl
@[simp] theorem GaussianFoundations.Motives.Boxes.Register.prod_read [DecidableEq I] (d : Disjoint K.digits K'.digits) (x) : (K.prod K' d).read x = (K.read x, K'.read x) := rfl

def GaussianFoundations.Motives.Boxes.Register.perm (K : Register I A V) : Equiv.Perm V →* Gate I A := K.act _

@[simp] theorem GaussianFoundations.Motives.Boxes.Register.read_perm (σ x) : K.read (pull (K.perm σ) x) = σ.symm (K.read x) := by rw [pull, ← map_inv]; exact K.read_act ..
theorem GaussianFoundations.Motives.Boxes.Register.perm_on (σ) : GateOn K.digits (K.perm σ).1 := K.act_on σ
theorem GaussianFoundations.Motives.Boxes.Register.perm_apply (σ x) (m : i ∉ K.digits) : pull (K.perm σ) x i = x i := (K.perm_on σ).inv.writes x i m

theorem GaussianFoundations.Motives.Boxes.Register.exists_swap {K' : Register I A V} (d : Disjoint K.digits K'.digits) : ∃ γ : Gate I A, GateOn (K.digits ∪ K'.digits) γ.1 ∧
    ∀ x, K.read (pull γ x) = K'.read x ∧ K'.read (pull γ x) = K.read x := by
  classical
  exact ⟨(K.prod K' d).perm (.prodComm ..), by simpa using (K.prod K' d).perm_on (Equiv.prodComm V V), fun x => Prod.ext_iff.1 ((K.prod K' d).read_perm _ x)⟩

section
variable [AddCommGroup V] {e e' : (I → A) → V}

open Classical in
def GaussianFoundations.Motives.Boxes.Register.move (K : Register I A V) (e : (I → A) → V) : Gate I A := if h : K.Off e then (K.add e h)⁻¹ else 1

theorem GaussianFoundations.Motives.Boxes.Register.read_move (h : K.Off e) (x) : K.read (pull (K.move e) x) = K.read x + e x := by simp [move, h, pull_inv]

theorem GaussianFoundations.Motives.Boxes.Register.move_apply (e x) (m : i ∉ K.digits) : pull (K.move e) x i = x i := by unfold move; split; exacts [K.add_apply _ ‹_› x m, rfl]

theorem GaussianFoundations.Motives.Boxes.Register.Off.move (h : K.Off f) (e x) : f (pull (K.move e) x) = f x := h.eq fun _ => move_apply e x

theorem GaussianFoundations.Motives.Boxes.Register.move_add (h : K.Off e) (h' : K.Off e') : K.move (e + e') = K.move e * K.move e' := gate_ext fun x =>
  K.ext (by simp [read_move (e := e + e') ((h.pair h').comp fun v => v.1 + v.2), read_move, h, h', h'.move, add_assoc])
    (by simp +contextual [move_apply])

@[simp] theorem GaussianFoundations.Motives.Boxes.Register.move_zero : K.move 0 = 1 := by simpa using K.move_add (e := 0) (e' := 0) (.const _) (.const _)

theorem GaussianFoundations.Motives.Boxes.Register.move_neg (h : K.Off e) : K.move (-e) = (K.move e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← move_add (e := -e) (h.comp _) h]; simp)

theorem GaussianFoundations.Motives.Boxes.Register.move_on (s : DependsOn e S) (l : ↑K.digits ⊆ S) : GateOn S (K.move e).1 := by
  by_cases h : K.Off e
  · refine GateOn.inv (γ := (K.move e)⁻¹.1) ⟨fun x i m => move_apply e x (mt (@l i) m), fun {x y} q i m => show pull _ x i = pull _ y i from ?_⟩
    by_cases k : i ∈ K.digits
    · exact (K.read_eq ..).1 (by rw [read_move h, read_move h, s q, K.dependsOn (q.mono l)]) k
    · rw [move_apply _ _ k, move_apply _ _ k, q m]
  · simpa [move, h] using GateOn.one

end

variable [Fact (1 < ℓ)] (K : Register I (Fin ℓ) V)

theorem GaussianFoundations.Motives.Boxes.Register.reads : Reads K.read K.digits.card := .of_digits K.read_eq

theorem GaussianFoundations.Motives.Boxes.Register.card_eq : Nat.card V = ℓ ^ K.digits.card := by simpa [K.surjective.range_eq] using K.reads.card_range

theorem GaussianFoundations.Motives.Boxes.Register.unif_eq (v) : unif.real {x | K.read x = v} = (Nat.card V : ℝ)⁻¹ := by
  obtain ⟨x, rfl⟩ := K.surjective v; simp [K.reads.fibre, K.card_eq]

theorem GaussianFoundations.Motives.Boxes.Register.integral_eq [Fintype V] (f : V → ℝ) : ∫ x, f (K.read x) ∂unif = (∑ v, f v) / Fintype.card V := by
  simp [K.finitary.integral_eq (s := .univ), K.unif_eq, Finset.sum_div, inv_mul_eq_div]

theorem GaussianFoundations.Motives.Boxes.Register.unif_mem (E : Set V) : unif.real {x | K.read x ∈ E} = E.ncard / Nat.card V := by
  classical
  have : Finite V := Nat.finite_of_card_ne_zero (K.card_eq ▸ NeZero.ne _)
  have := Fintype.ofFinite V
  rw [← integral_indicator_one (K.finitary.map (· ∈ E)).measurableSet]
  exact (K.integral_eq (E.indicator 1)).trans (by simp [indicator, ncard_eq_toFinset_card'])

theorem GaussianFoundations.Motives.Boxes.Register.reads_hom [AddCommGroup V] [AddCommGroup W] (f : V →+ W) {m} (h : Nat.card f.range = ℓ ^ m) : Reads (fun x => f (K.read x)) m := by
  have : Finite f.range := Nat.finite_of_card_ne_zero (h ▸ NeZero.ne _)
  have := Fintype.ofFinite f.range
  rw [← zero_add m]
  refine (reads_of_gates (reads_const ()) (K.finitary.map f.rangeRestrict) (Fintype.card_eq_nat_card.trans h)
    (f.rangeRestrict_surjective.forall.2 fun v => ⟨K.add _ (.const v), by simp⟩)).congr (by simp [Subtype.ext_iff])

end

namespace GaussianFoundations.SlidingFunctions
end GaussianFoundations.SlidingFunctions
section
open GaussianFoundations GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Set Function MeasureTheory
variable {ℓ n m : ℕ} {I V α : Type} {u : Controls ℓ → α} {S : Set ℕ}

theorem GaussianFoundations.SlidingFunctions.exists_digitRegister_on [Finite V] (T : Finset I) (h : Nat.card V = ℓ ^ T.card) [NeZero ℓ] : ∃ K : Register I (Fin ℓ) V, K.digits = T := by
  classical
  obtain ⟨e⟩ : Nonempty ((T → Fin ℓ) ≃ V) := Finite.card_eq.1 (by simp [h])
  exact ⟨.map ⟨T, T.restrict, fun _ _ => restrict_eq_iff_eqOn, fun z => ⟨updateFinset 0 T z, by simp⟩⟩ e, rfl⟩

theorem GaussianFoundations.SlidingFunctions.exists_register [Infinite I] [NeZero ℓ] (V : Type) [Finite V] (h : Nat.card V = ℓ ^ m) (S : Finset I) :
    ∃ K : Register I (Fin ℓ) V, Disjoint K.digits S := by
  obtain ⟨T, d, rfl⟩ := S.finite_toSet.infinite_compl.exists_subset_card_eq m
  obtain ⟨K, rfl⟩ := exists_digitRegister_on T h
  exact ⟨K, Finset.disjoint_left.2 d⟩

theorem GaussianFoundations.SlidingFunctions.exists_controls [NeZero ℓ] (V : Type) [Finite V] (h : Nat.card V = ℓ ^ m) (S : Finset ℕ) :
    ∃ K : ℕ → Register ℕ (Fin ℓ) V, (∀ i, Disjoint (K i).digits S) ∧ Pairwise fun i j => Disjoint (K i).digits (K j).digits := by
  obtain ⟨a, b⟩ := S.exists_nat_subset_range
  choose K e using fun i => exists_digitRegister_on (ℓ := ℓ) (V := V) (Finset.Ico (a + m * i) (a + m * i + m)) (by simpa)
  refine ⟨K, fun i => ?_, fun i j n => ?_⟩ <;> simp only [e, Finset.disjoint_left]
  · grind
  · simp only [Finset.mem_Ico]; intro x p q; rcases n.lt_or_gt with n | n <;> nlinarith

theorem GaussianFoundations.SlidingFunctions.dependsOn_controls (h : DependsOn u S) : DependsOn (fun x : State ℓ => u (x ∘ .inr)) (.inr '' S) := fun _ _ e => h (forall_mem_image.1 e)

theorem GaussianFoundations.SlidingFunctions.dependsOn_inr (u : Controls ℓ → α) : DependsOn (fun x : State ℓ => u (x ∘ .inr)) (range .inr) :=
  image_univ ▸ dependsOn_controls (dependsOn_univ u)

theorem GaussianFoundations.Motives.Finitary.controls (h : Finitary u) : Finitary fun x : State ℓ => u (x ∘ .inr) :=
  let ⟨T, d⟩ := h; ⟨T.image .inr, by simpa using dependsOn_controls d⟩

def GaussianFoundations.Motives.Boxes.Register.lift (K : Register ℕ (Fin ℓ) V) : Register GaussianFoundations.SlidingFunctions.Digit (Fin ℓ) V where
  digits := K.digits.map .inr
  read x := K.read (x ∘ .inr)
  read_eq := by simp [K.read_eq, EqOn]
  surjective v := let ⟨x, e⟩ := K.surjective v; ⟨Sum.elim (fun _ => x 0) x, e⟩

@[simp] theorem GaussianFoundations.Motives.Boxes.Register.lift_digits (K : Register ℕ (Fin ℓ) V) : K.lift.digits = K.digits.map .inr := rfl
@[simp] theorem GaussianFoundations.Motives.Boxes.Register.lift_read (K : Register ℕ (Fin ℓ) V) (x) : K.lift.read x = K.read (x ∘ .inr) := rfl

private def GaussianFoundations.SlidingFunctions.onControls : Equiv.Perm (Controls ℓ) →* Equiv.Perm (State ℓ) := MonoidHom.toHomPerm
  ⟨⟨fun γ x => Sum.elim (x ∘ .inl) (γ (x ∘ .inr)), funext fun x => Sum.elim_comp_inl_inr x⟩, fun _ _ => rfl⟩

private theorem GaussianFoundations.SlidingFunctions.onControls_on {γ : Equiv.Perm (Controls ℓ)} (h : GateOn S γ) : GateOn (.inr '' S) (onControls γ) :=
  ⟨fun | _, .inl _, _ => rfl | _, .inr i, m => h.writes _ i (by simpa using m), fun e => forall_mem_image.2 (h.reads (forall_mem_image.1 e))⟩

def GaussianFoundations.SlidingFunctions.control : Gate ℕ (Fin ℓ) →* Gate Digit (Fin ℓ) :=
  (onControls.comp (Subgroup.subtype _)).codRestrict _ fun ⟨_, _, f, h⟩ => ⟨_, f.image _, onControls_on h⟩

theorem GaussianFoundations.SlidingFunctions.control_on {γ : Gate ℕ (Fin ℓ)} (h : GateOn S γ.1) : GateOn (.inr '' S) (control γ).1 := onControls_on h
@[simp] theorem GaussianFoundations.SlidingFunctions.control_inl (γ : Gate ℕ (Fin ℓ)) (x i) : pull (control γ) x (.inl i) = x (.inl i) := rfl
@[simp] theorem GaussianFoundations.SlidingFunctions.control_inr (γ : Gate ℕ (Fin ℓ)) (x) : pull (control γ) x ∘ .inr = pull γ (x ∘ .inr) := rfl

variable [Fact (1 < ℓ)]

theorem GaussianFoundations.SlidingFunctions.measurePreserving_controls : MeasurePreserving (fun x : State ℓ => x ∘ .inr) unif unif :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj Sum.inr_injective⟩

theorem GaussianFoundations.SlidingFunctions.unif_controls {p : Controls ℓ → Prop} (h : Finitary p) : unif.real {x : State ℓ | p (x ∘ .inr)} = unif.real {u | p u} :=
  measurePreserving_controls.measureReal_preimage h.measurableSet.nullMeasurableSet

theorem GaussianFoundations.Motives.Reads.controls (h : Reads u n) : Reads (fun x : State ℓ => u (x ∘ .inr)) n :=
  ⟨h.1.controls, fun x => (unif_controls (h.1.map (· = u (x ∘ .inr)))).trans (h.fibre _)⟩

end
end
end

-- SlidingFunctions/Digits/Gates.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Set Function Matrix
open Motives.Arithmetic (numeral numeral_modEq)
open Motives.Boxes (numeral_lt numeral_inj exists_numeral)
variable {ℓ r r' s j n m : ℕ} {α : Type}

def block (r s j n : ℕ) : Finset Digit := ({r} ×ˢ Finset.range s ×ˢ Finset.Ico j n).map .inl

@[simp] theorem inl_mem_block {i a} : .inl (r', i, a) ∈ block r s j n ↔ r' = r ∧ i < s ∧ j ≤ a ∧ a < n := by simp [block]; grind
@[simp] theorem inr_mem_block {a} : .inr a ∉ block r s j n := by simp [block]
@[simp] theorem card_block (r s j n) : (block r s j n).card = s * (n - j) := by simp [block]

theorem eqOn_block {x y : Digit → α} :
    EqOn x y (block r s j n) ↔ ∀ (i : Fin s) a, j ≤ a → a < n → x (.inl (r, i, a)) = y (.inl (r, i, a)) := by
  simp [EqOn, Fin.forall_iff]; grind

theorem disjoint_block {s' j' n'} (h : r ≠ r' ∨ n ≤ j' ∨ n' ≤ j) : Disjoint (block r s j n) (block r' s' j' n') := by
  simp [Finset.disjoint_left]; grind

theorem block_mono {j' n'} (h : j' ≤ j) (k : n ≤ n') : block r s j n ⊆ block r s j' n' := by simp [Finset.subset_iff]; grind

def number (r n i : ℕ) (x : State ℓ) : ℕ := numeral (fun a => x (.inl (r, i, a))) n

variable [Fact ℓ.Prime] {b b' : Fin s → ℤ_[ℓ]} {x y : State ℓ}

theorem number_modEq : (∀ i : Fin s, number r (j + m) i x ≡ number r (j + m) i y [MOD ℓ ^ m]) ↔ EqOn x y (block r s j (j + m)) := by
  simp only [number, numeral_modEq, eqOn_block]
  exact forall_congr' fun i => ⟨fun h a p q => by simpa [p] using h (a - j) (by omega), by grind⟩

theorem coordinate_eq (r n i) (x : State ℓ) : coordinate r n i x = number r n i x / ℓ ^ n := by
  unfold coordinate number
  induction n with
  | zero => simp [numeral]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [numeral, pow_succ, field, NeZero.ne]

variable (ℓ) in
def register (r s n : ℕ) : Register Digit (Fin ℓ) (Fin s → ZMod (ℓ ^ n)) where
  digits := block r s 0 n
  read x i := number r n i x
  read_eq x y := by simp [funext_iff, ZMod.natCast_eq_natCast_iff', number, Nat.mod_eq_of_lt, numeral_lt, numeral_inj, eqOn_block]
  surjective v := by
    choose d e using fun i => exists_numeral (v i).val_lt
    exact ⟨fun | .inl (_, i, a) => if h : i < s then d ⟨i, h⟩ a else 0 | _ => 0, by simp [number, e]⟩

@[simp] theorem digitRegister_digits : (register ℓ r s n).digits = block r s 0 n := rfl

theorem digitRegister_read (x i) : (register ℓ r s n).read x i = number r n i x := rfl

theorem off_controls {u : Controls ℓ → α} (h : Finitary u) : (register ℓ r s n).Off fun x => u (x ∘ .inr) :=
  Boxes.Register.off_of_dependsOn h.controls (dependsOn_inr u) (by simp [disjoint_left])

theorem off_register {s' n'} (h : r ≠ r') : (register ℓ r s n).Off (register ℓ r' s' n').read :=
  Boxes.Register.off_read (disjoint_block (.inl h))

def residue (n : ℕ) : (Fin s → ℤ_[ℓ]) →+ Fin s → ZMod (ℓ ^ n) := (PadicInt.toZModPow n).toAddMonoidHom.compLeft _

theorem residue_apply (b : Fin s → ℤ_[ℓ]) (i) : residue n b i = PadicInt.toZModPow n (b i) := rfl
theorem residue_dot (b v : Fin s → ℤ_[ℓ]) : residue n b ⬝ᵥ residue n v = PadicInt.toZModPow n (b ⬝ᵥ v) :=
  ((PadicInt.toZModPow n).map_dotProduct b v).symm

theorem residue_vecMul (b : Fin s → ℤ_[ℓ]) (g) : residue n (b ᵥ* g) = residue n b ᵥ* (PadicInt.toZModPow n).mapMatrix g :=
  funext ((PadicInt.toZModPow n).map_vecMul g b)

theorem residue_mulVec (v : Fin s → ℤ_[ℓ]) (g) : residue n (g *ᵥ v) = (PadicInt.toZModPow n).mapMatrix g *ᵥ residue n v :=
  funext ((PadicInt.toZModPow n).map_mulVec g v)

def fracPow (n : ℕ) : ℤ_[ℓ] →+ UnitAddCircle := ZMod.toAddCircle.comp (PadicInt.toZModPow n).toAddMonoidHom

theorem fracPow_apply (a : ℤ_[ℓ]) : fracPow n a = (PadicInt.toZModPow n a).toAddCircle := rfl
@[simp] theorem fracPow_intCast (a : ℤ) : fracPow n (a : ℤ_[ℓ]) = (a / ℓ ^ n : ℝ) := by simp [fracPow_apply, ZMod.toAddCircle_intCast]
@[simp] theorem fracPow_natCast (a : ℕ) : fracPow n (a : ℤ_[ℓ]) = (a / ℓ ^ n : ℝ) := by simpa using fracPow_intCast (ℓ := ℓ) (n := n) a

theorem fracPow_eq (a : ℤ_[ℓ]) : fracPow n a = frac (a / ℓ ^ n : ℚ_[ℓ]) := by
  obtain ⟨u, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec n)
  rw [eq_add_of_sub_eq e, map_add, fracPow_natCast, fracPow_apply, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self]
  simpa [add_div, NeZero.ne, frac_eq_zero (x := (u : ℚ_[ℓ])) u.2] using (frac_div (ℓ := ℓ) (a.appr n) n).symm

theorem fracPow_pow_mul (a : ℤ_[ℓ]) : fracPow (n + m) ((ℓ : ℤ_[ℓ]) ^ m * a) = fracPow n a := by
  simp only [fracPow_eq]; congr 1; simp [pow_add, field, NeZero.ne]

theorem coefficient_eq (r n) (b : Fin s → ℤ_[ℓ]) (x) : coefficient r n b x = fracPow n (b ⬝ᵥ fun i => number r n i x) := by
  simp only [coefficient, dotProduct, map_sum, fracPow_eq, coordinate_eq]; congr! 2; push_cast; ring

theorem coefficient_eq_read (r n) (b : Fin s → ℤ_[ℓ]) (x) : coefficient r n b x = (residue n b ⬝ᵥ (register ℓ r s n).read x).toAddCircle := by
  simp [coefficient_eq, fracPow_apply, dotProduct, residue_apply, digitRegister_read]

theorem coefficient_add (b b' : Fin s → ℤ_[ℓ]) (x) : coefficient r n (b + b') x = coefficient r n b x + coefficient r n b' x := by
  simp [coefficient_eq]

theorem coefficient_congr (h : residue n b = residue n b') : coefficient r n b = coefficient r n b' := by ext; simp [coefficient_eq_read, h]

theorem dependsOn_coefficient (r n) (b : Fin s → ℤ_[ℓ]) : DependsOn (coefficient r n b) (block r s 0 n) := fun _ _ e => by
  simp [coefficient_eq_read, (register ℓ r s n).dependsOn e]

theorem finitary_coefficient (r n) (b : Fin s → ℤ_[ℓ]) : Finitary (coefficient r n b) := ⟨_, dependsOn_coefficient r n b⟩

theorem dependsOn_coefficient_sub (l : j ≤ n) : DependsOn (fun x => coefficient r n b x - coefficient r j b x) (block r s j n) := fun x y e => by
  simp only [coefficient, ← map_sub, ← Finset.sum_sub_distrib, ← sub_mul, coordinate, ← Finset.sum_Ico_eq_sub _ l]
  congr! 7 with i - a m; exact e _ (by simpa using m)

theorem coefficient_eq_of_block {s' n'} (h : ∀ i ∉ block r s' 0 n', x i = y i) (d : r' ≠ r) : coefficient r' n b x = coefficient r' n b y :=
  dependsOn_coefficient _ _ _ fun i m => h i (Finset.disjoint_left.1 (disjoint_block (.inl d)) m)

section
variable {e : State ℓ → Fin s → ZMod (ℓ ^ n)}

theorem coefficient_move (h : (register ℓ r s n).Off e) (x) :
    coefficient r n b (pull ((register ℓ r s n).move e) x) = coefficient r n b x + (residue n b ⬝ᵥ e x).toAddCircle := by
  simp [coefficient_eq_read, Boxes.Register.read_move h]

theorem coefficient_move_ne {s'} {b : Fin s' → ℤ_[ℓ]} (d : r' ≠ r) (x) :
    coefficient r' m b (pull ((register ℓ r s n).move e) x) = coefficient r' m b x :=
  coefficient_eq_of_block (fun _ => (register ℓ r s n).move_apply e x) d

@[simp] theorem move_inr (x) : pull ((register ℓ r s n).move e) x ∘ .inr = x ∘ .inr := funext fun _ => Boxes.Register.move_apply e x (by simp)

end

def push (r n : ℕ) (e : Controls ℓ → Fin s → ℤ_[ℓ]) : Gate Digit (Fin ℓ) := (register ℓ r s n).move fun x => residue n (e (x ∘ .inr))

variable {e e' : Controls ℓ → Fin s → ℤ_[ℓ]}

theorem read_push (h : Finitary e) (x) :
    (register ℓ r s n).read (pull (push r n e) x) = (register ℓ r s n).read x + residue n (e (x ∘ .inr)) :=
  Boxes.Register.read_move (off_controls (h.map _)) x

theorem coefficient_push (h : Finitary e) (x) :
    coefficient r n b (pull (push r n e) x) = coefficient r n b x + fracPow n (b ⬝ᵥ e (x ∘ .inr)) := by
  simp [coefficient_eq_read, read_push h, residue_dot, fracPow_apply]

theorem coefficient_push_ne (d : r' ≠ r) (x) : coefficient r' m b (pull (push r n e) x) = coefficient r' m b x := coefficient_move_ne d x
@[simp] theorem push_inr (x) : pull (push r n e) x ∘ .inr = x ∘ .inr := move_inr x
theorem push_apply (x) {i} (h : i ∉ block r s 0 n) : pull (push r n e) x i = x i := Boxes.Register.move_apply _ x h

theorem push_add (h : Finitary e) (h' : Finitary e') : push r n (e + e') = push r n e * push r n e' :=
  .trans (by simp [push, Pi.add_def (ι := State ℓ)]) (Boxes.Register.move_add (off_controls (h.map _)) (off_controls (h'.map _)))

@[simp] theorem push_zero : push r n (0 : Controls ℓ → Fin s → ℤ_[ℓ]) = 1 := by
  simpa using push_add (ℓ := ℓ) (r := r) (s := s) (n := n) (e := 0) (e' := 0) (.const _) (.const _)

theorem push_neg (h : Finitary e) : push r n (-e) = (push r n e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← push_add (e := -e) (h.map (-·)) h]; simp)
theorem push_congr (h : ∀ u, residue n (e u) = residue n (e' u)) : push r n e = push r n e' := by simp [push, h]

theorem push_on {S} (h : DependsOn e S) : GateOn (block r s 0 n ∪ .inr '' S) (push r n e).1 :=
  Boxes.Register.move_on ((dependsOn_controls (dependsOn_map h _)).mono subset_union_right) subset_union_left

variable (ℓ) in
def mix (s n : ℕ) : Gate Digit (Fin ℓ) := (register ℓ 0 s n).move (register ℓ 1 s n).read

theorem read_mix (x) : (register ℓ 0 s n).read (pull (mix ℓ s n) x) = (register ℓ 0 s n).read x + (register ℓ 1 s n).read x :=
  Boxes.Register.read_move (off_register zero_ne_one) x

@[simp] theorem coefficient_mix (x) : coefficient 0 n b (pull (mix ℓ s n) x) = coefficient 0 n b x + coefficient 1 n b x := by
  simp [coefficient_eq_read, read_mix]

@[simp] theorem coefficient_mix_ne (d : r ≠ 0) (x) : coefficient r m b (pull (mix ℓ s n) x) = coefficient r m b x := coefficient_move_ne d x
@[simp] theorem mix_inr (x) : pull (mix ℓ s n) x ∘ .inr = x ∘ .inr := move_inr x
theorem mix_apply (x) {i} (h : i ∉ block 0 s 0 n) : pull (mix ℓ s n) x i = x i := Boxes.Register.move_apply _ x h

theorem mix_on : GateOn (block 0 s 0 n ∪ block 1 s 0 n) (mix ℓ s n).1 :=
  Boxes.Register.move_on ((register ℓ 1 s n).dependsOn.mono subset_union_right) subset_union_left

theorem push_mul_mix (h : Finitary e) : push 1 n e * mix ℓ s n = mix ℓ s n * push 1 n e * push 0 n e := gate_ext fun x => by
  have a := off_register (ℓ := ℓ) (s := s) (n := n) (s' := s) (n' := n) zero_ne_one
  have b := off_register (ℓ := ℓ) (s := s) (n := n) (s' := s) (n' := n) one_ne_zero
  refine (register ℓ 0 s n).ext (by simp only [pull_mul, read_mix, read_push h]; simp [push, b.move, read_mix, add_assoc]) fun i m => ?_
  simp only [pull_mul, mix_apply _ m, push_apply _ m]
  by_cases k : i ∈ block 1 s 0 n
  · exact ((register ℓ 1 s n).read_eq ..).1 (by simp [read_push h, mix, a.move]) k
  · simp only [push_apply _ k, mix_apply _ m]

variable (ℓ) in
def exchange (s n : ℕ) : Gate Digit (Fin ℓ) := ((register ℓ 0 s n).exists_swap (K' := register ℓ 1 s n) (disjoint_block (by simp))).choose

theorem exchange_on : GateOn (block 0 s 0 n ∪ block 1 s 0 n) (exchange ℓ s n).1 := by
  unfold exchange; generalize_proofs h; exact h.choose_spec.1

@[simp] theorem read_exchange (x) : (register ℓ 0 s n).read (pull (exchange ℓ s n) x) = (register ℓ 1 s n).read x ∧
    (register ℓ 1 s n).read (pull (exchange ℓ s n) x) = (register ℓ 0 s n).read x := by
  unfold exchange; generalize_proofs h; exact h.choose_spec.2 x

@[simp] theorem coefficient_exchange (x) : coefficient 0 n b (pull (exchange ℓ s n) x) = coefficient 1 n b x ∧
    coefficient 1 n b (pull (exchange ℓ s n) x) = coefficient 0 n b x := by simp [coefficient_eq_read]

@[simp] theorem exchange_inr (x) : pull (exchange ℓ s n) x ∘ .inr = x ∘ .inr := funext fun _ => exchange_on.inv.writes x _ (by simp)

private def linearPerm (n : ℕ) : GL (Fin s) ℤ_[ℓ] →* Equiv.Perm (Fin s → ZMod (ℓ ^ n)) := MonoidHom.toHomPerm <|
  .comp (N := Matrix (Fin s) (Fin s) (ZMod (ℓ ^ n))) ⟨⟨mulVec, funext one_mulVec⟩, fun g h => funext fun v => (mulVec_mulVec v g h).symm⟩
    ((PadicInt.toZModPow n).mapMatrix.toMonoidHom.comp (Units.coeHom _))

def linear (r n : ℕ) : GL (Fin s) ℤ_[ℓ] →* Gate Digit (Fin ℓ) := (register ℓ r s n).perm.comp (linearPerm n)

theorem read_linear (g : GL (Fin s) ℤ_[ℓ]) (x) :
    (register ℓ r s n).read (pull (linear r n g) x) = (PadicInt.toZModPow n).mapMatrix g⁻¹.1 *ᵥ (register ℓ r s n).read x :=
  (register ℓ r s n).read_perm (linearPerm n g) x

theorem coefficient_linear (g : GL (Fin s) ℤ_[ℓ]) (x) : coefficient r n b (pull (linear r n g) x) = coefficient r n (b ᵥ* g⁻¹.1) x := by
  simp only [coefficient_eq_read, read_linear, residue_vecMul, dotProduct_mulVec]

theorem linear_on (g : GL (Fin s) ℤ_[ℓ]) : GateOn (block r s 0 n) (linear r n g).1 := (register ℓ r s n).perm_on (linearPerm n g)
theorem linear_apply (g : GL (Fin s) ℤ_[ℓ]) (x) {i} (h : i ∉ block r s 0 n) : pull (linear r n g) x i = x i := (linear_on g).inv.writes x i h
@[simp] theorem linear_inr (g : GL (Fin s) ℤ_[ℓ]) (x) : pull (linear r n g) x ∘ .inr = x ∘ .inr := funext fun _ => linear_apply g x (by simp)

theorem coefficient_linear_ne (d : r' ≠ r) (g : GL (Fin s) ℤ_[ℓ]) (x) : coefficient r' m b (pull (linear r n g) x) = coefficient r' m b x :=
  coefficient_eq_of_block (fun _ => linear_apply g x) d

theorem linear_eq_one {g : GL (Fin s) ℤ_[ℓ]} (h : (PadicInt.toZModPow n).mapMatrix g.1 = 1) : linear r n g = 1 := by
  rw [← inv_eq_one, ← map_inv]
  exact gate_ext fun x => (register ℓ r s n).ext (by rw [read_linear, inv_inv, h]; simp) fun _ => linear_apply _ x

theorem linear_mul_push (h : Finitary e) (g : GL (Fin s) ℤ_[ℓ]) : linear r n g * push r n e = push r n (g.1 *ᵥ e ·) * linear r n g :=
  gate_ext fun x => (register ℓ r s n).ext
    (by simp only [pull_mul, read_linear, read_push h, read_push (h.map (g.1 *ᵥ ·)), mulVec_add, ← residue_mulVec]; simp)
    fun _ m => by simp only [pull_mul, linear_apply _ _ m, push_apply _ m]

@[simp] theorem coefficient_control (γ : Gate ℕ (Fin ℓ)) (x) : coefficient r n b (pull (control γ) x) = coefficient r n b x := rfl

theorem control_mul_push (h : Finitary e) (γ : Gate ℕ (Fin ℓ)) : control γ * push r n e = push r n (fun u => e (pull γ u)) * control γ :=
  gate_ext fun x => (register ℓ r s n).ext ((read_push h _).trans (read_push (h.gate γ⁻¹) x).symm) fun
    | .inl _, m => by simp [push_apply _ m]
    | .inr i, m => (push_apply _ m).trans (show pull γ (x ∘ .inr) i = pull γ (pull (push r n _) x ∘ .inr) i by rw [push_inr])

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Consequences/EulerProducts.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open NumberField IsDedekindDomain Filter Set Complex
open Statement (factorAt)
variable {k : Type} [Field k] [NumberField k] {good good' : Set (HeightOneSpectrum (𝓞 k))} {α α' : HeightOneSpectrum (𝓞 k) → Multiset ℂ}
  {𝔭 : HeightOneSpectrum (𝓞 k)} {p d r : ℕ} {s : ℂ}

theorem existsUnique_under (𝔭 : HeightOneSpectrum (𝓞 k)) : ∃ p : ℕ, p.Prime ∧ ∀ q : ℕ, q.Prime → ((q : 𝓞 k) ∈ 𝔭.asIdeal ↔ p = q) := by
  have := 𝔭.asIdeal.finiteQuotientOfFreeOfNeBot 𝔭.ne_bot
  have prime := CharP.prime_ringChar (𝓞 k ⧸ 𝔭.asIdeal)
  exact ⟨_, prime, fun q h => by rw [← Nat.prime_dvd_prime_iff_eq prime h, ← ringChar.spec, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]⟩

theorem finite_over (good : Set (HeightOneSpectrum (𝓞 k))) (h : p.Prime) : {𝔭 ∈ good | (p : 𝓞 k) ∈ 𝔭.asIdeal}.Finite :=
  (Ideal.finite_factors (I := .span {(p : 𝓞 k)}) (by simpa using h.ne_zero)).subset fun _ m => Ideal.dvd_span_singleton.2 m.2

theorem eventually_over {Q : HeightOneSpectrum (𝓞 k) → Prop} :
    (∀ᶠ 𝔭 in cofinite, Q 𝔭) ↔ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭, (p : 𝓞 k) ∈ 𝔭.asIdeal → Q 𝔭 := by
  choose u prime iff using existsUnique_under (k := k)
  rw [← Nat.cofinite_eq_atTop]
  refine ⟨fun h => ((eventually_cofinite.1 h).image u).eventually_cofinite_notMem.mono fun p n hp 𝔭 m => by_contra fun c => n ⟨𝔭, c, (iff 𝔭 p hp).1 m⟩, fun h => ?_⟩
  exact eventually_cofinite.2 (((eventually_cofinite.1 h).biUnion fun p m => finite_over (k := k) univ (of_not_imp m)).subset fun 𝔭 n =>
    have m := (iff 𝔭 _ (prime 𝔭)).2 rfl; mem_biUnion (x := u 𝔭) (fun h => n (h (prime 𝔭) 𝔭 m)) ⟨trivial, m⟩)

theorem Continues.change {n z} (h : Continues (factorsOver good α) n r z) (e : ∀ᶠ 𝔭 in cofinite, (𝔭 ∈ good ↔ 𝔭 ∈ good') ∧ α 𝔭 = α' 𝔭) :
    Continues (factorsOver good' α') n r z := h.congr <| (eventually_over.1 e).mono fun p e prime s _ =>
  finprod_mem_congr (ext fun 𝔭 => and_congr_left fun m => (e prime 𝔭 m).1) fun 𝔭 m => by rw [eulerFactor, (e prime 𝔭 m.2).2]; rfl

theorem two_le_normOf (𝔭 : HeightOneSpectrum (𝓞 k)) : 2 ≤ normOf 𝔭 := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭

theorem norm_term_le {z : ℂ} (h : ‖z‖ ≤ 1) (𝔭 : HeightOneSpectrum (𝓞 k)) (s : ℂ) : ‖z * (normOf 𝔭 : ℂ) ^ (-s)‖ ≤ ((normOf 𝔭 : ℝ) ^ s.re)⁻¹ := by
  grw [norm_mul, h, one_mul, cpow_neg, norm_inv, norm_natCast_cpow_of_pos (two_pos.trans_le (two_le_normOf 𝔭))]

theorem term_ne_zero {z : ℂ} (h : ‖z‖ ≤ 1) (l : 0 < s.re) : 1 - z * (normOf 𝔭 : ℂ) ^ (-s) ≠ 0 := fun e => by
  simpa [← sub_eq_zero.1 e] using (norm_term_le h 𝔭 s).trans_lt (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (mod_cast two_le_normOf 𝔭) l))

def units : Submonoid (ℂ → ℂ) where
  carrier := {f | ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ f s ∧ f s ≠ 0}
  one_mem' _ _ := ⟨analyticAt_const, one_ne_zero⟩
  mul_mem' f g s l := ⟨(f s l).1.mul (g s l).1, mul_ne_zero (f s l).2 (g s l).2⟩

theorem inv_mem_units {f} (h : f ∈ units) : f⁻¹ ∈ units := fun s l => ⟨(h s l).1.inv (h s l).2, inv_ne_zero (h s l).2⟩

theorem eulerFactor_mem (b : ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) : eulerFactor α 𝔭 ∈ units := by
  have : NeZero (normOf 𝔭) := ⟨(two_pos.trans_le (two_le_normOf 𝔭)).ne'⟩
  have (z) (m : z ∈ α 𝔭) : (fun s => 1 - z * (normOf 𝔭 : ℂ) ^ (-s)) ∈ units := fun s l => ⟨Differentiable.analyticAt (by fun_prop) _, term_ne_zero (b z m) l⟩
  convert inv_mem_units (multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 this))
  ext; simp [eulerFactor, Pi.multiset_prod_apply]

theorem factorsOver_mem (b : ∀ 𝔭 ∈ good, ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) (h : p.Prime) : factorsOver good α p ∈ units := by
  convert prod_mem (t := (finite_over good h).toFinset) fun 𝔭 m => eulerFactor_mem (b 𝔭 ((Finite.mem_toFinset _).1 m).1)
  ext; rw [Finset.prod_apply]; exact finprod_mem_eq_finite_toFinset_prod _ _

theorem factorAt_mem {a : ℝ → ℂ} {d : ℝ} (b : ∀ ξ, ‖a ξ‖ ≤ d) (h : p.Prime) : factorAt a p ∈ units := fun _ l =>
  ⟨(Zeros.LFun.differentiableOn_loc (b := fun j => a (j * Real.log p)) h fun _ _ => b _).cexp.analyticAt ((Zeros.LFun.isOpen_re 0).mem_nhds l), exp_ne_zero _⟩

set_option maxHeartbeats 2400000 in
theorem multipliable_euler (b : ∀ 𝔭 ∈ good, (α 𝔭).card ≤ d ∧ ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) (l : 1 < s.re) : Multipliable fun 𝔭 : good => eulerFactor α 𝔭 s := by
  refine (Summable.hasSum (f := fun 𝔭 : good => -((α 𝔭).map fun z => log (1 - z * (normOf 𝔭.1 : ℂ) ^ (-s))).sum) ?_).cexp.multipliable.congr fun 𝔭 => ?_
  · refine ((((Statement.Hecke.summable_ideals k l).comp_injective (i := fun 𝔭 : good => 𝔭.1.asIdeal)
      fun _ _ e => Subtype.ext (HeightOneSpectrum.ext e)).mul_left (3 / 2)).mul_left (d : ℝ)).of_norm_bounded fun 𝔭 => ?_
    grw [norm_neg, norm_multiset_sum_le, Function.comp, ← (b 𝔭 𝔭.2).1, ← nsmul_eq_mul, Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 fun z m => ?_)).trans_eq (by rw [Multiset.card_map])
    have le := (norm_neg _).trans_le (norm_term_le ((b 𝔭 𝔭.2).2 z m) 𝔭.1 s)
    have two : (2 : ℝ) ≤ normOf 𝔭.1 := mod_cast two_le_normOf _
    refine (norm_log_one_add_half_le_self (le.trans ?_)).trans (mul_le_mul_of_nonneg_left le (by norm_num))
    rw [one_div]; exact inv_anti₀ two_pos (two.trans (Real.self_le_rpow_of_one_le (by linarith) l.le))
  · rw [Function.comp, exp_neg, exp_multiset_sum, Multiset.map_map]
    exact congrArg (·.prod⁻¹) (Multiset.map_congr rfl fun z m => exp_log (term_ne_zero (𝔭 := 𝔭.1) ((b 𝔭 𝔭.2).2 z m) (one_pos.trans l)))

theorem hasProd_over {f : HeightOneSpectrum (𝓞 k) → ℂ} {x : ℂ} (h : HasProd (good.mulIndicator f) x) :
    HasProd (fun p : ℕ => if p.Prime then ∏ᶠ 𝔭 ∈ {𝔭 ∈ good | (p : 𝓞 k) ∈ 𝔭.asIdeal}, f 𝔭 else 1) x := by
  choose u prime iff using existsUnique_under (k := k)
  refine ((Equiv.sigmaFiberEquiv u).hasProd_iff.2 h).sigma fun p => (hasProd_subtype_iff_mulIndicator (s := u ⁻¹' {p}) (f := good.mulIndicator f)).2 ?_
  rw [mulIndicator_mulIndicator, inter_comm]
  split_ifs with hp
  · have fin := (finite_over good hp).subset (mulSupport_mulIndicator_subset (f := f))
    rw [show good ∩ u ⁻¹' {p} = {𝔭 ∈ good | (p : 𝓞 k) ∈ 𝔭.asIdeal} by ext; simp [iff _ p hp], finprod_mem_def, ← tprod_eq_finprod (L := .unconditional _) fin]
    exact (multipliable_of_hasFiniteMulSupport fin).hasProd
  · simp [show u ⁻¹' {p} = ∅ from eq_empty_of_forall_notMem fun 𝔭 (e : _ = _) => hp (e ▸ prime 𝔭)]

theorem hasProd_factorsOver {x : ℂ} (h : HasProd (fun 𝔭 : good => eulerFactor α 𝔭 s) x) :
    HasProd (fun p : ℕ => if p.Prime then factorsOver good α p s else 1) x := by
  unfold factorsOver; exact hasProd_over (f := (eulerFactor α · s)) (by rwa [← hasProd_subtype_iff_mulIndicator, Function.comp_def])

theorem Continues.exists_isLFunction {z} (h : Continues (factorsOver good α) (Module.finrank ℚ k * d) r z)
    (b : ∀ 𝔭 ∈ good, (α 𝔭).card ≤ d ∧ ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) : ∃ F, IsLFunction good α d r F ∧ zerosAt F = z := by
  obtain ⟨a, o, e⟩ := h
  obtain ⟨N, e⟩ := eventually_atTop.1 e
  obtain ⟨F, prod, holo, riemann, order, Q, ε, Λ, pos, norm, eq, entire, reflect⟩ := exists_completed o.formula N
  let g (s) := ∏ p ∈ N.primesBelow, factorsOver good α p s
  have unit : g ∈ units := by
    simpa only [Finset.prod_fn] using prod_mem (t := N.primesBelow) fun p m => factorsOver_mem (fun 𝔭 m => (b 𝔭 m).2) (Nat.prime_of_mem_primesBelow m)
  have zeros : zerosAt (F * g) = z := funext fun t => by
    have l : 0 < (1 / 2 + t * I : ℂ).re := by simp
    rw [zerosAt, analyticOrderNatAt, analyticOrderAt_mul (holo.analyticAt ((Zeros.LFun.isOpen_re 0).mem_nhds l)) (unit _ l).1, order,
      (unit _ l).1.analyticOrderAt_eq_zero.2 (unit _ l).2]; simp
  refine ⟨F * g, ⟨fun s l => ?_, holo.mul fun s l => (unit s l).1.differentiableWithinAt,
    fun s l e => riemann s l ((mul_eq_zero.1 e).resolve_right (unit s l).2), by simpa only [ZeroCountNearHeightLE, zeros] using count_le o,
    a, N, Q, ε, Λ, o.measurable, mod_cast o.bound, pos, norm, fun s l => ⟨fun p le prime => e p le prime s l, ?_⟩, entire.1, entire.2, reflect⟩, zeros⟩
  · obtain ⟨x, all⟩ := multipliable_euler b l
    have far : HasProd ({p : ℕ | p.Prime ∧ N ≤ p}.mulIndicator (factorsOver good α · s)) (F s / (s - 1) ^ r) := by
      rw [← hasProd_subtype_iff_mulIndicator]; exact (prod s l).congr_fun fun p => (e p p.2.2 p.2.1 s (one_pos.trans l)).symm
    have := (hasProd_factorsOver all).unique ((far.mul ((hasProd_subtype_iff_mulIndicator).1 (N.primesBelow.hasProd (factorsOver good α · s)))).congr_fun fun p => ?_)
    · rwa [Pi.mul_apply, mul_div_right_comm, ← this]
    by_cases prime : p.Prime <;> by_cases le : N ≤ p <;> simp [mulIndicator_apply, Nat.mem_primesBelow, prime, le, ← not_le (a := N)]
  · have := (unit s l).2
    rw [eq s l, Finset.prod_div_distrib, Pi.mul_apply]
    change _ = _ * (_ / g s) * _
    field_simp

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- SlidingFunctions/Consequences/MaximumPrinciple.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Topology Set MeasureTheory Zeros ComplexConjugate
open Complex (I)
open scoped ContDiff
variable {Z : Flow} {𝓔 : Energy Z} (S : Spectrum Z) {A B : Z → ℝ} {χ : Z → ℂ}

theorem terms_shift (π) (a : IsBdd A) (b : IsBdd B) : (Continuous fun z => S.terms (fun χ t => (trace χ t (shift z A)).re) π) ∧
    ∫ z, S.terms (fun χ t => (trace χ t (shift z A)).re) π * B z = S.terms (fun χ t => (trace χ t (conv A B)).re) π := by
  obtain ⟨χ, t⟩ := π
  by_cases e : S.m χ t = 0
  · simp [Spectrum.terms, e, continuous_const]
  obtain ⟨σ, -, rfl⟩ := S.irr e
  have c : Continuous fun z => trace σ.char t (shift z A) := by
    have := σ.continuous; simp only [σ.trace_eq t (a.shift _), σ.hat_shift _ a]; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)
  refine ⟨(Complex.continuous_re.comp c).const_mul _, ?_⟩
  have : trace σ.char t (conv A B) = ∫ z, B z • trace σ.char t (shift z A) := by
    rw [σ.trace_eq t (a.conv b), σ.hat_conv _ a b]
    conv_lhs => arg 1; rhs; rw [URep.hat]
    rw [mul_matrixIntegral (σ.integrable_hat _ b), trace_matrixIntegral]
    · simp [σ.trace_eq t (a.shift _), σ.hat_shift _ a, mul_assoc]
    · exact fun i j => integrable_finsetSum _ fun k _ => (σ.integrable_hat _ b k j).const_mul _
  simp only [Spectrum.terms, mul_assoc, integral_const_mul, this, ← RCLike.re_to_complex, ← integral_re (b.integrable_smul c)]
  simp [mul_comm]

theorem hasSum_conv (a : A ∈ flowTestFunctions Z) (b : IsBdd B) : HasSum (S.terms fun χ t => (trace χ t (conv A B)).re) (∫ z, 2 * S.τ (shift z A) * B z) := by
  obtain ⟨c, s, h⟩ := S.exists_bound_shift a
  have k (π) := terms_shift S π (flowTestFunctions.isBdd a) b
  have := s.countable_support.to_subtype
  have zero (π) (e : c π = 0) (z) : S.terms (fun χ t => (trace χ t (shift z A)).re) π = 0 := by simpa [e] using h z π
  have := hasSum_integral_of_dominated_convergence (μ := volume) (F := fun (π : c.support) z => S.terms (fun χ t => (trace χ t (shift z A)).re) π * B z)
    (fun π z => c π * Real.exp (2⁻¹ * Z.pos z) * |B z|) (fun π => (b.continuous_mul (k π).1).integrable.1)
    (fun π => .of_forall fun z => norm_mul_le_of_le (h z π) le_rfl) (.of_forall fun z => ((s.subtype _).mul_right _).mul_right _)
    (by simp only [tsum_mul_right]; exact (b.abs.continuous_mul (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))).integrable)
    (.of_forall fun z => ((hasSum_subtype_iff_of_support_subset (s := c.support) (f := S.terms fun χ t => (trace χ t (shift z A)).re) fun ⦃π⦄ => mt (zero π · z)).2 (S.hasSum_τ (flowTestFunctions.shift a z))).mul_right (B z))
  simp only [(k _).2] at this
  exact (hasSum_subtype_iff_of_support_subset (s := c.support) (f := S.terms fun χ t => (trace χ t (conv A B)).re) fun ⦃π⦄ => mt fun e => by simp [← (k π).2, zero π e]).1 this

def hidden (A : Z → ℝ) (z : Z) : ℝ := mass A * Z.exp z + comass A - 2 * S.τ (shift z (transpose A))

theorem continuous_hidden (a : A ∈ flowTestFunctions Z) : Continuous (hidden S A) := .sub ((Z.continuous_exp.const_mul (mass A)).add_const (comass A)) ((S.isTrace.continuous (flowTestFunctions.transpose a)).const_mul 2)

theorem hidden_add (a : A ∈ flowTestFunctions Z) (b : B ∈ flowTestFunctions Z) (c : ℝ) (z) : hidden S (A + c • B) z = hidden S A z + c * hidden S B z := by
  have t {A} (a : A ∈ flowTestFunctions Z) := flowTestFunctions.shift (flowTestFunctions.transpose a) z
  have : shift z (transpose (A + c • B)) = shift z (transpose A) + c • shift z (transpose B) := by ext; simp [shift, transpose]; ring
  simp only [hidden, this, S.isTrace.add (t a) ((flowTestFunctions Z).smul_mem c (t b)), S.isTrace.smul c (t b), mass_add (flowTestFunctions.isBdd a) ((flowTestFunctions.isBdd b).smul c),
    comass_add (flowTestFunctions.isBdd a) ((flowTestFunctions.isBdd b).smul c), mass_smul, comass_smul]; ring

theorem hasSum_hidden (a : A ∈ flowTestFunctions Z) (b : IsBdd B) :
    HasSum (S.terms fun χ t => (trace χ t (conv (transpose A) B)).re) (mass A * comass B + comass A * mass B - ∫ z, hidden S A z * B z) := by
  convert hasSum_conv S (flowTestFunctions.transpose a) b using 1
  have i := b.integrable_exp.const_mul (mass A)
  have j := (b.integrable (μ := volume)).const_mul (comass A)
  conv_lhs => rw [comass.eq_def B, mass.eq_def B]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i j, ← integral_sub (i.fun_add j) (b.continuous_mul (continuous_hidden S a)).integrable]
  congr 1; ext; rw [hidden]; ring

variable {S} (G : S.Gives 𝓔)

include G in
theorem integral_hidden (a : A ∈ flowTestFunctions Z) : -∫ z, hidden S A z * A⁻ z ≤ 2 * mass A⁻ * comass A⁻ := by
  obtain ⟨B, b, -, le⟩ := flowTestFunctions.dense ((flowTestFunctions.continuous a).neg.max (continuous_const (y := 0))) ((flowTestFunctions.isBdd a).neg.sup .zero).compact isOpen_univ (subset_univ _) one_pos
  have v : IsBdd A⁻ := (flowTestFunctions.isBdd a).neg.sup .zero
  have c := add_mem a b
  have f := (G.of_test c fun z => neg_le_iff_add_nonneg'.1 (le_of_max_le_left (le z).1)).1
  have g := (G.of_test b fun z => le_of_max_le_right (le z).1).1
  obtain ⟨f', g', sub⟩ := 𝓔.lattice f g
  have sup : (A + B) ⊔ B = A + B + A⁻ := by ext z; simp [negPart_def]; grind
  have inf : (A + B) ⊓ B = B + -A⁻ := by ext z; simp [negPart_def]; grind
  rw [sup] at f' sub; rw [inf] at g' sub
  have := hasSum_le (fun π => ?_) (((hasSum_hidden S c v).add (hasSum_hidden S b v.neg)).mul_left 2)
    (((G.hasSum f').sub (G.hasSum f)).add ((G.hasSum g').sub (G.hasSum g)))
  · have e (z) := hidden_add S a b 1 z
    simp only [one_smul, one_mul] at e
    simp only [e, add_mul, Pi.neg_apply, mul_neg, integral_neg,
      integral_add (v.continuous_mul (continuous_hidden S a)).integrable (v.continuous_mul (continuous_hidden S b)).integrable] at this
    rw [mass_add (flowTestFunctions.isBdd c) v, comass_add (flowTestFunctions.isBdd c) v, mass_add (flowTestFunctions.isBdd b) v.neg, comass_add (flowTestFunctions.isBdd b) v.neg] at sub
    rw [← neg_one_smul ℝ A⁻, mass_smul, comass_smul] at sub this
    linarith
  by_cases z : S.m π.1 π.2 = 0
  · simp [Spectrum.terms, z]
  simp only [Spectrum.terms, Irr.normSq_add (S.irr z) _ (flowTestFunctions.isBdd c) v, Irr.normSq_add (S.irr z) _ (flowTestFunctions.isBdd b) v.neg, normSq_neg]
  linarith [mul_nonneg (S.zero_le_m π.1 π.2) (Irr.normSq_nonneg (S.irr z) π.2 v)]

include G in
theorem maximum_principle (a : A ∈ flowTestFunctions Z) (n : 0 ≤ A) (one : A 1 = 0) : 2 * S.τ A ≤ mass A + comass A := by
  by_contra! l
  obtain ⟨c, lt, neg⟩ := exists_between (show hidden S A 1 < 0 by
    rw [hidden, show shift 1 (transpose A) = transpose A by ext; simp [shift], S.isTrace.transpose a]; simpa)
  obtain ⟨β, top, zero, k, mem⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : Z)))
    (isClosed_le (continuous_const (y := c)) (continuous_hidden S a)) (by simpa)
  obtain ⟨B, b, -, le⟩ := flowTestFunctions.dense β.continuous.neg k.neg isOpen_univ (subset_univ _) one_half_pos
  obtain ⟨M, bound⟩ := k.exists_bound_of_continuousOn (continuous_hidden S b).continuousOn
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (neg_pos.2 neg) (M + 2 * comass β)
  have t := add_mem a ((flowTestFunctions Z).smul_mem ε b)
  have key := integral_hidden G t
  have v : IsBdd (A + ε • B)⁻ := (flowTestFunctions.isBdd t).neg.sup .zero
  have cap : (A + ε • B)⁻ ≤ ε • ⇑β := fun z => max_le (by change -(A z + ε * B z) ≤ ε * β z; have lo : -β z ≤ B z := (le z).1; have ha : 0 ≤ A z := n z; nlinarith [mul_le_mul_of_nonneg_left lo pos.le]) (mul_nonneg pos.le (mem z).1)
  have heavy : 0 < mass (A + ε • B)⁻ := ((flowTestFunctions.continuous t).neg.max continuous_const).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    v.compact (negPart_nonneg (A + ε • B)) (lt_max_of_lt_left (by have := (le 1).2; simp [one, top rfl] at this ⊢; nlinarith)).ne'
  have := integral_mono (μ := volume) (v.continuous_mul (continuous_hidden S t)).integrable (v.integrable.const_mul (c + ε * M)) fun z => ?_
  · grw [this, integral_const_mul, ← mass, comass_mono v ((IsBdd.of_continuous β.continuous k).smul ε) cap, comass_smul] at key
    nlinarith
  by_cases e : β z = 0
  · simp only [show (A + ε • B)⁻ z = 0 from le_antisymm ((cap z).trans_eq (mul_eq_zero_of_right _ e)) (negPart_nonneg _), mul_zero, le_rfl]
  refine mul_le_mul_of_nonneg_right ?_ (negPart_nonneg _)
  grw [hidden_add S a b, ← bound z (subset_closure e), ← Real.le_norm_self, show hidden S A z ≤ c from (not_le.1 fun l => e (zero l)).le]

def transform (φ : ℝ → ℂ) (t : ℝ) : ℂ := ∫ ξ, φ ξ * Complex.exp ((1 / 2 + t * I) * ξ)

variable {φ : ℝ → ℂ}

theorem transform_decay (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) : ∃ C, ∀ t : ℝ, (1 + t ^ 2) * ‖transform φ t‖ ≤ C := by
  obtain ⟨C, c⟩ := tilde_decay (Complex.reCLM.contDiff.comp d) (k.comp_left rfl) 1
  obtain ⟨D, e⟩ := tilde_decay (Complex.imCLM.contDiff.comp d) (k.comp_left rfl) 1
  refine ⟨C + D, fun t => ?_⟩
  have i (f : ℂ →L[ℝ] ℝ) : Integrable fun ξ => (f ∘ φ) ξ * Complex.exp ((1 / 2 + t * I) * ξ) :=
    Continuous.integrable_of_hasCompactSupport (by have := d.continuous; fun_prop) ((k.comp_left f.map_zero).comp_left Complex.ofReal_zero).mul_right
  have : transform φ t = tilde (Complex.reCLM ∘ φ) t + I * tilde (Complex.imCLM ∘ φ) t := by
    rw [tilde, tilde, ← integral_const_mul, ← integral_add (i _) ((i _).const_mul _)]; simp only [← mul_assoc, ← add_mul]
    simp [transform, mul_comm I]
  grw [← c t, ← e t, this, norm_add_le]; simp [mul_add]

variable (S) in
theorem hasSum_character (m : χ ∈ Irr Z) (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    HasSum (fun t => S.m χ (-t) * (transform φ t).re) (2 * S.τ fun z => (φ (Z.pos z) * χ z).re) := by
  classical
  obtain ⟨D, le⟩ := transform_decay d k
  obtain ⟨X, sum⟩ : Summable fun t => S.m χ (-t) * (transform φ t).re := (((S.summable χ).comp_injective neg_injective).mul_right D).of_norm_bounded fun t => by
    have := S.zero_le_m χ (-t)
    grw [Function.comp, ← le t, norm_mul, Real.norm_of_nonneg this, Real.norm_eq_abs, Complex.abs_re_le_norm]; exact le_of_eq (by field_simp)
  have t : (fun z => (φ (Z.pos z) * χ z).re) ∈ flowTestFunctions Z := by obtain ⟨σ, -, rfl⟩ := m; exact flowTestFunctions.re_mem d k σ.char_mem
  have single (ψ : Z → ℂ) {f : ℝ → ℝ} {x} (s : HasSum f x) : HasSum (fun π : (Z → ℂ) × ℝ => if π.1 = ψ then f π.2 else 0) x :=
    ((Prod.mk_right_injective ψ).hasSum_iff (by rintro ⟨a, b⟩; simp +contextual [eq_comm])).1 (by simpa [Function.comp_def])
  rwa [(S.hasSum_τ t).unique (((single (star χ) (sum.div_const 2)).add (single χ ((Equiv.neg ℝ).hasSum_iff.2 (sum.div_const 2)))).congr_fun ?_), add_halves]
  rintro ⟨ψ, t⟩
  have e : S.m ψ t * (trace ψ t fun z => (φ (Z.pos z) * χ z).re).re =
      S.m ψ t * ((transform φ t * (if ψ = star χ then 1 else 0) + transform (conj ∘ φ) t * if ψ = χ then 1 else 0) / 2).re := by
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => congrArg _ ?_)
    have n := S.irr z
    have part {φ : ℝ → ℂ} {χ} (c : Continuous φ) (k : HasCompactSupport φ) (m : χ ∈ Irr Z) := And.intro
      (show Integrable fun z => φ (Z.pos z) * Complex.exp ((1 / 2 + t * I) * Z.pos z) * (ψ z * conj (χ z)) from Continuous.integrable_of_hasCompactSupport
        (by have := Irr.continuous n; have := Irr.continuous m; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) (hasCompactSupport_comp_pos k).mul_right.mul_right)
      (integral_pos_mul (fun ξ => φ ξ * Complex.exp ((1 / 2 + t * I) * ξ)) (c := fun z => ψ z * conj (χ z)) (by simp [Irr.real_mul m, Irr.real_mul n]))
    obtain ⟨i, e⟩ := part d.continuous k (Irr.star m)
    obtain ⟨j, f⟩ := part (Complex.continuous_conj.comp d.continuous) (k.comp_left (map_zero _)) m
    rw [← Irr.orthonormal n (Irr.star m), ← Irr.orthonormal n m, transform, transform, ← e, ← f, ← integral_add i j, ← integral_div, trace]
    congr 1; ext z; rw [Complex.re_eq_add_conj]; simp; ring
  have neg : transform (conj ∘ φ) t = conj (transform φ (-t)) := by simp [transform, ← integral_conj, ← Complex.exp_conj, map_ofNat]
  rw [Spectrum.terms, e, add_div, Complex.add_re, mul_add]
  congr 1 <;> dsimp only <;> split_ifs with q
  · simp [q, ← S.conj χ (-t)]; ring
  · simp
  · simp [q, neg]; ring
  · simp

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- CodesAndCurves/Rigidity/Sheaves.lean
section
noncomputable section
namespace GaussianFoundations.Rigid
open Lin.Sub Rules Sheaf Filter
variable {L K : Lin} [World L] [World K] [Sheaves L] [Sheaves K] {ι κ : Type} [Finite ι] [Finite κ] {P : Class L} {φ : PartialRankEmbedding P K}

def Match (φ : PartialRankEmbedding P K) (F : L.Sheaf ι) (G : K.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι), P X ∧ Bdl X ∧ (sheaf X).map f = F ∧ (sheaf (φ X)).map f = G

private theorem fibre_eq {α β : Type} [Finite α] [Finite β] {X : L.Sub α} {Y : L.Sub β} (b : Bdl X) (b' : Bdl Y) (f : Mat α ι) (f' : Mat β κ)
    (g : Mat ι κ) : (sheaf (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst))).map (f.comp .fst) = (sheaf X).map f ⊓ ((sheaf Y).map f').comap g := by
  rw [sheaf_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_prod b b', sheaf_ker]
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [Lin.Sub.mem_map, mem_inf, mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩

variable {F F' : L.Sheaf ι} {G G' : K.Sheaf ι}

namespace Match

theorem match_sheaf_of_bundle {X : L.Sub ι} (m : P X) (b : Bdl X) : Match φ (sheaf X) (sheaf (φ X)) := ⟨ι, ‹_›, X, 1, m, b, by simp⟩
theorem mem : Match φ F G → images P F := fun ⟨κ, _, X, f, m, b, e, _⟩ => ⟨κ, _, X, f, m, b, e⟩

protected theorem map (g : Mat ι κ) : Match φ F G → Match φ (F.map g) (G.map g) :=
  fun ⟨_, _, X, f, m, b, e, e'⟩ => ⟨_, _, X, g.comp f, m, b, by rw [← e, Lin.Sub.map_map], by rw [← e', Lin.Sub.map_map]⟩

variable (S : Scales φ 1)
include S

theorem fibre (g : Mat ι κ) {F' G'} : Match φ F G → Match φ F' G' → Match φ (F ⊓ Lin.Sub.comap g F') (G ⊓ Lin.Sub.comap g G') := by
  rintro ⟨_, _, X, f, m, b, rfl, rfl⟩ ⟨_, _, Y, f', m', b', rfl, rfl⟩
  refine ⟨_, _, _, _, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), fibre_eq b b' f f' g, ?_⟩
  rw [φ.map_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), φ.map_prod m m', φ.map_comap _ P.bot, φ.map_bot, fibre_eq (S.bdl m b) (S.bdl m' b')]

protected theorem inf (h : Match φ F G) (h' : Match φ F' G') : Match φ (F ⊓ F') (G ⊓ G') := by simpa using fibre S 1 h h'

protected theorem comap (h : Match φ F G) (g : Mat κ ι) : Match φ (F.comap g) (G.comap g) := by simpa using fibre S g (match_sheaf_of_bundle P.top Bdl.top) h

protected theorem sup (h : Match φ F G) (h' : Match φ F' G') : Match φ (F ⊔ F') (G ⊔ G') := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap S _).inf S (h'.comap S _)).map _

protected theorem move (g) : Match φ F G → Match φ (move g F) (move g G) := by
  rintro ⟨_, _, X, f, m, b, rfl, rfl⟩
  exact ⟨_, _, perm g X, f, S.copious.perm g m, by simpa, by simp [move_sheaf], by simp [move_sheaf, S.map_perm g m]⟩

theorem numbers (h : Match φ F G) : rk (sat G) = rk (sat F) ∧ height G = height F ∧ ∀ w, H0 ⊥ G w = H0 ⊥ F w := by
  obtain ⟨_, _, X, f, m, b, rfl, rfl⟩ := h
  have b' := S.bdl m b; have m' : P (X ⊓ ker f) := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have s : IsSubbundlePair (X ⊓ ker f) X := ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), b, inf_le_left⟩
  have e : φ X ⊓ ker f = φ (X ⊓ ker f) := by rw [φ.map_inf m (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), φ.map_comap _ P.bot, φ.map_bot]
  refine ⟨?_, ?_, fun w => ?_⟩
  · rw [Hom.map_map, Hom.map_map, sat_sheaf b, sat_sheaf b', ← φ.map_map f m, φ.rk_eq (P.map m)]
  · rw [height_map_sheaf f b, height_map_sheaf f b', e, S.ht_eq m b, S.ht_eq m' s.1, one_mul, one_mul]
  · rw [H0_map_sheaf f b, H0_map_sheaf f b', e]; simpa using S.h0_eq m' m s w

theorem le_iff (h : Match φ F G) (h' : Match φ F' G') : G ≤ G' ↔ F ≤ F' := by
  have k {L : Lin} [World L] [Sheaves L] (F F' : L.Sheaf ι) : F ≤ F' ↔ rk (sat F) ≤ rk (sat (F ⊓ F')) ∧ height (F ⊓ F') ≤ height F :=
    ⟨fun l => by rw [inf_eq_left.2 l]; simp, fun h => inf_eq_left.1 (eq_of_le inf_le_left (sat_eq_of_rk_le inf_le_left h.1).ge h.2)⟩
  have a := h.numbers S; have b := (h.inf S h').numbers S
  rw [k, k, a.1, a.2.1, b.1, b.2.1]

theorem unique (h : Match φ F G) (h' : Match φ F' G) : F = F' := ((h.le_iff S h').1 le_rfl).antisymm ((h'.le_iff S h).1 le_rfl)

end Match

namespace Scales
variable (S : Scales φ 1)
include S

section
variable [Places L] (s : HasManyDisjointDivisors (images P)) (dense : ∀ A : L.Sub Unit, P A → ∀ ε > 0, ∃ B, (P B ∧ Bdl B) ∧ dist A B < ε)
include s dense

theorem hp_le {A : L.Sub Unit} (m : P A) (b w : ℝ) : hp b (φ A) w ≤ hp b A w := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  wlog a : Bdl A generalizing A η
  · obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (half_pos hη) |b|
    obtain ⟨B, k, near⟩ := dense A m ε hε
    grw [hp_le_hp_add_mul_exc b _ (φ B), this k.1 _ (half_pos hη) k.2, hp_le_hp_add_mul_exc b B A, φ.exc_apply_apply m k.1]
    nlinarith [abs_nonneg b, dist_eq_excess_add_excess A B]
  refine Rules.hp_le fun X x => ?_
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hη (2 + ht (φ A) + |w|)
  obtain ⟨I, ⟨_, _, Y, f, y, y', e⟩, r, hI, up⟩ := s.collect a b hε
  obtain ⟨J, k⟩ : ∃ J, Match φ I J := ⟨_, _, _, Y, f, y, y', e, rfl⟩
  obtain ⟨U, cU, oX, oA⟩ := Site.exists_large ((eventually_on X).and (eventually_on (φ A)))
  obtain ⟨V, cV, oJ⟩ := exists_lies J
  obtain ⟨g, dg⟩ := Site.exists_disjoint cV cU
  replace oJ := Lies.image oJ g
  obtain ⟨G, -, -, le, -, low⟩ := exists_induced (b := b) (ε := ε) x (S.bdl m a) (Lies.apart oJ (lies_sheaf oX) dg.symm)
    (Lies.apart oJ (lies_sheaf oA) dg.symm) (by simpa [(k.numbers S).1] using r) (by simpa [(k.numbers S).2.1] using hI)
  have := (le_H0 bot_le le w).trans (((((Match.match_sheaf_of_bundle m a).sup S (k.move S g)).numbers S).2.2 w).trans_le (up g w))
  simp only [height_bot, Lax.map_bot, rk_bot] at this; linarith [low w]

theorem subbundle_of_image_subbundle {C : Constants L} (l : C.toClass ≤ P) {A : L.Sub ι} (m : P A) (h : Bdl (φ A)) : Bdl A := by
  cases isEmpty_or_nonempty ι
  · rw [show A = ⊥ from le_bot_iff.1 fun x _ => Subsingleton.elim x 0]; exact Bdl.bot
  obtain ⟨Φ, p, c, i⟩ := exists_packing C.ample ι A
  refine bundle_of_bundle_pack p (C.bundle_of_constant c) i ?_
  replace h := map_pack φ (l c) m ▸ Bdl.pack (S.bdl (l c) (C.bundle_of_constant c)) h
  replace m := P.pack (l c) m
  generalize pack Φ A = A at *
  refine (subbundle_of_h0_bound (c := ht (φ A) + 1) (.of_forall fun w => ?_)).1
  obtain ⟨b, k⟩ := exists_hp_le A w one_pos
  linarith [S.hp_le s dense m b w, h0_le_hp b (φ A) w, φ.rk_eq m ▸ le_h0_bot h le_rfl w]

end

theorem sections {I : Type} {C : Constants L} {C' : Constants K} {A : I → L.Sub Unit} {A' : I → K.Sub Unit} (σ : Sections C A) (ψ : Emb L K)
    (lC : C.toClass ≤ P) (lP : P ≤ C.regular A) (same : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, C X → φ X = ψ X)
    (const : ∀ {ι : Type} [Finite ι] (Y : K.Sub ι), C' Y ↔ ∃ X, C X ∧ ψ X = Y)
    (reg : ∀ {ι : Type} [Finite ι] {Y : K.Sub ι}, C'.regular A' Y → Bdl Y → ∃ X, P X ∧ Bdl X ∧ φ X = Y) :
    ∃ σ' : Sections C' A', σ'.sites = σ.sites := by
  classical
  let B {ι : Type} [Finite ι] (G : K.Sheaf ι) : L.Sheaf ι := if h : ∃ F, Match φ F G then h.choose else ⊥
  have eq {ι : Type} [Finite ι] {F} {G : K.Sheaf ι} (h : Match φ F G) : B G = F :=
    (dite_eq_left_of_eq_true (eq_true ⟨F, h⟩)).trans (Match.unique S (Exists.choose_spec (p := (Match φ · G)) _) h)
  have mv {ι : Type} [Finite ι] g (G : K.Sheaf ι) : B (move g G) = move g (B G) := by
    by_cases h : ∃ F, Match φ F G
    · rw [eq h.choose_spec, eq (h.choose_spec.move S g)]
    have : ¬∃ F, Match φ F (move g G) := fun ⟨_, k⟩ => h ⟨_, by simpa using k.move S g⁻¹⟩
    simp only [B, h, this, dite_false, Lax.map_bot]
  clear_value B
  have dom {ι : Type} [Finite ι] {G : K.Sheaf ι} (h : C'.sheavesOff A' σ.sites G) : Match φ (B G) G ∧ σ.Dom (B G) := by
    obtain ⟨⟨_, _, Y, f, r, b', e⟩, T, l, c, fix⟩ := h
    obtain ⟨X, m, b, rfl⟩ := reg r b'
    have k : Match φ _ G := ⟨_, _, X, f, m, b, rfl, e⟩
    exact ⟨eq k ▸ k, ⟨_, _, X, f, lP m, b, (eq k).symm⟩, T, l, c, fun g h => by rw [← mv, fix g h]⟩
  have pm {ι : Type} [Finite ι] g {X : L.Sub ι} (c : C X) : ψ (perm g X) = perm g (ψ X) := by rw [← same c, ← same (C.perm g c), S.map_perm g (lC c)]
  have on {ι : Type} [Finite ι] {T} {X : L.Sub ι} (c : C X) : On T (ψ X) ↔ On T X := by simp only [On, ← pm _ c, Emb.eq_iff]
  exact ⟨{
    sites := σ.sites
    countable := σ.countable
    T k w := ψ (σ.T k w)
    Γ k G := ψ (σ.Γ k (B G))
    const_T k w := (const _).2 ⟨_, σ.const_T k w, rfl⟩
    on_T k w := (on (σ.const_T k w)).2 (σ.on_T k w)
    T_mono k _ _ l := ψ.le_iff.2 (σ.T_mono k l)
    rk_T p l := by rw [ψ.rk_eq, σ.rk_T p l]
    map_T h _ l := by rw [← σ.map_T h l, Hom.map_map]
    const_Γ k _ := (const _).2 ⟨_, σ.const_Γ .., rfl⟩
    Γ_move k g G h := by rw [mv, σ.Γ_move k _ h, pm g (σ.const_Γ ..)]
    Γ_inf k _ _ h h' := by rw [eq ((dom h).1.inf S (dom h').1), σ.Γ_inf k (dom h).2 (dom h').2, Hom.map_inf]
    Γ_comap k f _ h := by rw [eq ((dom h).1.comap S f), σ.Γ_comap k f (dom h).2, Hom.map_comap]
    Γ_const k Y c' o := by
      obtain ⟨X, c, rfl⟩ := (const _).1 c'
      rw [eq (same c ▸ Match.match_sheaf_of_bundle (lC c) (C.bundle_of_constant c)), σ.Γ_const k c ((on c).1 o), Lax.map_right]
    comap_widen h _ := by rw [← Hom.map_comap, σ.comap_widen]
    rk_inf_T h p l := by rw [← Lax.map_left, ← Hom.map_inf, Emb.rk_eq, σ.rk_inf_T (dom h).2 p l, ((dom h).1.numbers S).2.2]
    generation f _ _ _ G h p l l' := by
      simp only [← Lax.map_left, ← Hom.map_inf, ← Hom.map_map, Emb.excess_hom_eq, (((dom h).1.map f).numbers S).1, H1, (dom h).1.numbers S]
      simpa [H1] using σ.generation f (dom h).2 p l l' }, rfl⟩

end Scales
end GaussianFoundations.Rigid
end
end

-- Integers/CommonExtension.lean
section
noncomputable section
namespace GaussianFoundations
open Probe Large
variable {L K : Lin} [World L] [World K]

theorem Sections.exists_map {I : Type} {C : Constants L} {A : I → L.Sub Unit} (σ : Sections C A) (φ : Ext L K) (k : φ.KeepsSlopes) :
    ∃ C' : Constants K, C.toClass ≤ C'.preimage φ.toHom ∧ Nonempty (Sections C' fun i => φ (A i)) := by
  have S : Rigid.Scales (φ.toPartialRankEmbedding (C.regular A)) 1 := ⟨zero_le_one, Constants.ample_regular.1, fun g Y _ => φ.map_perm g Y, fun _ => φ.bdl_iff.2,
    by simp +contextual [φ.ht_eq], fun _ _ h t => by simpa only [h0, HarderNarasimhanLattice.h0, Pi.zero_def, map_zero, one_mul, Emb.toPEmb_apply] using Ext.keepsSlopes_iff.1 k 0 h t⟩
  let C' : Constants K := ⟨C.image φ.toHom, ⟨⟨C.closed.image φ.toEmb, fun g _ ⟨X, x, e⟩ => ⟨_, C.perm g x, e ▸ φ.map_perm g X⟩⟩,
    fun ι _ _ => (C.ample.packing ι).elim fun Φ k => ⟨_, k.1.hom φ.toHom, Φ, k.2, rfl⟩⟩, fun ⟨_, x, e⟩ => e ▸ φ.neutral_iff.2 (C.neutral x)⟩
  have reg : C'.regular (fun i => φ (A i)) ≤ (C.regular A).image φ.toHom := by
    refine Constants.regular_le (Constants.closed_regular.image φ.toEmb) ?_ (fun _ _ _ ⟨X, x, e⟩ => ⟨X, Constants.regular_const x, e⟩)
      fun g i => ⟨perm g (A i), by simp, φ.map_perm ..⟩
    rintro ι _ _ _ q ⟨Y', y', rfl⟩ ⟨Y, y, rfl⟩ a
    have q' : IsSubbundlePair Y' Y := ⟨φ.bdl_iff.1 q.1, φ.bdl_iff.1 q.2, φ.le_iff.1 q.3⟩
    exact ⟨_, Constants.regular_step q' y' y a, by simpa using (S.step_eq y' y q' (Class.hasSteps_stepClosure _) one_pos a).symm⟩
  exact ⟨C', fun _ _ X x => ⟨X, x, rfl⟩, (S.sections (C' := C') σ φ.toEmb (fun _ _ _ => Constants.regular_const) le_rfl (fun _ => rfl) (fun _ => .rfl)
    fun r b => let ⟨X, x, e⟩ := reg r; ⟨X, x, φ.bdl_iff.1 (e ▸ b), e⟩).nonempty⟩

theorem Probe.exists_fixed [RichFamilyGivesCurve] (s : (Neutral : Class L).HasSwaps) : ∃ m : Extension L,
    ∀ {Z : Flow} {b : Bounds Z} {A : Z → L.Sub Unit}, Rich b Neutral A → A.Injective → Probe.Symmetric Neutral A →
      ∃ c : Curve m.N Z, c.A = (fun z => m.base (A z)) ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → c.C (m.base X) := by
  have : Nonempty (Extension L) := ⟨.self s⟩
  obtain ⟨m, h⟩ := Extension.exists_forall (fun (S : Set (L.Sub Unit)) (m : Extension L) => ∃ C : Constants m.N,
      Neutral ≤ C.preimage m.base.toHom ∧ Nonempty (Sections C fun X : S => m.base X.1)) fun S m m' ⟨φ, k, e⟩ ⟨C, l, ⟨σ⟩⟩ =>
    let ⟨C', l', h⟩ := σ.exists_map φ k.slopes
    ⟨C', fun _ _ _ n => by simpa [e] using l' (l n), by simpa only [e] using h⟩
  refine ⟨m, fun {Z b A} rich inj sym => ?_⟩
  obtain ⟨C, l, ⟨σ⟩⟩ := h (.range A) fun m => by
    obtain ⟨_, _, φ, k, s, h⟩ := RichFamilyGivesCurve.out (rich.map m.base (Q := Neutral) fun _ => m.base.neutral_iff.2)
      (m.base.isometry.injective.comp inj) (sym.map rich _)
    obtain ⟨c, e, const, -⟩ := h
    exact ⟨m.further φ k (s m.swaps), ⟨φ, k, fun _ _ _ => rfl⟩, c.C, fun _ _ _ n => const (m.base.neutral_iff.2 n),
      ⟨c.σ.restrict fun ⟨_, z, rfl⟩ => (congrArg (c.Reg ·) (congrFun e z)).mp (Constants.regular_self z)⟩⟩
  obtain ⟨c, rfl, e, -⟩ := (rich.map m.base (Q := C.toClass) fun _ n => l n).exists_curve (m.base.isometry.injective.comp inj)
    (σ.restrict fun z => Constants.regular_self (A := fun X : Set.range A => m.base X.1) ⟨_, z, rfl⟩) fun u n g z K k => sym.map rich _ u n g z K (C.neutral k)
  exact ⟨c, e, fun n => l n⟩

end GaussianFoundations
end
end

-- CodesAndCurves/Rigidity/KernelImages.lean
section
noncomputable section
namespace GaussianFoundations.Rigid
open Finset Lin.Sub Sheaf Heights Filter Topology
variable {L K : Lin} [World L] [World K] [Sheaves L] [Sheaves K] [Places L] {Z : Flow} {c : Curve L Z} {φ : PartialRankEmbedding c.Alg K} {ι : Type} [Finite ι]
  {U : ℕ → Set Site} {k m d : ℕ} {a a' r t w μ : ℝ}

theorem exists_between {B : ℕ → K.Sub Unit} {G : Finset ℕ → K.Sub ι} (h : Letters U B) (P : Prunes m d r) (a0 : 0 < a) (ha : ∀ i, ht (B i) ≤ a / m)
    (n : ∀ S, Neutral (G S)) (o : ∀ S, ∀ i ∉ S, On (U i)ᶜ (G S)) (j : ℕ) :
    let ℒ j := (pairs m j).sup fun p => G p.1 ⊓ (p.2.inf B).pow ι
    ∃ X, High ⊥ X (-(15 * a)) ∧ X ≤ ℒ j ∧ exc (ℒ (j + d)) X ≤ r * Nat.card ι := by
  have off {j p} (hp : p ∈ pairs m j) i (hi : i ∈ p.2) := o _ i (disjoint_right.1 (mem_pairs.1 hp).2.2.1 hi)
  refine ⟨(pairs m j).sup fun p => G p.1 ⊓ (pruned B (15 * a) p.2).pow ι,
    sup_induction (p := (High ⊥ · _)) (.self Bdl.bot _) (fun _ x _ y => by simpa using x.sup y) fun p hp => ?_,
    sup_mono_fun fun p _ => inf_le_inf_left _ fun _ x => mem_pow.2 fun i => h.pruned_le (mem_pow.1 x i), ?_⟩
  · have i : Indep (G p.1) (pruned B (15 * a) p.2) := (Indep.step .bot_left
      (Indep.of_apart (Class.finsetInf _ fun i hi => ⟨_, h.on i, off hp i hi⟩)) (isSubbundlePair_bot (h.isBundle_finset_inf _)) _).symm
    have A := adds_pow_sub (isSubbundlePair_bot (n p.1).1) (h.finiteHeight_pruned (w := 15 * a) (S := p.2))
    rw [bot_inf_eq] at A
    exact ⟨A.isSubbundlePair_tensor, by simpa using A.ge (slopesGe_neutral (n _) _) h.slopes_pruned⟩
  have := h.prune (p := false) (N := ⊤) (H := ⊥) (Y := (pairs m j).sup fun p => sheaf ((pruned B (15 * a) p.2).pow _) ⊓ sheaf (G p.1))
    P a0 ha (by simp) (by simp) bot_le (pairs m (j + d)) (·.2) (fun p => sheaf (G p.1))
    (fun p hp => ⟨(mem_pairs.1 hp).2.1, le_top, fun i hi => lies_sheaf (off hp i hi)⟩)
    fun p hp T hT c => le_sup_of_le (swap_mem_pairs (subset_mem_pairs (swap_mem_pairs hp) hT c)) le_rfl
  simpa [gap, sat_sheaf (n _).1, sat_sheaf (Bdl.pow h.finiteHeight_pruned), sat_sheaf (Bdl.pow (h.isBundle_finset_inf _)), inf_comm] using this

theorem IsImage.prune (H : IsImage c.C.toClass φ) {B B' : ℕ → L.Sub Unit} (h : Alphabet c.σ U B) (h' : Alphabet c.σ U B') (alg : ∀ i, c.Alg (B' i))
    (P : Prunes m d r) (a0 : 0 < a) (ha : ∀ i, ht (B' i) ≤ a / m ∧ Bdl (φ (B' i)) ∧ ht (φ (B' i)) ≤ a / m) {V} (v : c.Alg V) (w w₀ : ℝ) (j : ℕ) :
    let 𝒦 := span c.σ k w (pruned B w₀) (pruned B' (15 * a)) m
    ∃ X Y, High ⊥ X (-(15 * a)) ∧ c.Alg Y ∧ 𝒦 (j + d + d) ≤ Y ∧ exc (φ Y) X ≤ r * k ∧ exc X (φ V) ≤ r * k + exc (𝒦 j) V := by
  have const S := const_sec c.σ k w (sheaf (pruned B w₀ S))
  have alg' S := c.alg_of_const (const S)
  obtain ⟨X, x, l, e⟩ := exists_between ⟨h.disjoint, fun i => H.on (alg i) (h'.on i), fun i => (ha i).2.1⟩ P a0 (fun i => (ha i).2.2)
    (fun S => H.neutral (const S)) (fun S i n => H.on (alg' S) (On.mono (on_sec c.σ (lies_sheaf (h.on_pruned (h.subset_compl n))))
      (Set.union_subset (Set.subset_compl_comm.1 (h.off i)) le_rfl))) (j + d)
  have A j : c.Alg (span c.σ k w (pruned B w₀) (·.inf B') m j) := by unfold span; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have E j : φ (span c.σ k w (pruned B w₀) (·.inf B') m j) =
      (pairs m j).sup fun p => φ (sec c.σ k w (sheaf (pruned B w₀ p.1))) ⊓ (p.2.inf fun i => φ (B' i)).pow _ := by
    simp (disch := (intros; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))) [span]
  simp only [← E, Nat.card_fin] at l e
  refine ⟨X, _, x, A _, h'.span_pruned_le _, e, ?_⟩
  grw [excess_mono₃ l le_rfl, φ.exc_apply_apply (A _) v, ← h.exc_span_pruned_le (w := w) (w₀ := w₀) (j := j) h' P a0 fun i => (ha i).1]; exact excess_triangle₄ ..

variable [RegularDivisors L]

theorem IsImage.kernel (H : IsImage c.C.toClass φ) {B B' : ℕ → L.Sub Unit} {V : ∀ k, L.Sub (Fin k)} (ker : IsKernel c B B' t V μ) (t1 : t ≤ 1)
    (e : ∀ m, c.Expr (B m)) (e' : ∀ m, c.Expr (B' m)) (a0 : 0 < a) (a0' : 0 < a') (ha : ∀ m > 0, ht (B m) ≤ a / m)
    (ha' : ∀ m > 0, ht (B' m) ≤ a' / m ∧ Bdl (φ (B' m)) ∧ ht (φ (B' m)) ≤ a' / m) (l : 30 * a ≤ w) (hk : w ≤ k) :
    High ⊥ (φ (V k ⊓ c.σ.T k w)) (-(15 * a')) := by
  obtain ⟨S, cS, o⟩ := exists_on_family (Sum.elim B B')
  obtain ⟨g, cp, off⟩ := exists_copies ℕ Set.countable_empty cS c.σ.countable (by simp)
  have A {B : L.Sub Unit} (o : On S B) (e : c.Expr B) : Alphabet c.σ (g · '' S) fun i => perm (g i) B :=
    ⟨⟨cp.pairwise, fun _ => On.image o _, by simpa using c.isBundle_of_expr e⟩, fun i => (off i).subset_compl_left,
      fun _ => c.reg_of_alg (c.alg_perm.2 (c.alg_of_expr e))⟩
  have h m := A (o (.inl m)) (e m); have h' m := A (o (.inr m)) (e' m); have alg m := c.alg_of_expr (e' m)
  dsimp only [Sum.elim_inl, Sum.elim_inr] at h h'
  obtain ⟨m, d, r, hm, hd, hr, P⟩ := exists_prunes
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℕ, Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 (1 - t)) := ⟨_, (tendsto_level t1).comp hm⟩
  have lim j hj := tendsto_iff_dist_tendsto_zero.1 (ker.tendsto (j := j) h h' alg a0 a0' ha (fun m p => (ha' m p).1) hm hd hr P hj l hk).2
  have T := ((lim j hj).const_mul 2).add ((lim (fun n => j n + d n + d n) (by simpa [add_div] using (hj.add hd).add hd)).add (hr.mul_const (4 * k : ℝ)))
  simp only [mul_zero, zero_mul, add_zero] at T
  have v := c.Alg.inf (ker.alg k) (c.alg_of_const (c.σ.const_T k w))
  generalize V k ⊓ c.σ.T k w = V at v T ⊢
  choose X Y x y le low up using fun n b => H.prune ((h (m n)).half b) ((h' (m n)).half b) (fun _ => c.alg_perm.2 (alg _)) (P n) a0'
    (fun i => by have k := ha' _ (P n).pos; rwa [half, H.map_perm _ (alg _), subbundle_perm_iff, ht_perm _ k.2.1, ht_perm _ (c.isBundle_of_expr (e' _))])
    v w (15 * a) (j n)
  refine .of_tendsto (Z := fun n => X n true ⊔ X n false) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun n => ?_) T))
    tendsto_const_nhds (.of_forall fun n => by simpa using (x n true).sup (x n false))
  have h₁ := excess_triangle₄ (φ V) (φ (Y n true ⊔ Y n false)) (X n true ⊔ X n false)
  grw [φ.exc_apply_apply v (c.Alg.sup (y n _) (y n _)), φ.map_sup (y n _) (y n _), excess_sup_sup, low, low, excess_mono₃ (le_refl V) (sup_le_sup (le n true) (le n false)), excess_le_dist₂ V, dist_comm] at h₁
  have h₂ b := (up n b).trans (add_le_add_right ((excess_mono₃ (le_sup (f := fun b => span c.σ k w (pruned (half b fun i => perm (g i) (B (m n))) (15 * a))
    (pruned (half b fun i => perm (g i) (B' (m n))) (15 * a')) (m n) (j n)) (mem_univ _)) le_rfl).trans (excess_le_dist₂ ..)) _)
  simp only [Fintype.univ_bool, sup_insert, sup_singleton] at h₂ ⊢
  rw [dist_eq_excess_add_excess]; linarith [h₂ true, h₂ false, excess_sup_le₂ (X n true) (X n false) (φ V)]

def Grows (φ : PartialRankEmbedding c.Alg K) (X : L.Sub ι) : Prop := ∃ C, ∀ z, Bdl (φ (c.tr z X)) ∧ ht (φ (c.tr z X)) ≤ C * Z.exp z

omit [Sheaves K] [RegularDivisors L] in
theorem IsImage.grows (H : IsImage c.C.toClass φ) (h : Grows φ (c.A 1)) {X : L.Sub ι} (e : c.Expr X) : Grows φ X := by
  refine (c.expr_le (P := c.Alg.sep (Grows φ) ⟨0, by simp⟩ ?_ ?_ ?_) (fun _ _ X k => ⟨c.alg_of_const k, 0, ?_⟩) (fun g u => ⟨by simp, ?_⟩) e).2
  · refine fun X Y x y ⟨C, k⟩ ⟨C', k'⟩ => ⟨C + C', fun z => ?_⟩
    rw [(c.tr z).map_inf x y, φ.map_inf (by simpa) (by simpa)]
    exact ⟨Bdl.inf (k z).1 (k' z).1, by linarith [ht_inf_le (k z).1 (k' z).1, k z, k' z]⟩
  · refine fun f X x ⟨C, k⟩ => ⟨C, fun z => ?_⟩
    rw [(c.tr z).map_map f x, φ.map_map f (by simpa)]; exact ⟨Bdl.map (k z).1, (ht_map_le f (k z).1).trans (k z).2⟩
  · refine fun f X x ⟨C, k⟩ => ⟨C, fun z => ?_⟩
    rw [(c.tr z).map_comap f x, φ.map_comap f (by simpa)]; exact ⟨Bdl.comap (k z).1, (ht_comap_le f (k z).1).trans (k z).2⟩
  · simp [k, (H.neutral k).1, (H.neutral k).2]
  · obtain ⟨C, h⟩ := h
    simp only [c.tr_code, one_mul] at h
    exact ⟨C * Z.exp u, fun z => by simpa [H.map_perm g (c.alg_code _), ht_perm g (h _).1, mul_assoc] using h (u * z)⟩

theorem IsImage.high_K [MovingDivisors c] [Graphs c] (H : IsImage c.C.toClass φ) (g : Grows φ (c.A 1)) : ∃ C > 0, ∀ {t h w : ℝ} {k : ℕ} (u),
    c.S.t₁ < t → t < c.S.γ → 0 < h → C * h ≤ w → w ≤ k → High ⊥ (φ (c.K k (h • Z.shift u (c.S.bump t)) ⊓ c.σ.T k w)) (-(C * h * Z.exp u)) := by
  obtain ⟨C', g⟩ := H.grows g c.expr_B
  obtain ⟨C, l, l'⟩ := exists_ge_ge c.S.C₀ C'
  have C0 := c.S.C₀_pos.trans_le l
  have E z := mul_pos C0 (Z.exp_pos z)
  have A (z : Z) m (p : m > 0) : let B := c.tr (low z m) c.B; ht B ≤ C * Z.exp z / m ∧ Bdl (φ B) ∧ ht (φ B) ≤ C * Z.exp z / m := by
    have := Z.exp_pos (low z m)
    rw [mul_div_assoc, ← exp_low z p]; exact ⟨(c.ht_B _).trans (by gcongr), (g _).1, (g _).2.trans (by gcongr)⟩
  refine ⟨30 * C, by positivity, fun {t h w k} u l l' p le hk => ?_⟩
  refine (H.kernel (isKernel_graph (((c.S.isProfile_bump l).shift u).smul p.le) fun _ F => F.cutsOut_shift l p u) (l'.le.trans c.S.γ_le_one)
    (fun _ => c.expr_tr _ c.expr_B) (fun _ => c.expr_tr _ c.expr_B) (E _) (E _) (fun m p => (A _ m p).1) (A _) ?_ hk).mono ?_ <;>
    simp only [Z.exp_mul, Z.exp_real, Real.exp_log p] <;> linarith [mul_pos p (E u)]

end GaussianFoundations.Rigid
end
end

-- CodesAndCurves/Rigidity/Main.lean
section
noncomputable section
namespace GaussianFoundations.Rigid
open Lin.Sub Rules
variable {L K : Lin} [World L] [World K] [Sheaves L] [Sheaves K] [Places L] {Z : Flow} {c : Curve L Z} {φ : PartialRankEmbedding c.Alg K}

theorem IsImage.scales (H : IsImage c.C.toClass φ) (P : SmoothingHypothesisPrice K) (h : ∃ C, ∀ z, Bdl (φ (c.A z)) ∧ ht (φ (c.A z)) ≤ C * Z.exp z) : ∃ d, Scales φ d := by
  obtain ⟨C, C0, high⟩ := H.high_K (by simpa [Grows] using h)
  refine (exists_ratio (C := c.square) (φ := φ) P fun w => ?_).imp fun _ => Ratio.scales
  obtain ⟨f, e, -⟩ := exists_frame c (Nat.succ_pos ⌊w⌋₊) Set.countable_empty
  refine ⟨f.factor, show w ≤ f.k from e ▸ (Nat.lt_succ_floor w).le, C, H, C0, ?_⟩
  rintro _ h w ⟨t, l, l', rfl⟩ p le hk u
  replace high := high (k := f.k) u l l' p le hk
  generalize h • Z.shift u (c.S.bump t) = α at *
  have a : c.Alg (c.K f.k α ⊓ c.σ.T f.k w) := c.Alg.inf (Curve.Div.alg_K (c.graph α) f.k) (c.alg_of_const (c.σ.const_T ..))
  have a' := c.alg_of_const f.const; have q := isPacking_map φ a' f.packing
  have A := q.alike (H.neutral f.const) high.1 .bot_left (H.indep a a' (f.indep (f.off (Class.inf _ (c.on_K ..) (c.σ.on_T ..)))))
  change High ⊥ (φ (pack f.Φ _ ⊓ pack f.Φ _)) _
  rw [← f.packing.packs.pack_inf, map_pack φ a' a]
  exact ⟨isSubbundlePair_bot (Bdl.pack (H.neutral f.const).1 high.bundle_of_high), q.packs.pack_bot ▸ A.ge high.2⟩

theorem IsImage.scales_one (H : IsImage c.C.toClass φ) (P : SmoothingHypothesisPrice K) (h : ∃ C, ∀ z, Bdl (φ (c.A z)) ∧ ht (φ (c.A z)) ≤ C * Z.exp z) {z : Z}
    (n : ht (φ (c.A z)) ≠ 0) : ∃ u, Scales (φ.comp (c.tr u) fun _ _ _ => c.alg_tr u) 1 := by
  obtain ⟨d, S⟩ := H.scales P h
  have a := c.alg_code z
  rw [S.ht_eq a (c.bdl z), mul_ne_zero_iff] at n
  obtain ⟨u, e⟩ : ∃ u, Z.exp u = d⁻¹ := ⟨(Z.real d.log)⁻¹, by simp [Real.exp_log (S.nonneg.lt_of_ne' n.1)]⟩
  obtain ⟨C, h⟩ := h
  obtain ⟨d', S'⟩ := IsImage.scales (φ := φ.comp (c.tr u) fun _ _ _ => c.alg_tr u)
    ⟨fun g _ x => by simp [H.map_perm g (c.alg_tr u x)], fun x => by simpa [x] using H.neutral x⟩ P
    ⟨C * Z.exp u, fun z => by simpa [mul_assoc, mul_comm (Z.exp z)] using h (z * u)⟩
  have k : Bdl (c.tr u (c.A z)) ∧ ht (c.tr u (c.A z)) = _ := c.square.ht_tr a (c.bdl z) u
  have := S'.ht_eq a (c.bdl z)
  rw [PartialRankEmbedding.comp_apply, S.ht_eq (c.alg_tr u a) k.1, k.2, e, mul_inv_cancel_left₀ n.1] at this
  exact ⟨u, (mul_eq_right₀ n.2).1 this.symm ▸ S'⟩

instance : Rigidity where
  out {Z L K _ _ _ _ _} c ψ A P pm neutral b := fun ⟨C, h⟩ ⟨z, n⟩ ranks => by
    have s : SameRanks (ψ.toPartialRankEmbedding c.C.toClass) (fun p : Equiv.Perm Site × Z => perm p.1 (c.A p.2)) fun p => perm p.1 (A p.2) :=
      .of_pi fun n _ => ranks n _ _
    obtain ⟨φ, const, copy⟩ : ∃ φ : PartialRankEmbedding c.Alg K, (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, c.C X → φ X = ψ X) ∧
      ∀ g z, φ (perm g (c.A z)) = perm g (A z) := ⟨s.extend, s.extend_const, fun g z => s.extend_gen (g, z)⟩
    have code z : φ (c.A z) = A z := by simpa using copy 1 z
    have H : IsImage c.C.toClass φ := ⟨fun g _ => c.alg_ext (φ.comp ((perm g).toPartialRankEmbedding c.Alg) fun _ _ _ => c.alg_perm.2) ((perm g).compPEmb φ)
      (fun X x => show φ (perm g X) = _ by simp [const x, const (c.C.perm g x), pm]) (fun _ _ => show φ (perm g _) = _ by simp [← perm_mul, copy]),
      fun x => const x ▸ neutral _⟩
    obtain ⟨u, S⟩ := H.scales_one (z := z) P ⟨C, by simp [code, b, h]⟩ (by rwa [code])
    let C' : Constants K := ⟨(ψ.toPartialRankEmbedding c.C.toClass).range, ⟨⟨PartialRankEmbedding.closed_range _ c.C.closed, fun g _ ⟨X, x, e⟩ => ⟨_, c.C.perm g x, e ▸ pm g X⟩⟩,
      fun ι _ _ => (c.C.ample.packing ι).elim fun Φ k => ⟨_, k.1.hom ψ.toHom, Φ, k.2, rfl⟩⟩, fun ⟨X, _, e⟩ => e ▸ neutral X⟩
    have same {ι : Type} [Finite ι] {X : L.Sub ι} (x : c.C X) : φ (c.tr u X) = ψ X := by rw [c.tr_const x, const x]
    have ra : c.Reg ≤ c.Alg := c.square.reg_alg
    have ca : c.C.toClass ≤ c.Alg := c.square.const_alg
    have steps : c.Alg.HasSteps := fun _ _ _ _ h y' y a => ra (Constants.regular_step h (c.reg_of_alg y') (c.reg_of_alg y) a)
    have back {ι : Type} [Finite ι] {X : L.Sub ι} := S.subbundle_of_image_subbundle (A := X)
      (fun t p => (hasManyDisjointDivisors_sheaves c t p).imp fun _ k => ⟨k.1, fun i => ⟨(k.2 i).1, (k.2 i).2.imp fun _ k =>
        ⟨fun n => have ⟨κ, _, X, f, r, k⟩ := k.1 n; ⟨κ, _, X, f, ra r, k⟩, k.2⟩⟩⟩)
      (fun _ a _ p => (Constants.exists_regular_subbundle_near c.bdl (c.reg_of_alg a) p).imp fun _ k => ⟨⟨ra k.1.1, k.1.2⟩, k.2⟩) ca
    have reg : C'.regular A ≤ (φ.comp (c.tr u) fun _ _ _ => c.alg_tr u).range := by
      refine Constants.regular_le (PartialRankEmbedding.closed_range _ c.closed_alg) ?_ (fun _ _ _ ⟨X, x, e⟩ => ⟨X, ca x, (same x).trans e⟩)
        fun g z => ⟨perm g (c.A (z * u⁻¹)), by simp, by simp [copy]⟩
      rintro ι _ _ _ q ⟨Y', y', rfl⟩ ⟨Y, y, rfl⟩ a
      have q' : IsSubbundlePair Y' Y := ⟨back y' q.1, back y q.2, (PartialRankEmbedding.le_iff _ y' y).1 q.3⟩
      exact ⟨_, steps q' y' y a, by rw [← S.step_eq y' y q' steps one_pos, one_mul]⟩
    obtain ⟨σ, e⟩ := S.sections (C' := C') (A' := A) c.σ ψ ca c.square.alg_reg same (fun _ => .rfl)
      fun r b => by obtain ⟨X, x, rfl⟩ := reg r; exact ⟨X, x, back x b, rfl⟩
    exact ⟨C', σ, fun _ => .rfl, fun z => e ▸ code z ▸ H.on (c.alg_code z) (c.off z)⟩

end GaussianFoundations.Rigid
end
end

-- CodesAndCurves/CurveInExtension.lean
section
namespace GaussianFoundations.Probe
open RiemannRochFamily

instance richFamilyGivesCurve_of_riemannRoch [RiemannRoch] : RichFamilyGivesCurve := by
  refine ⟨fun {Z L} _ b A h inj (sym : Symmetric Neutral A) => ?_⟩
  let F : Family Z := ⟨L, A⟩
  obtain ⟨G, H, d, ⟨s⟩⟩ := Shadow.exists_solution (F := F) h sym inj
  have hG := Rich.derived (F := F) h d
  obtain ⟨c, eC, eA, -⟩ := (Symmetric.derived (F := F) sym h d).exists_curve hG (h.injective hG.1 inj) H
  obtain ⟨a, a0, low⟩ := (Symmetric.linear (F := F) sym h inj).le_ht
  have rich := h.map s.φ fun _ => s.covers
  obtain ⟨C, σ, hC, -⟩ := Rigidity.out c s.ψ (fun z => s.φ (A z)) rich.prices s.equivariant s.neutral_apply rich.bdl ⟨_, rich.ht_le⟩
    ⟨1, s.φ.ht_eq (h.bdl 1) ▸ ((mul_pos a0 (Z.exp_pos 1)).trans_le (low 1 _ (h.bdl 1) (by simpa [F]))).ne'⟩ (by rw [eC, eA]; exact s.twin)
  rw [eC] at hC
  refine ⟨s.K, _, s.φ, s.keeps, s.swaps, ?_⟩
  intro _
  obtain ⟨X, rfl, e, lip⟩ := (rich.mono (Q := C.toClass) fun _ _ _ => (hC _).2).exists_curve (h.injective rich.1 inj) σ fun u n g z K k =>
    sym.map h s.φ u n g z K (C.neutral k)
  exact ⟨X, e, fun n => (hC _).2 (s.covers n), lip⟩

open Integers in
theorem theoremB [RichFamilyGivesCurve] [ReducedFamilies] {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
    (θ : Classes D Z) {A : Z → L.Sub Unit} (code : θ.IsCode A) (finite : FiniteHeight A) (moves : ∃ z, ¬Neutral (A z)) :
    ∃ (Z' Z'' : Flow) (i : Z' →ₜ* Z) (q : Z'.Hom Z'') (ρ : Acts Z' (fieldOf A)) (A' : Z'' → L.Sub Unit),
      Function.Injective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ Set.range i = symmetries A ∧ (∀ u, q u = 1 ↔ ∀ z, A (z * i u) = A z) ∧
      (∀ u z, ρ u (A z) = A (z * i u)) ∧ (∀ u z, ρ u (A' z) = A' (z * q u)) ∧ fieldOf A' = fieldOf A ∧
      ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (X : Curve L' Z''), X.A = (fun z => φ (A' z)) ∧
        (∀ {ι : Type} [Finite ι] {Y : L.Sub ι}, Neutral Y → X.C (φ Y)) ∧ (θ.Lipschitz A → X.Lipschitz) := by
  obtain ⟨Z', Z'', i, q, ρ, A', h₁, h₂, h₃, h₄, h₅, h₆, h₇, inj, _, _, φ, b, rich, sym, -, -, lip⟩ := ReducedFamilies.out θ code finite moves
  obtain ⟨L', _, χ, -, -, H⟩ := RichFamilyGivesCurve.out rich (φ.isometry.injective.comp inj) sym
  obtain ⟨X, e, const, lip'⟩ := @H inferInstance
  exact ⟨Z', Z'', i, q, ρ, A', h₁, h₂, h₃, h₄, h₅, h₆, h₇, L', _, χ.comp φ, X, e, fun n => const (φ.neutral_iff.2 n), lip' ∘ lip⟩

end GaussianFoundations.Probe
end

-- Motives/Boxes/Staircase.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Boxes
open Set Function Arithmetic
variable {L : Lin} [World L] {ℓ r : ℕ} {R : Charts L ℓ Digit} {γ : Gate Digit (Fin ℓ)}

theorem gate_smul_neg_ones {T : Finset Digit} (h : ∀ x y, EqOn x y (↑T)ᶜ ↔ EqOn (γ.1 x) (γ.1 y) (↑T)ᶜ) : R.gate γ • R.q (-ones T) = R.q (-ones T) := by
  refine R.gate_q fun τ x y => ?_
  rw [show {i | τ ≤ (-ones T) i} = if τ ≤ -1 then univ else if τ ≤ 0 then (↑T)ᶜ else ∅ by ext; simp only [Finsupp.neg_apply, ones_apply]; grind]
  split_ifs; exacts [by simp, h x y, by simp]

def spares (m : ℕ) : Finset Digit := (Finset.range m).image .spare

@[simp] theorem mem_spares {m i} : i ∈ spares m ↔ ∃ k < m, .spare k = i := by simp [spares]
@[simp] theorem card_spares (m) : (spares m).card = m := by simp [spares, Finset.card_image_of_injective _ fun _ _ => Digit.spare.inj]

variable (s j m : ℕ) (ε : ℕ → ℕ) (ε' : ℕ)

def stairs : Digit → ℕ
  | .v b a k => if b = true ∧ a < s ∧ j ≤ k ∧ k < j + m then 2 * (k - j) + 1 + ε a else 0
  | .spare k => if k < m then 2 * k + 1 + ε' else 0
  | .u _ => 0

def stair : Digit →₀ ℝ := .onFinset (block s true j (j + m) ∪ spares m) (stairs s j m ε ε' ·) fun i => by
  cases i <;> simp only [ne_eq, Nat.cast_eq_zero] <;> simp [stairs]

theorem stair_apply (i) : stair s j m ε ε' i = stairs s j m ε ε' i := rfl

theorem stair_spare : stair s j m ε 0 = stair s j m ε 1 + -ones (spares m) := by
  ext i; cases i <;> simp [stair_apply, stairs, ones_apply]; split_ifs <;> simp

theorem sum_stair : ones (block s true j (j + m)) + ∑ b : Fin s, stair s j m (update 1 b 0) 0 = (s : ℝ) • stair s j m 1 0 := by
  ext i
  have (b : ℕ) : stair s j m (update 1 b 0) 0 i = stair s j m 1 0 i - match i with
      | .v _ a _ => if a = b then ones (block s true j (j + m)) i else 0
      | _ => 0 := by cases i <;> simp [stair_apply, stairs, ones_apply, update_apply]; split_ifs <;> simp
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Fin.sum_univ_eq_sum_range fun b => stair s j m (update 1 b 0) 0 i]
  simp only [this, Finset.sum_sub_distrib]
  cases i <;> simp
  split_ifs <;> simp [*]

variable {ε} in
theorem sum_stair_sq (h : ε ≤ 1) : (stair s j m ε 0).sum (fun _ a => a ^ 2) ≤ (s * m + m) * (2 * m) ^ 2 := by
  rw [stair, Finsupp.onFinset_sum _ (by simp)]; norm_cast
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.pow_le_pow_left (m := 2 * m) ?_ 2).trans
    (Nat.mul_le_mul_right _ ((Finset.card_union_le ..).trans (by simp)))
  have h : ∀ a, ε a ≤ 1 := h
  cases i <;> grind [stairs]

variable {s j m ε ε'} in
theorem gate_smul_staircase {η η'} (h : ∀ t x y, EqOn x y {i | t < stairs s j m ε ε' i} ↔ EqOn (γ.1 x) (γ.1 y) {i | t < stairs s j m η η' i}) :
    R.gate γ • R.q (stair s j m ε ε') = R.q (stair s j m η η') := R.gate_q fun τ x y => by
  simp only [stair_apply, ← Nat.ceil_le]
  cases ⌈τ⌉₊; exacts [by simp, h ..]

def spare (x : Digit → Fin ℓ) : ℕ := numeral (fun k => x (.spare k)) m

def coordinate (n : ℕ) (x : Digit → Fin ℓ) (a : ℕ) : ℤ := numeral (fun k => x (.v true a k)) n

variable [hℓ : Fact ℓ.Prime] {S : GaloisData ℓ r} {N n : ℕ}

theorem dvd_numeral_sub (d e : ℕ → Fin ℓ) {i : ℕ} (l : i ≤ n) :
    (ℓ : ℤ) ^ i ∣ numeral e n - numeral d n ↔ ∀ k, n ≤ k + i → k < n → d k = e k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [← Nat.cast_pow, ← Nat.modEq_iff_dvd, numeral_modEq]
  exact ⟨fun h k l _ => Nat.add_sub_cancel' (show j ≤ k by omega) ▸ h (k - j) (by omega), fun h k _ => h _ (by omega) (by omega)⟩

theorem eqOn_stairs (t : ℕ) (x y : Digit → Fin ℓ) : EqOn x y {i | t < stairs s j m ε ε' i} ↔
    (∀ a : Fin s, (ℓ : ℤ) ^ (m - (t + 1 - ε a) / 2) ∣ coordinate (j + m) y a - coordinate (j + m) x a) ∧
      (ℓ : ℤ) ^ (m - (t + 1 - ε') / 2) ∣ spare m y - spare m x := by
  simp (disch := omega) only [coordinate, spare, dvd_numeral_sub]
  refine ⟨fun h => ⟨fun a k _ _ => h ?_, fun k _ _ => h ?_⟩, fun h i (l : t < _) => ?_⟩
  iterate 2 grind [stairs]
  cases i with
  | u k => cases l
  | spare k => apply h.2 <;> grind [stairs]
  | v b a k =>
    obtain ⟨rfl, e⟩ : b = true ∧ a < s := by grind [stairs]
    apply h.1 ⟨a, e⟩ <;> grind [stairs]

variable (ℓ) in
def spareRegister : Register Digit (Fin ℓ) (ZMod (ℓ ^ m)) where
  digits := spares m
  read x := spare m x
  read_eq x y := by simp [ZMod.natCast_eq_natCast_iff', spare, Nat.mod_eq_of_lt, numeral_lt, numeral_inj, EqOn]
  surjective v := let ⟨d, e⟩ := exists_numeral v.val_lt; ⟨fun | .spare k => d k | _ => 0, by simp [spare, e]⟩

theorem coefs_off_spare : (coefs S N true n).Off (spare m) := ⟨spares m, by simp, fun x y h => numeral_inj.2 (by simpa using h)⟩

variable (S N n) in
def test : AddChar (S.V N n) (Gate Digit (Fin ℓ)) := (coefs S N true n).push (coefs_off_spare m)

theorem read_eq_ofInts (x) : ((coefs S N true n).read x).1 = S.ofIntCoords N n (coordinate n x ·) := S.ofDigits_eq ..

variable {ε} in
theorem act_stair {g : GalQ} (l : ε ≤ 1) (h : ε = 1 ∨ g ∈ S.kernel N 1) :
    R.gate ((coefs S N true (j + m)).act GalQ g) • R.q (stair (S.rank N) j m ε 0) = R.q (stair (S.rank N) j m ε 0) := by
  refine gate_smul_staircase fun t => ?_
  set T := {i | t < stairs (S.rank N) j m ε 0 i}
  set G := (coefs S N true (j + m)).act GalQ
  suffices k : ∀ g, ε = 1 ∨ g ∈ S.kernel N 1 → ∀ x y, EqOn x y T → EqOn ((G g).1 x) ((G g).1 y) T from
    fun x y => ⟨k g h x y, fun e => by simpa using k g⁻¹ (h.imp_right inv_mem) _ _ e⟩
  intro g h x y
  simp only [T, eqOn_stairs, G, (coefs_off_spare m).act]
  refine And.imp_left fun d a => ?_
  have mem (X) := S.ofIntCoords_mem_iff (N := N) (j := j + m - (m - t / 2)) (n := m - t / 2) (x := X)
  rw [Nat.sub_add_cancel (by omega)] at mem
  let C (x : Digit → Fin ℓ) (a : Fin (S.rank N)) := coordinate (j + m) x a
  let X := C y - C x
  have : g • S.ofIntCoords N (j + m) X - S.ofIntCoords N (j + m) X ∈ S.V N (j + m - (m - t / 2)) := by
    obtain rfl | h := h
    · exact sub_mem ((S.smul_mem_V g).2 ((mem X).2 d)) ((mem X).2 d)
    have := (mem (ℓ • X)).2 fun a => (pow_dvd_pow _ (show _ ≤ m - (t + 1 - ε a) / 2 + 1 by omega)).trans
      (by rw [pow_succ', Pi.smul_apply, nsmul_eq_mul]; exact mul_dvd_mul_left _ (d a))
    rw [S.mem_V, smul_sub, smul_comm, sub_eq_zero]
    exact (S.mem_kernel N 1).1 h _ (by rwa [S.mem_V, pow_one, smul_comm, ← map_nsmul])
  have := (mem (C ((G g).1 y) - C ((G g).1 x) - X)).1
    (by simpa only [X, C, G, map_sub, ← read_eq_ofInts, Register.read_act, smul_sub, GaloisData.coe_smul_V] using this) a
  exact (dvd_sub_left (d a)).1 ((pow_dvd_pow _ (by have : ε a ≤ 1 := l a; omega)).trans this)

theorem stair_add_test (b : Fin (S.rank N)) {c : ℤ} (unit : ¬(ℓ : ℤ) ∣ c) {e : S.V N (j + m)} (he : e.1 = S.vec N b (c / ℓ ^ (j + m))) :
    R.q (stair (S.rank N) j m 1 0) + R.gate (test m S N (j + m) e) • R.q (-ones (spares m)) = R.q (stair (S.rank N) j m (update 1 b 0) 0) := by
  obtain ⟨w, d, inv⟩ := ((Nat.prime_iff_prime_int.1 hℓ.out).irreducible.coprime_iff_not_dvd.2 unit).pow_left (m := m)
  have off (a : Fin (S.rank N)) : (spareRegister ℓ m).Off (coordinate (j + m) · a) := ⟨block (S.rank N) true 0 (j + m),
    fun i => by cases i <;> simp [spareRegister], fun x y h => congrArg Nat.cast (numeral_inj.2 fun k l => h _ (by simp [l]))⟩
  obtain ⟨h, out, same, read⟩ : ∃ h : Gate Digit (Fin ℓ), (∀ x, ∀ i ∉ spares m, h.1 x i = x i) ∧
      (∀ x (a : Fin (S.rank N)), coordinate (j + m) (h.1 x) a = coordinate (j + m) x a) ∧
      ∀ x, (spare m (h.1 x) : ZMod (ℓ ^ m)) = spare m x + (d * coordinate (j + m) x b : ℤ) :=
    have o := (off b).comp fun x => ((d * x : ℤ) : ZMod (ℓ ^ m))
    ⟨_, fun x _ => (spareRegister ℓ m).add_apply _ o x, fun x a => (off a).add _ o x, (spareRegister ℓ m).read_add _ o⟩
  have keep (x) : spare m ((test m S N (j + m) e).1 x) = spare m x := (coefs_off_spare m).push ..
  have move (x) := congrArg Subtype.val ((coefs S N true (j + m)).read_push (coefs_off_spare m) e x)
  rw [← test] at move
  generalize test m S N (j + m) e = g at *
  have mul (x) : (g * h).1 x = g.1 (h.1 x) := rfl
  have fix : R.gate h • R.q (-ones (spares m)) = R.q (-ones (spares m)) := gate_smul_neg_ones fun x y => forall₂_congr fun i n => by rw [out x i n, out y i n]
  have A (x) : (ℓ : ℤ) ^ m ∣ spare m ((g * h).1 x) - (spare m x + d * coordinate (j + m) x b) := by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, mul, keep]; simp [read]
  have B (x) (a : Fin (S.rank N)) :
      (ℓ : ℤ) ^ m ∣ coordinate (j + m) ((g * h).1 x) a - (coordinate (j + m) x a - spare m ((g * h).1 x) * if a = b then c else 0) := by
    let C (x : Digit → Fin ℓ) (a : Fin (S.rank N)) := coordinate (j + m) x a
    have : S.ofIntCoords N (j + m) (C (g.1 (h.1 x)) - (C (h.1 x) - spare m (h.1 x) • Pi.single b c)) = 0 := by
      simp only [C, map_sub, map_nsmul, ← read_eq_ofInts, S.ofIntCoords_single, ← he, move]; simp
    simpa [C, keep, same, Pi.single_apply] using (pow_dvd_pow _ (m.le_add_left j)).trans (S.ofIntCoords_eq_zero.1 this a)
  have key (k) : R.gate (g * h) • R.q (stair (S.rank N) j m (update 1 b 0) k) = R.q (stair (S.rank N) j m (update 1 b k) 0) := by
    refine gate_smul_staircase fun t x y => ?_
    generalize (g * h).1 = γ at A B
    have A := dvd_sub (A y) (A x)
    have B (a) := dvd_sub (B y a) (B x a)
    have split (P : Fin (S.rank N) → Prop) (Q) : (∀ a, P a) ∧ Q ↔ (∀ a ≠ b, P a) ∧ P b ∧ Q := by clear * -; grind
    rw [eqOn_stairs, eqOn_stairs, split, Iff.comm, split, Iff.comm]
    refine and_congr (forall₂_congr fun a n => ?_) ?_
    · simp only [update_of_ne (Fin.val_injective.ne n)]
      refine (dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ (Nat.sub_le ..)).trans ?_)).symm
      convert B a using 1; simp only [n, ↓reduceIte]; ring
    specialize B b
    simp only [update_self, ↓reduceIte] at B ⊢
    obtain ⟨P, p⟩ := pow_dvd_pow (ℓ : ℤ) (show m - (t + 1 - 0) / 2 ≤ m - (t + 1 - k) / 2 by omega)
    obtain ⟨Q, q⟩ := pow_dvd_pow (ℓ : ℤ) (m.sub_le ((t + 1 - k) / 2))
    rw [q] at A B inv; rw [p] at A B inv ⊢
    obtain ⟨α, A⟩ := A; obtain ⟨β, B⟩ := B
    generalize (ℓ : ℤ) ^ (m - (t + 1 - 0) / 2) = O at *
    constructor <;> rintro ⟨⟨u, U⟩, v, V⟩
    · exact ⟨⟨Q * (β - c * α + w * (coordinate (j + m) y b - coordinate (j + m) x b)) - c * v,
        by linear_combination B - c * A - c * V - (coordinate (j + m) y b - coordinate (j + m) x b) * inv⟩,
        P * Q * α + P * v + d * u, by linear_combination A + V + d * U⟩
    · exact ⟨⟨P * u + c * v - P * Q * β, by linear_combination U + c * V - B⟩, Q * (d * β - α + w * (spare m (γ y) - spare m (γ x))) - d * u,
        by linear_combination d * B - A - d * U - (spare m (γ y) - spare m (γ x) : ℤ) * inv⟩
  rw [← key 0, stair_spare _ _ _ (update 1 _ 0), R.q_add, Flag.aut_add, key 1, map_mul, mul_smul, fix, show update (1 : ℕ → ℕ) b 1 = 1 from update_eq_self ..]

end GaussianFoundations.Motives.Boxes
end
end

-- Motives/Conductors/FunctionalEquationRigidity.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Conductors
open Complex Filter Topology Set MeasureTheory ComplexConjugate Zeros LFun Zeta
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {a b w : ℝ → ℂ} {d d' : ℝ} {s : ℂ} {r r' : ℕ} {Λ Λ' : ℂ → ℂ}

theorem ae_zero_of_real {μ : Measure ℝ} [SFinite μ] (i : Integrable w μ) (z : ∀ ξ ≤ 0, w ξ = 0)
    (h : ∀ s : ℂ, s.re = 0 → (∫ ξ, w ξ * exp (s * ξ) ∂μ).im = 0) : ∀ᵐ ξ ∂μ, 0 < ξ → w ξ = 0 := by
  refine (isOpen_Ioi (a := (0 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero (i.locallyIntegrable.locallyIntegrableOn _) fun A d c p => ?_
  obtain ⟨g, S, W⟩ := exists_waves (A := fun ξ => A ξ * Real.exp (-(2 * ξ))) (by fun_prop) c.mul_right
  have m := measurableEmbedding_neg (α := ℝ)
  have e := (W.swap (μ := μ) (w := fun ξ => w ξ * exp (2 * ξ)) (by simpa [mul_assoc, ← exp_add])).2
  have e' := (W.swap (μ := μ.map Neg.neg) (w := fun ξ => conj (w (-ξ)) * exp (2 * ξ)) (by
    simpa [mul_assoc, ← exp_add, m.integrable_map_iff, Function.comp_def] using conjCLE.toContinuousLinearMap.integrable_comp i)).2
  refine Eq.trans ?_ (e.trans (Eq.trans ?_ (e'.symm.trans (integral_eq_zero_of_ae (.of_forall fun ξ => ?_)))))
  · congr 1; ext ξ; simp [exp_neg]; field_simp
  · congr 1; ext y; congr 1
    simp only [mul_assoc, ← exp_add, ← add_mul]
    rw [← conj_eq_iff_im.2 (h _ (by simp [W.re])), m.integral_map, ← integral_conj]
    congr 1; ext ξ; simp only [map_mul, ← exp_conj, neg_neg]; congr 2; simp [Complex.ext_iff, W.re]
  · obtain l | l := lt_or_ge 0 ξ
    · simp [z _ (neg_nonpos.2 l.le)]
    · simp [image_eq_zero_of_notMem_tsupport fun m => l.not_gt (p m)]

def logLocalFactorProduct (a : ℝ → ℂ) (s : ℂ) : ℂ := LSeries (logCoeff a) s + arch k0 a s

structure Completes (a : ℝ → ℂ) (r : ℕ) (Λ : ℂ → ℂ) : Prop where
  measurable : Measurable a
  bound : ∃ d, ∀ ξ, ‖a ξ‖ ≤ d
  entire : Differentiable ℂ Λ
  one : Λ 1 ≠ 0
  symm : ∃ ε, ∀ s, Λ s = ε * conj (Λ (1 - conj s))
  eq : ∃ B A, ∀ s, 1 < s.re → Λ s = (s * (s - 1)) ^ r * exp (logLocalFactorProduct a s + B * s + A)

theorem completes_product {n : ℝ → ℕ} (h : Formula a d r fun t => n t) : Completes a r fun s => product (fun t => n t) (up s) := by
  have prod {u} := LFun.Sparse.product_eq_exp (n := fun t => n t) (u := u) h.sparse
  obtain ⟨B, A, e⟩ := h.second
  refine ⟨h.measurable, ⟨d, h.bound⟩, by simpa using (h.orderOne 0 0).1, by simp [prod (up_im (s := 1) (by norm_num))], ⟨1, fun s => ?_⟩, B, A, fun s l => ?_⟩
  · rw [one_mul, conj_product]; congr 1; simp [LFun.up, map_ofNat]; ring
  · simp only [prod (up_im' l), Int.cast_natCast, e s l, logLocalFactorProduct, exp_add, exp_nat_mul, exp_log (slitPlane_ne_zero (slit l).1),
      exp_log (slitPlane_ne_zero (slit l).2)]; ring

theorem logLocalFactorProduct_sub (m : Measurable a) (m' : Measurable b) (h : ∀ ξ, ‖a ξ‖ ≤ d) (h' : ∀ ξ, ‖b ξ‖ ≤ d') (l : 1 < s.re) :
    logLocalFactorProduct (a - b) s = logLocalFactorProduct a s - logLocalFactorProduct b s := by
  have p := one_pos.trans l
  simp only [logLocalFactorProduct, arch, Pi.sub_apply, sub_mul]
  rw [show logCoeff (a - b) = logCoeff a - logCoeff b from funext fun _ => mul_sub .., LSeries_sub (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt h l))
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt h' l)), integral_sub (dom_k0.integrable_mul m h p) (dom_k0.integrable_mul m' h' p)]
  ring

theorem abscissa_small (h : ∀ ξ, ‖b ξ‖ ≤ d) (z : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, b (Real.log (p ^ j : ℕ)) = 0) (l : 0 < s.re) :
    LSeries.abscissaOfAbsConv (logCoeff b) < s.re := by
  obtain ⟨N, z⟩ := eventually_atTop.1 z
  obtain ⟨x, p, l⟩ := exists_between l
  refine (LSeriesSummable.abscissaOfAbsConv_le (s := x) ?_).trans_lt (by simpa)
  have := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (F := ℝ)
    (f := ⟨⟨fun n => (n : ℝ) ^ (-x), by simp⟩, fun _ _ => by simp [Real.mul_rpow]⟩)
    (fun hp => by simpa [abs_of_nonneg, Real.rpow_nonneg] using Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.one_lt) (neg_neg_of_pos p)) N).2.summable
  refine ((summable_subtype_iff_indicator (f := fun n : ℕ => (n : ℝ) ^ (-x)).1 this).mul_left d).of_norm_bounded fun n => ?_
  by_cases m : n ∈ N.smoothNumbers
  · rw [indicator_of_mem m, LSeries.norm_term_eq, ite_eq_right m.1, Real.rpow_neg n.cast_nonneg, ofReal_re, ← div_eq_mul_inv, logCoeff, ← one_mul d]
    gcongr
    refine norm_mul_le_of_le ?_ (h _)
    rw [Complex.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log (by positivity)
  suffices logCoeff b n = 0 by simp [LSeries.term, this, m]
  by_cases q : IsPrimePow n
  · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff n).1 q
    refine mul_eq_zero_of_right _ (z p (not_lt.1 fun l => m (Nat.mem_smoothNumbers'.2 fun q hq k => ?_)) hp j hj)
    exact (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow k)).trans_lt l
  · simp [logCoeff, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 q]

theorem of_const_arg {G G₁ G₂ : ℂ → ℂ} {c : ℂ} (d₁ : ∀ s, 0 < s.re → HasDerivAt G (G₁ s) s) (d₂ : ∀ s, 0 < s.re → HasDerivAt G₁ (G₂ s) s)
    (e : ∀ t : ℝ, exp (G (1 / 2 + t * I) - conj (G (1 / 2 + t * I))) = c) (l : s.re = 1 / 2) : (G₁ s).re = 0 ∧ (G₂ s).im = 0 := by
  have D {F F' : ℂ → ℂ} (d : ∀ s, 0 < s.re → HasDerivAt F (F' s) s) (t : ℝ) : HasDerivAt (fun t : ℝ => F (1 / 2 + t * I)) (F' (1 / 2 + t * I) * I) t :=
    ((d _ (by simp)).comp (t : ℂ) ((hasDerivAt_mul_const I).const_add (1 / 2))).comp_ofReal
  have one (t : ℝ) : (G₁ (1 / 2 + t * I)).re = 0 := by
    have := ((D d₁ t).fun_sub (D d₁ t).star).cexp.unique ((hasDerivAt_const t c).congr_of_eventuallyEq (.of_forall e))
    simpa using congrArg im ((mul_eq_zero.1 this).resolve_left (exp_ne_zero _))
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, s = 1 / 2 + t * I := ⟨s.im, by simp [Complex.ext_iff, l]⟩
  exact ⟨one t, by
    simpa using (reCLM.hasFDerivAt.comp_hasDerivAt t (D d₂ t)).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq (.of_forall one))⟩

namespace Completes
variable (h : Completes a r Λ) (k : Completes b r' Λ') {G : ℂ → ℂ}
include h k

theorem eq_mul (d : DifferentiableOn ℂ G {s | 0 < s.re}) (e : ∀ s, 1 < s.re → (s * (s - 1)) ^ r' * Λ s = (s * (s - 1)) ^ r * (Λ' s * exp (G s)))
    (p : 0 < s.re) : Λ s = Λ' s * exp (G s) := by
  have d₁ := h.entire; have d₂ := k.entire
  have ext (i j : ℕ) (e : ∀ s, 1 < s.re → (s * (s - 1)) ^ i * Λ s = (s * (s - 1)) ^ j * (Λ' s * exp (G s))) :
      EqOn (fun s => (s * (s - 1)) ^ i * Λ s) (fun s => (s * (s - 1)) ^ j * (Λ' s * exp (G s))) {s | 0 < s.re} :=
    (DifferentiableOn.analyticOnNhd (by fun_prop) (isOpen_re 0)).eqOn_of_preconnected_of_eventuallyEq (z₀ := 2)
      (DifferentiableOn.analyticOnNhd (by fun_prop) (isOpen_re 0)) (convex_halfSpace_re_gt 0).isPreconnected (by simp)
      (((isOpen_re 1).eventually_mem (by simp)).mono e)
  obtain ⟨n, i, j, rfl, rfl, z⟩ : ∃ n i j, r' = n + i ∧ r = n + j ∧ (i = 0 ∨ j = 0) := ⟨min r r', r' - r, r - r', by omega⟩
  have E := ext i j fun s l => mul_left_cancel₀ (pow_ne_zero n (mul_ne_zero (slitPlane_ne_zero (slit l).1) (slitPlane_ne_zero (slit l).2)))
    (by linear_combination e s l)
  have : i = 0 ↔ j = 0 := by simpa [h.one, k.one, not_iff_not] using congrArg (· = 0) (E (x := 1) (by simp))
  simpa [show i = 0 by omega, show j = 0 by omega] using E p

theorem const_arg (d : ContinuousOn G {s | 0 < s.re}) (e : ∀ s, 0 < s.re → Λ s = Λ' s * exp (G s)) :
    ∃ c, ∀ t : ℝ, exp (G (1 / 2 + t * I) - conj (G (1 / 2 + t * I))) = c := by
  obtain ⟨ε, f⟩ := h.symm
  obtain ⟨ε', f'⟩ := k.symm
  have n : ε' ≠ 0 := left_ne_zero_of_mul (f' 1 ▸ k.one)
  have line : Continuous fun t : ℝ => 1 / 2 + t * I := by fun_prop
  have c := d.comp_continuous line (by simp)
  refine ⟨ε / ε', fun t => by_contra fun ne => k.one ?_⟩
  refine (k.entire.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _)
    (((line.continuousWithinAt (x := t) (s := {t}ᶜ)).tendsto_nhdsWithin fun _ => by simp).frequently
      (Eventually.frequently (nhdsWithin_le_nhds (((c.sub c.star).cexp.continuousAt.eventually_ne ne).mono fun u ne => ?_)))) trivial
  have fix : 1 - conj (1 / 2 + u * I) = 1 / 2 + u * I := by simp [map_ofNat]; ring
  have f := f (1 / 2 + u * I); have f' := f' (1 / 2 + u * I)
  rw [fix] at f f'
  rw [e _ (by simp), map_mul] at f
  refine by_contra fun z => ne ?_
  change exp (G _ - conj (G _)) = _
  rw [exp_sub, div_eq_div_iff (exp_ne_zero _) n, exp_conj]
  exact mul_left_cancel₀ ((map_ne_zero conj).2 z) (by linear_combination f - exp (G (1 / 2 + u * I)) * f')

theorem rigid (z : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, a (Real.log (p ^ j : ℕ)) = b (Real.log (p ^ j : ℕ))) :
    (∀ n : ℕ, IsPrimePow n → a (Real.log n) = b (Real.log n)) ∧ ∃ C > 0, ∀ x > (0 : ℝ), ‖Λ x‖ = C * ‖Λ' x‖ := by
  obtain ⟨d, ha⟩ := h.bound; obtain ⟨d', hb⟩ := k.bound
  obtain ⟨B, A, e⟩ := h.eq; obtain ⟨B', A', e'⟩ := k.eq
  have m : Measurable (a - b) := h.measurable.sub k.measurable
  have bd ξ : ‖(a - b) ξ‖ ≤ d + d' := norm_sub_le_of_le (ha ξ) (hb ξ)
  have ab {s} := abscissa_small (s := s) bd (by simpa only [Pi.sub_apply, sub_eq_zero])
  have d₁ s (p : 0 < s.re) : HasDerivAt (fun s => logLocalFactorProduct (a - b) s + (B - B') * s + (A - A')) _ s :=
    (((LSeries_hasDerivAt (ab p)).fun_add (hasDerivAt_archimedean_k0 m bd p)).fun_add (hasDerivAt_const_mul _)).add_const _
  have d₂ (s : ℂ) (p : 0 < s.re) := ((LSeries_hasDerivAt (f := LSeries.logMul (logCoeff (a - b))) (by simpa using ab p)).fun_neg.fun_add
    (hasDerivAt_archimedean_k1 m bd p)).add_const (B - B')
  have D : DifferentiableOn ℂ _ {s : ℂ | 0 < s.re} := fun s p => (d₁ s p).differentiableAt.differentiableWithinAt
  have E s := h.eq_mul k (s := s) D fun s l => by
    rw [e s l, e' s l, logLocalFactorProduct_sub h.measurable k.measurable ha hb l, mul_assoc _ (exp _), ← exp_add]; ring_nf
  obtain ⟨c, arg⟩ := h.const_arg k D.continuousOn E
  have flat {s} := of_const_arg (s := s) d₁ d₂ arg
  have int {s : ℂ} (p : 0 < s.re) : Integrable (fun ξ => rampExponential s ξ * (a - b) ξ) primeMeasure :=
    integrable_primeMeasure.2 ⟨(dom_k2.integrable_mul m bd p).congr_fun eqOn_inv_smul_expTestFunction_k2.symm measurableSet_Ioi,
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul (LSeries.logMul (logCoeff (a - b)))) (s := s) (by simpa using ab p)).norm.congr
        fun n => by rw [logMul_logMul, ← vonMangoldt_smul_expTestFunction_eq_term, norm_smul, Real.norm_of_nonneg vonMangoldt_nonneg]⟩
  have ae : ∀ᵐ ξ ∂primeMeasure, a ξ = b ξ := by
    filter_upwards [primeMeasure_ae_pos, ae_zero_of_real (int (s := 1 / 2) (by simp)) (fun ξ l => by simp [rampExponential, l]) fun s l => by
      simp only [mul_right_comm _ _ (exp _), expTestFunction_mul_exp]
      rw [integral_primeMeasure (int (by simp [l])), setIntegral_congr_fun measurableSet_Ioi eqOn_inv_smul_expTestFunction_k2, tsum_congr vonMangoldt_smul_expTestFunction_eq_term, add_comm]
      simpa only [neg_neg, logMul_logMul] using! (flat (s := 1 / 2 - s) (by simp [l])).2] with ξ p z
    simpa [rampExponential, p.not_ge, sub_eq_zero] using z p
  have atoms (n : ℕ) (q : IsPrimePow n) : a (Real.log n) = b (Real.log n) := by_contra fun ne => by
    simpa [primeMeasure_log q.ne_zero, (ArithmeticFunction.vonMangoldt_pos_iff.2 q).not_ge] using
      measure_mono_null (singleton_subset_iff.2 ne) (ae_iff.1 ae)
  have z₁ : logCoeff (a - b) = 0 := funext fun n => by
    by_cases q : IsPrimePow n <;> simp [logCoeff, atoms, ArithmeticFunction.vonMangoldt_eq_zero_iff, q]
  have z₂ k s : arch k (a - b) s = 0 := integral_eq_zero_of_ae (by
    filter_upwards [(ae_withDensity_iff (by fun_prop)).1 (ae_add_measure_iff.1 ae).1, ae_restrict_mem measurableSet_Ioi] with ξ e p
    simp [e (ENNReal.ofReal_pos.2 (inv_pos.2 (primeDensity_pos p))).ne'])
  have re : B.re - B'.re = 0 := by simpa [z₁, z₂, LSeries, LSeries.term, LSeries.logMul] using (flat (s := 1 / 2) (by simp)).1
  exact ⟨atoms, _, Real.exp_pos (A - A').re, fun x p => by simp [E x p, logLocalFactorProduct, z₁, z₂, norm_exp, re, mul_comm]⟩

end Completes
end GaussianFoundations.Motives.Conductors
end
end

-- Motives/Conductors/HeckeDedekindZeros.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Conductors
open Complex Filter Set MeasureTheory Zeros LFun NumberField Statement Module
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {m : ℕ} {Λ : ℂ → ℂ}

def archFactors : Submonoid (ℂ → ℂ) where
  carrier := {f | ∃ a d B A, Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ d) ∧ ∀ s, 0 < s.re → f s = exp (arch k0 a s + B * s + A)}
  one_mem' := ⟨0, 0, 0, 0, measurable_const, by simp, by simp [arch]⟩
  mul_mem' := fun ⟨a, d, B, A, m, b, e⟩ ⟨a', d', B', A', m', b', e'⟩ =>
    ⟨a + a', d + d', B + B', A + A', m.add m', fun ξ => norm_add_le_of_le (b ξ) (b' ξ), fun s p => by
      simp only [Pi.mul_apply, e s p, e' s p, ← exp_add, arch, Pi.add_apply, add_mul,
        integral_add (dom_k0.integrable_mul m b p) (dom_k0.integrable_mul m' b' p)]; ring_nf⟩

theorem gamma_mem {κ : ℂ} (h : 0 ≤ κ.re) : (fun s => Gammaℝ (s + κ)) ∈ archFactors := by
  obtain ⟨B, e⟩ := factorAtInfinity_exp h
  have n := Gamma_ne_zero_of_re_pos (s := (1 + κ) / 2) (by simp; linarith)
  refine ⟨decay κ, 1, -B - log Real.pi / 2, B - log Real.pi * κ / 2 + log (Gamma ((1 + κ) / 2)), measurable_decay, norm_decay h, fun s p => ?_⟩
  rw [show arch k0 (decay κ) s = arch k0 (fun ξ => exp (-κ * ξ)) s from setIntegral_congr_fun measurableSet_Ioi fun ξ h => by simp [decay, abs_of_pos h.out]]
  beta_reduce
  rw [Gammaℝ_def, cpow_def_of_ne_zero (by simp), show log Real.pi * (-(s + κ) / 2) = (s - 1) * B + (-B - log Real.pi / 2) * s + (B - log Real.pi * κ / 2) by ring]
  simp only [exp_add, ← factorAtInfinity_eq, e s p, exp_log n]; field_simp

theorem exists_completes (h : ψ.IsXi m 0 Λ) : ∃ a, Completes a m Λ ∧ ∀ n : ℕ, vonMangoldt n * a (Real.log n) = ψ.mangoldt n := by
  classical
  obtain ⟨c, d, B, A, mc, b, e⟩ := archFactors.prod_mem (t := .univ) fun (v : InfinitePlace K) _ => archFactors.prod_mem (t := .range v.mult)
    fun (i : ℕ) _ => gamma_mem (κ := ψ.shift v + i) (add_nonneg (ψ.shift_re v) (by simp))
  let a ξ := if ξ ∈ range fun n : ℕ => Real.log n then ψ.mangoldt ⌊Real.exp ξ⌋₊ / vonMangoldt ⌊Real.exp ξ⌋₊ else c ξ
  have few : {ξ | c ξ ≠ a ξ}.Countable := (countable_range fun n : ℕ => Real.log n).mono fun ξ => not_imp_comm.1 fun h => (ite_eq_right h).symm
  have terms (n : ℕ) : vonMangoldt n * a (Real.log n) = ψ.mangoldt n := by
    by_cases z : vonMangoldt n = 0
    · simpa [z, eq_comm] using ψ.norm_mangoldt n
    simp only [a, mem_range_self, ite_true]
    rw [Real.exp_log (mod_cast (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 z).pos), Nat.floor_natCast, mul_div_cancel₀ _ (mod_cast z)]
  refine ⟨a, ⟨mc.measurable_of_countable_ne few, ⟨max (finrank ℚ K) d, fun ξ => ?_⟩, h.entire, fun z => ?_, h.symm,
    B + Real.log ψ.level / 2, A, fun s l => ?_⟩, terms⟩
  · simp only [a]; split_ifs
    · rw [norm_div, Complex.norm_of_nonneg vonMangoldt_nonneg]
      exact le_max_of_le_left (div_le_of_le_mul₀ vonMangoldt_nonneg (by simp) ((ψ.norm_mangoldt _).trans_eq (mul_comm ..)))
    · exact le_max_of_le_right (b ξ)
  · obtain ⟨E, k, e⟩ := h.exists_E
    exact k.at_one (by simpa [z] using e 1)
  have e₁ : logCoeff a = ψ.logCoeff := funext fun n => by
    obtain z | ⟨x, k⟩ := (HeckeCharacters₂.powers K n).eq_empty_or_nonempty <;> rw [logCoeff, ofReal_div, div_mul_eq_mul_div, terms, Hecke.mangoldt, LSeries.logMul]
    · simp [Hecke.logCoeff, z]
    have q : IsPrimePow n := HeckeCharacters₂.mem_powers.1 k ▸ (HeckeCharacters₂.isPrimePow_absNorm x.1).pow x.2.ne_zero
    rw [← natCast_log, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (Real.log_pos (mod_cast q.one_lt)).ne')]
  have e₂ : arch k0 a s = arch k0 c s := integral_congr_ae ((few.ae_notMem _).mono fun ξ h => by simp only [not_not.1 h])
  have e₃ : ψ.gamma s = _ := Eq.trans (by simp [Hecke.gamma, Hecke.gammaAt]) (e s (one_pos.trans l))
  simp only [h.eq l, ψ.series_eq_exp l, Hecke.factor, logLocalFactorProduct, e₁, e₂, e₃, ofReal_zero, zero_mul, sub_zero, ← exp_add]; congr 2; ring

theorem exists_xi_step : ∃ C ≥ (0 : ℝ), ∀ {K : Type} [Field K] [NumberField K] {m Λ}, (1 : Hecke K).IsXi m 0 Λ → ∀ x ≥ (2 : ℝ),
    ‖Λ (x + 2)‖ ≤ Real.exp (finrank ℚ K * (C + Real.log (rootDiscr K) + Real.log x)) * ‖Λ x‖ := by
  obtain ⟨C, p, near⟩ := Hecke.series_near
  refine ⟨2 * C + 5, by positivity, fun {K} _ _ m Λ h x l => ?_⟩
  have x₀ : 0 < x := by linarith
  have n : (1 : ℝ) ≤ finrank ℚ K := mod_cast finrank_pos
  have h₁ : ‖(((x + 2) * (x + 2 - 1)) ^ m : ℂ)‖ ≤ Real.exp (5 * finrank ℚ K) * ‖((x * (x - 1)) ^ m : ℂ)‖ := by
    grw [← Real.add_one_le_exp, ← n]
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le
    · simp
    norm_cast; rw [Real.norm_of_nonneg, Real.norm_of_nonneg] <;> push_cast <;> nlinarith
  have h₂ : ‖exp (Real.log (1 : Hecke K).level / 2 * (x + 2))‖ = Real.exp (finrank ℚ K * Real.log (rootDiscr K)) * ‖exp (Real.log (1 : Hecke K).level / 2 * x)‖ := by
    have : finrank ℚ K * Real.log (rootDiscr K) = Real.log (1 : Hecke K).level := by
      rw [rootDiscr_def, Real.log_rpow (by simp [discr_ne_zero])]; simp [Hecke.level, finrank_pos.ne']
    rw [this]; generalize Real.log _ = y; simp [norm_exp, ← Real.exp_add]; ring
  have h₃ : ‖(1 : Hecke K).gamma (x + 2)‖ ≤ Real.exp (finrank ℚ K * Real.log x) * ‖(1 : Hecke K).gamma x‖ := by
    simp only [Hecke.gamma, Hecke.gammaAt, norm_prod]
    calc _ ≤ ∏ v : InfinitePlace K, ∏ i ∈ .range v.mult, x * ‖Gammaℝ (x + ((1 : Hecke K).shift v + i))‖ := by
          gcongr with v _ i k
          have : (i : ℝ) ≤ 1 := by have := Finset.mem_range.1 k; unfold InfinitePlace.mult at this; split_ifs at this <;> norm_cast <;> omega
          rw [add_right_comm, show x + ((1 : Hecke K).shift v + i) = (x + i : ℝ) by simp [Hecke.shift, Hecke.order],
            Gammaℝ_add_two (ofReal_ne_zero.2 (by positivity)), div_div, mul_div_assoc, norm_mul, mul_comm]
          gcongr; norm_cast; rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith [Real.two_le_pi]
      _ = _ := by simp [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.exp_nat_mul, Real.exp_log x₀]
  have h₄ := (near (1 : Hecke K) (x + 2) (by simp; linarith)).1.trans (le_mul_of_one_le_right (by positivity) (near (1 : Hecke K) x (by simp; linarith)).2)
  rw [h.eq (by simp; linarith), h.eq (by simp; linarith)]
  simp only [ofReal_zero, zero_mul, sub_zero, Hecke.factor, norm_mul]
  grw [h₁, h₂, h₃, h₄]
  rw [show finrank ℚ K * (2 * C + 5 + Real.log (rootDiscr K) + Real.log x) =
    C * finrank ℚ K + C * finrank ℚ K + 5 * finrank ℚ K + finrank ℚ K * Real.log (rootDiscr K) + finrank ℚ K * Real.log x by ring]
  simp only [Real.exp_add]; exact le_of_eq (by ring)

theorem sum_zeros_le {n : ℝ → ℕ} (h : LFun.Sparse fun t => n t) {y c : ℝ} (l : 2 < y)
    (le : ‖product (fun t => n t) (-I * y)‖ ≤ Real.exp c * ‖product (fun t => n t) (-I * (y - 2 : ℝ))‖) (T : Finset ℝ) : ∑ t ∈ T, n t * (y / (y ^ 2 + t ^ 2)) ≤ c := by
  have p : 0 < y - 2 := sub_pos.2 l
  have q : 0 < y := by linarith
  simp only [fun x (p : 0 < x) => LFun.Sparse.product_eq_exp (n := fun t => n t) (u := -I * (x : ℝ)) h (by simp [p.ne']), p, q, norm_exp, ← Real.exp_add,
    Real.exp_le_exp, Int.cast_natCast, ← sub_le_iff_le_add] at le
  have S (x : ℝ) := hasSum_re (h.summable_mul small_logElem (-I * x)).hasSum
  have re {x : ℝ} (p : 0 < x) t : (logElem t (-I * x)).re = (Real.log (x ^ 2 + t ^ 2) - Real.log (t ^ 2)) / 2 := by
    obtain rfl | z := eq_or_ne t 0
    · simp [logElem, lin, log_re]
    rw [← Real.log_div (by positivity) (by positivity), ← Real.log_sqrt (by positivity)]
    simp [logElem, lin, log_re, z, norm_def, normSq_apply, -Real.sqrt_div']; congr 2; field_simp; ring
  have key t : n t * (y / (y ^ 2 + t ^ 2)) ≤ (n t * logElem t (-I * y)).re - (n t * logElem t (-I * (y - 2 : ℝ))).re := by
    rw [← ofReal_natCast, re_ofReal_mul, re_ofReal_mul, ← mul_sub, re p, re q]; gcongr
    have := Real.log_le_sub_one_of_pos (x := ((y - 2) ^ 2 + t ^ 2) / (y ^ 2 + t ^ 2)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    suffices ((y - 2) ^ 2 + t ^ 2) / (y ^ 2 + t ^ 2) + 2 * (y / (y ^ 2 + t ^ 2)) ≤ 1 by linarith
    field_simp; linarith
  exact (Finset.sum_le_sum fun t _ => key t).trans ((sum_le_hasSum T (fun t _ => le_trans (by positivity) (key t)) ((S y).sub (S (y - 2)))).trans le)

theorem exists_zeros_le : ∃ C ≥ (0 : ℝ), ∀ {K : Type} [Field K] [NumberField K] {m Λ} {n : ℝ → ℕ}, (1 : Hecke K).IsXi m 0 Λ → (LFun.Sparse fun t => n t) →
    (∃ c > 0, ∀ x > (0 : ℝ), ‖product (fun t => n t) (up x)‖ = c * ‖Λ x‖) → ∀ y ≥ 4, ∀ T : Finset ℝ,
      ∑ t ∈ T, n t * (y / (y ^ 2 + t ^ 2)) ≤ finrank ℚ K * (C + Real.log (rootDiscr K) + Real.log y) := by
  obtain ⟨C, p, step⟩ := exists_xi_step
  refine ⟨C, p, fun {K} _ _ m Λ n h s ⟨c, q, e⟩ y l => sum_zeros_le s (by linarith) ?_⟩
  rw [show -I * y = up (y - 3 / 2 + 2 : ℝ) by simp [LFun.up]; ring, show -I * (y - 2 : ℝ) = up (y - 3 / 2 : ℝ) by simp [LFun.up]; ring,
    e _ (by linarith), e _ (by linarith), mul_left_comm, ofReal_add]
  gcongr c * ?_
  refine (step h _ (by linarith)).trans ?_
  gcongr <;> linarith

end GaussianFoundations.Motives.Conductors
end
end

-- Motives/NumberFields/MarkedLine/FermatBinomial.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields
open Polynomial Finset NumberField Filter
open Ideles (Place)
open GaussianFoundations.Theta.Jet (part coeff_part)
variable {K : Type} [Field K] {p : ℕ} {f g : K[X]}

def cartier (r : Fin p) : K[X] →ₗ[K] K[X] := lsum fun i => if i % p = r then monomial (i / p) else 0

theorem cartier_monomial (r : Fin p) (i) (c : K) : cartier r (monomial i c) = if i % p = r then monomial (i / p) c else 0 := by
  rw [cartier, lsum_apply, sum_monomial_index _ _ (by simp)]; split <;> rfl

@[simp] theorem coeff_cartier (r : Fin p) (f : K[X]) (i) : (cartier r f).coeff i = f.coeff (p * i + r) := by
  induction f using Polynomial.induction_on' with
  | add f g a b => simp [a, b]
  | monomial j c =>
    have := Nat.div_mod_unique (a := j) (d := i) (c := r) r.pos
    rw [cartier_monomial]; split <;> simp only [coeff_monomial, coeff_zero] <;> grind

theorem cartier_mul (r : Fin p) (g f : K[X]) : cartier r (expand K p g * f) = g * cartier r f := by
  induction g using Polynomial.induction_on' with
  | add f g a b => simp [add_mul, a, b]
  | monomial j c =>
    induction f using Polynomial.induction_on' with
    | add f g a b => simp only [mul_add, map_add, a, b]
    | monomial i d => simp [monomial_mul_monomial, cartier_monomial, Nat.add_mul_div_right _ _ r.pos, add_comm]

theorem sum_cartier (h : 0 < p) (f : K[X]) : ∑ r : Fin p, X ^ r.1 * expand K p (cartier r f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g a b => simp only [map_add, mul_add, sum_add_distrib, a, b]
  | monomial i c =>
    rw [Fintype.sum_eq_single ⟨i % p, Nat.mod_lt _ h⟩ fun r n => by simp [cartier_monomial, (Fin.val_ne_of_ne n).symm]]
    simp [cartier_monomial, Nat.div_add_mod']

variable [NumberField K] {𝔭 : Place K} {k l : ℕ} {b c : K}

def Divisible (𝔭 : Place K) (k : ℕ) (f : K[X]) : Prop := ∀ i, 𝔭.valuation K (f.coeff i) ≤ .exp (-k)

namespace Divisible

theorem zero : Divisible 𝔭 k 0 := fun _ => by simp
theorem mono (h : Divisible 𝔭 k f) (e : l ≤ k) : Divisible 𝔭 l f := fun i => (h i).trans (by simpa)
theorem add (h : Divisible 𝔭 k f) (h' : Divisible 𝔭 k g) : Divisible 𝔭 k (f + g) := fun i => by rw [coeff_add]; exact Valuation.map_add_le _ (h i) (h' i)
theorem sub (h : Divisible 𝔭 k f) (h' : Divisible 𝔭 k g) : Divisible 𝔭 k (f - g) := fun i => by rw [coeff_sub]; exact Valuation.map_sub_le _ (h i) (h' i)
theorem sum {ι} {s : Finset ι} {f : ι → K[X]} (h : ∀ i ∈ s, Divisible 𝔭 k (f i)) : Divisible 𝔭 k (∑ i ∈ s, f i) := sum_induction _ _ (fun _ _ => add) zero h

theorem mul (h : Divisible 𝔭 k f) (h' : Divisible 𝔭 l g) : Divisible 𝔭 (k + l) (f * g) := fun i => by
  rw [coeff_mul, Nat.cast_add, neg_add, WithZero.exp_add]
  exact Valuation.map_sum_le _ fun x _ => (map_mul ..).trans_le (mul_le_mul' (h _) (h' _))

theorem monomial (h : 𝔭.valuation K c ≤ .exp (-k)) (j) : Divisible 𝔭 k (monomial j c) := fun i => by rw [coeff_monomial, Finsupp.single_apply]; split; exacts [h, by simp]
theorem C (h : 𝔭.valuation K c ≤ 1) : Divisible 𝔭 0 (C c) := monomial h 0
theorem natCast (n : ℕ) : Divisible 𝔭 0 n := C (Theta.Bubble.valuation_natCast 𝔭 n)
theorem X : Divisible 𝔭 0 X := monomial (by simp) 1

theorem pow (h : Divisible 𝔭 k f) : ∀ n, Divisible 𝔭 (k * n) (f ^ n)
  | 0 => by simpa using natCast 1
  | n + 1 => pow_succ f n ▸ (h.pow n).mul h

theorem pow₀ (h : Divisible 𝔭 0 f) (n : ℕ) : Divisible 𝔭 0 (f ^ n) := by simpa using h.pow n

theorem comp (h : Divisible 𝔭 k f) (h' : Divisible 𝔭 0 g) : Divisible 𝔭 k (f.comp g) := by
  rw [comp_eq_sum_left]; exact sum fun i _ => (monomial (h i) 0).mul (h'.pow₀ i)

theorem part (h : Divisible 𝔭 k f) (t) : Divisible 𝔭 k (part t f) := fun i => by rw [coeff_part]; split; exacts [h i, by simp]
theorem cartier (h : Divisible 𝔭 k f) (r : Fin p) : Divisible 𝔭 k (cartier r f) := fun i => coeff_cartier r f i ▸ h _

theorem add_pow_coeff (h : Divisible 𝔭 0 f) (h' : Divisible 𝔭 1 g) (m k : ℕ) : ∃ e, Divisible 𝔭 k e ∧ f ^ m ∣ (g + f) ^ (m + k) - e := by
  rw [add_pow]
  refine sum_induction _ (fun x => ∃ e, Divisible 𝔭 k e ∧ f ^ m ∣ x - e) (fun x y ⟨e, a, b⟩ ⟨e', a', b'⟩ =>
    ⟨_, a.add a', by rw [add_sub_add_comm]; exact b.add b'⟩) ⟨0, zero, by simp⟩ fun j _ => ?_
  obtain l | l := le_total k j
  · exact ⟨_, (((h'.pow j).mul (h.pow₀ (m + k - j))).mul (natCast ((m + k).choose j))).mono (by simpa), by simp⟩
  · exact ⟨0, zero, by rw [sub_zero]; exact ((pow_dvd_pow f (by omega)).mul_left _).mul_right _⟩

end Divisible

structure Fermat (p : ℕ) (𝔭 : Place K) (b c : K) : Prop where
  prime : p.Prime
  char : 𝔭.valuation K p ≤ .exp (-1)
  left : 𝔭.valuation K b ≤ 1
  sub : 𝔭.valuation K (b ^ p - c) ≤ .exp (-1)

namespace Fermat
variable (h : Fermat p 𝔭 b c)
include h

theorem right : 𝔭.valuation K c ≤ 1 := by
  simpa using Valuation.map_sub_le _ ((map_pow ..).trans_le (pow_le_one' h.left p)) (h.sub.trans (WithZero.exp_le_exp (b := (0 : ℤ)) |>.2 (by simp)))

theorem divisible : Divisible 𝔭 1 ((X - C b) ^ p - expand K p (X - C c)) := by
  have e := add_pow_prime_eq' h.prime (X - C b) (C b)
  have s : Divisible 𝔭 0 (∑ k ∈ Ioo 0 p, (X - C b) ^ k * C b ^ (p - k) * ((p.choose k / p : ℕ) : K[X])) :=
    .sum fun k _ => (((Divisible.X.sub (.C h.left)).pow₀ _).mul ((Divisible.C h.left).pow₀ _)).mul (.natCast _)
  convert (Divisible.zero.sub (.monomial (k := 1) h.sub 0)).sub ((Divisible.monomial (k := 1) h.char 0).mul s) using 1
  simp only [monomial_zero_left, map_sub, expand_X, expand_C, map_pow, map_natCast]
  rw [sub_add_cancel] at e; linear_combination -e

theorem valuation_le {m i : ℕ} (r : Fin p) (hg : Divisible 𝔭 0 g) (l : i < m) :
    𝔭.valuation K (((cartier r ((X - C b) ^ (p * (m + k)) * g)).comp (X + C c)).coeff i) ≤ .exp (-k) := by
  obtain ⟨e, d, q, eq⟩ := Divisible.add_pow_coeff (f := expand K p (X - C c)) (by simpa using (Divisible.X.pow₀ p).sub (.C h.right)) h.divisible m k
  rw [sub_add_cancel, ← pow_mul, sub_eq_iff_eq_add, ← map_pow] at eq
  rw [eq, add_mul, mul_assoc, map_add, cartier_mul]
  simpa [coeff_X_pow_mul', l.not_ge] using ((d.mul hg).cartier r).comp (Divisible.X.add (.C h.right)) i

end Fermat

theorem valuation_le_of_mem {x : 𝓞 K} (h : x ∈ 𝔭.asIdeal) : 𝔭.valuation K (algebraMap _ K x) ≤ .exp (-1) := by
  rw [𝔭.valuation_of_algebraMap]; exact (𝔭.intValuation_le_pow_iff_mem x 1).2 (by simpa)

theorem eventually_fermat (b : K) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 F, IsFrob p 𝔭 F → Fermat p 𝔭 b (F b) := by
  obtain ⟨d, x, d0, e⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ b)).exists_nsmul_eq (𝓞 K)
  filter_upwards [eventually_gt_atTop d] with p l prime 𝔭 F h
  have char : 𝔭.valuation K p ≤ .exp (-1) := by simpa only [map_natCast] using valuation_le_of_mem h.mem
  have one : 𝔭.valuation K d = 1 := by
    rw [← map_natCast (algebraMap (𝓞 K) K), 𝔭.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
    obtain ⟨u, v, e⟩ := (Nat.coprime_of_lt_prime d0 l prime).cast (R := 𝓞 K)
    exact fun m => 𝔭.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ h.mem) (Ideal.mul_mem_left _ _ m))
  have frob (x : 𝓞 K) : 𝔭.valuation K (F (algebraMap _ K x) - algebraMap _ K x ^ p) ≤ .exp (-1) := valuation_le_of_mem (h.sub_mem x)
  have left : 𝔭.valuation K b ≤ 1 := by simpa [← e, one] using 𝔭.valuation_le_one (K := K) x
  have := Valuation.map_sub_le _ ((map_mul ..).trans_le (mul_le_of_le_of_le_one (frob d) ((map_pow ..).trans_le (pow_le_one' left p)))) (frob x)
  refine ⟨prime, char, left, le_trans (le_of_eq ?_) this⟩
  rw [← one_mul (𝔭.valuation K _), ← one, ← map_mul, ← e]; congr 1; simp; ring

end GaussianFoundations.Motives.Fields
end
end

