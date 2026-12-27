import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08LookupFactors
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Finite lookup and simultaneous action on disjoint bit positions. -/
noncomputable section

/- XTR/Lookup/Compile -/
namespace Conjectures.Bsd.ErXtrClean.XTR.Lookup
open Equiv
open scoped Classical

/-! Addressed permutation families, respecting arbitrary partitions.
Program uses controlled moves, and scratch bits with no initialization. -/

variable {A S X Y : Type}

/-- Scratch permutation. -/
def dirty : Perm S →* Perm (S × X) where
  toFun g := prodCongr g (Equiv.refl _)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

/-- Controlled by scratch. -/
def ask : (S → Perm X) →* Perm (S × X) where
  toFun g := prodCongrRight g
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

def payload : Perm X →* Perm (S × X) where
  toFun g := ask (fun _ => g)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

/-- Either a single scratch permutation chosen at a subset of addresses,
or a fixed payload permutation controlled by scratch. -/
def Gate (ok : Perm X → Prop) (f : A → Perm (S × X)) : Prop :=
  (∃ g : Perm S, ∀ a, f a = 1 ∨ f a = dirty g) ∨
  (∃ q : S → Perm X, (∀ s, ok (q s)) ∧ ∀ a, f a = ask q)

def length (m n : ℕ) := (4*n) * ((m+1) * (m+1+m))

/-- Compile with admissible gates, restoring scratch. -/
def Compiles (S : Type) (ok : Perm X → Prop) (l : ℕ) (p : A → Perm X) :=
  Steps (Gate (S := S) ok) l (fun a => payload (p a))

variable {ok : Perm X → Prop} {m n l : ℕ}

lemma dirt {p : A → Perm S} (h : Steps Click m p) :
    Steps (Gate ok) m (fun a => dirty (p a)) :=
  h.map dirty (by
    rintro f ⟨g,hg⟩
    left
    refine ⟨g, fun a => ?_⟩
    dsimp
    rcases hg a with e|e
    · left; rw [e,map_one]
    · right; rw [e])

lemma query {p : A → Perm S} (go : Steps Click m p)
    (back : Steps Click m (fun a => (p a)⁻¹))
    (q : S → Perm X) (h : ∀ s, ok (q s)) :
    Steps (Gate ok) (m+1+m) (fun a => ask (fun s => q (p a s))) := by
  have r : Steps (Gate ok) 1 (fun _ : A => ask q) :=
    .one (.inr ⟨q,h,fun _ => rfl⟩)
  convert ((dirt back).mul r).mul (dirt go) using 1
  exact funext fun a => Equiv.ext fun _ =>
    Prod.ext ((p a).symm_apply_apply _).symm rfl

/-- Mask lets us implement additive layer. -/
lemma layer (mask : Mask A S m n)
    (t : (A → B) → Perm X) (h : ∀ v, ok (t v))
    (add : ∀ v w, t (v+w) = t v * t w) :
    Compiles S ok (n*(m+1+m)) (fun a => t (single a)) := by
  obtain ⟨r,p,go,back,sum⟩ := mask
  have z : t 0 = 1 := mul_left_cancel (a := t 0) (by rw [← add,zero_add,mul_one])

  unfold Compiles
  convert Steps.series (fun i =>
    query (go i) (back i) (fun s => t (r i s)) (fun s => h _)) using 1
  funext a
  rw [← map_word]
  change ask (fun _ => t (single a)) = _
  apply congrArg
  funext s
  rw [word_apply, word_of_add t add z, sum]

lemma compile (mask : Mask A S m n) {p : A → Perm X} (f : Factors l p ok) :
    Compiles S ok (l*(n*(m+1+m))) p := by
  obtain ⟨t,h,add,w⟩ := f
  unfold Compiles
  convert Steps.series (fun i => layer mask (t i) (h i) (add i)) using 1
  funext a
  rw [← map_word, w]

/-- Unified condition, optional stronger preservation of literal value. -/
def Pres (k : X → Y) (strong : Bool) (p : Perm X) :=
  Respects k p ∧ (strong → Keeps k p)

/-- Compile permutation table with scratch and partition constraint. -/
theorem lookup [Finite A] [Finite S] [Finite X] (k : X → Y)
    (a : Nat.card A ≤ 2^m) (s : 2^(m*(m+1)) ∣ Nat.card S)
    (x : Nat.card X ≤ 2^n)
    (strong : Bool)
    (p : A → Perm X) (h : ∀ i, Pres k strong (p i)) :
    Compiles S (Pres k strong) (length m n) p := by
  apply compile (mask a s)
  by_cases b : strong
  · have f := factors_keeps k x p (fun i => (h i).2 b)
    exact (f.pad (by omega) (fun _ => rfl)).mono fun _ e =>
      ⟨Keeps.respects k e, fun _ => e⟩
  · exact (factors_respects k x p (fun i => (h i).1)).mono
      fun _ e => ⟨e, fun eq => absurd eq b⟩

end Conjectures.Bsd.ErXtrClean.XTR.Lookup

/- XTR/Lookup/Local -/
namespace Conjectures.Bsd.ErXtrClean.XTR.Local
open Lookup Equiv Function Classical

variable {U I : Type}

abbrev Bits (U : Type) := U → Bool
abbrev Op (U : Type) := Perm (Bits U)

def peek (e : I ↪ U) (x : Bits U) : Bits I := x ∘ e

def patch (e : I ↪ U) (x : Bits U) (p : Bits I) : Bits U :=
  Function.extend e p x

theorem changed (e : I ↪ U) (x p i) : patch e x p (e i) = p i :=
  e.injective.extend_apply _ _ _

theorem unchanged {e : I ↪ U} (x p) {u} (h : u ∉ Set.range e) :
    patch e x p u = x u := dite_eq_right h

def write (e : I ↪ U) (g : Op I) (x : Bits U) := patch e x (g (peek e x))

theorem peek_write (e : I ↪ U) (g : Op I) (x) :
    peek e (write e g x) = g (peek e x) := funext fun _ => changed ..

theorem write_one (e : I ↪ U) (x) : write e 1 x = x := by
  funext u; unfold write
  by_cases h : u ∈ Set.range e
  · obtain ⟨_,rfl⟩ := h; exact changed ..
  · exact unchanged _ _ h

theorem write_mul (e : I ↪ U) (g h : Op I) (x) :
    write e (g*h) x = write e g (write e h x) := by
  funext u
  by_cases k : u ∈ Set.range e
  · obtain ⟨i,rfl⟩ := k
    change peek e (write e (g*h) x) i = peek e (write e g (write e h x)) i
    rw [peek_write,peek_write,peek_write]; rfl
  · unfold write; rw [unchanged _ _ k,unchanged _ _ k,unchanged _ _ k]

/-- Local gate on an embedded block. -/
def localize (e : I ↪ U) : Op I →* Op U where
  toFun g := ⟨write e g,write e g⁻¹,
    fun x => by rw [← write_mul,inv_mul_cancel,write_one],
    fun x => by rw [← write_mul,mul_inv_cancel,write_one]⟩
  map_one' := Equiv.ext (write_one e)
  map_mul' g h := Equiv.ext (write_mul e g h)

theorem at_bit (e : I ↪ U) (g : Op I) (x i) :
    localize e g x (e i) = g (peek e x) i := changed ..

theorem off {e : I ↪ U} (g : Op I) (x) {u} (h : u ∉ Set.range e) :
    localize e g x u = x u := unchanged _ _ h

def move (σ : Perm U) : Op U := Equiv.arrowCongr σ (Equiv.refl _)
theorem here (σ : Perm U) (x u) : move σ x (σ u) = x u := by
  change x (σ.symm _) = _; simp

def Pres (s : Finset U) (g : Op U) :=
  ∀ x y, (∀ i ∈ s, g x i = g y i) ↔ (∀ i ∈ s, x i = y i)

theorem local_pres (s : Finset U) (e : I ↪ U) (g : Op I) (k : ∀ i, e i ∈ s) :
    Pres s (localize e g) ∧
      ∀ x u, u ∉ s → localize e g x u = x u := by
  have f (g : Op I) {x y : Bits U} (h : ∀ i ∈ s, x i = y i) (u) (m : u ∈ s) :
      localize e g x u = localize e g y u := by
    by_cases r : u ∈ Set.range e
    · obtain ⟨i,rfl⟩ := r
      rw [at_bit,at_bit,show peek e x = peek e y from funext fun j => h _ (k j)]
    · rw [off _ _ r,off _ _ r,h _ m]
  constructor
  · intro x y; refine ⟨fun h => ?_, f g⟩
    simpa using (f g⁻¹ h)
  · exact fun _ _ m => off _ _ (by rintro ⟨i,rfl⟩; exact m (k i))

def lockBits (s : Finset U) (g : Op U) (x : Bits U) (i) :=
  if i ∈ s then g x i else x i

theorem lock_inj {s : Finset U} {g : Op U} (p : Pres s g) : Injective (lockBits s g) := by
  intro x y h
  replace h (i) := congrFun h i; unfold lockBits at h
  have k := (p x y).mp fun i m => by simpa [m] using h i
  funext i; by_cases m : i ∈ s
  · exact k i m
  · simpa [m] using h i

/-- If partition preserved, apply action on read bits only. -/
def lock [Finite U] (s : Finset U) (g : Op U) : Op U :=
  if h : Pres s g then Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (lock_inj h))
  else 1

theorem lock_eq [Finite U] {s : Finset U} {g : Op U} (p : Pres s g) (x i) :
    lock s g x i = if i ∈ s then g x i else x i := by rw [lock,dite_eq_left p]; rfl

theorem embed [Finite U] [Finite I] (h : Nat.card I ≤ Nat.card U) : Nonempty (I ↪ U) := by
  let := Fintype.ofFinite U; let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact Embedding.nonempty_of_card_le h

variable {S : Type}

/-- By coordinate permutation, can use fixed site within the reading,
putting the desired bits of the payload there. -/
theorem place [Finite I] [Finite S] (site : S ⊕ I ↪ U) (e : I ↪ U)
    (s : Finset I) (r : Finset U) (h : ∀ i ∈ s, e i ∈ r)
    (n : Nat.card (S ⊕ I) ≤ r.card) :
    ∃ σ : Perm U,
      (∀ i ∈ s, σ (e i) = site (.inr i)) ∧
      (∀ j, site j ∈ r.map σ.toEmbedding) := by
  let := Fintype.ofFinite I; let := Fintype.ofFinite S
  obtain ⟨f⟩ := embed (show Nat.card (S ⊕ I) ≤ Nat.card r by simpa [Nat.card_eq_fintype_card] using n)
  obtain ⟨ρ,k⟩ := Perm.exists_extending_pair (fun i : s => f (.inr i))
    (fun i : s => (⟨e i,h i i.2⟩ : r))
    (fun _ _ z => Subtype.ext (Sum.inr.inj (f.injective z)))
    (fun _ _ z => Subtype.ext (e.injective (congrArg Subtype.val z)))
  obtain ⟨σ,a⟩ := Perm.exists_extending_pair (fun j => (ρ (f j)).val) site
    (Subtype.val_injective.comp (ρ.injective.comp f.injective)) site.injective
  refine ⟨σ, ?_, fun j => Finset.mem_map.mpr ⟨_,(ρ (f j)).property,a j⟩⟩
  intro i m
  specialize a (.inr i)
  have z := k ⟨i,m⟩
  rw [show ρ (f (.inr i)) = _ from z] at a; exact a

def house (site : S ⊕ I ↪ U) : Perm (Bits S × Bits I) →* Op U :=
  (localize site).comp (sumArrowEquivProdArrow ..).symm.permCongrHom.toMonoidHom

def slot (site : S ⊕ I ↪ U) : I ↪ U := ⟨fun i => site (.inr i),
  fun _ _ h => Sum.inr.inj (site.injective h)⟩

theorem house_payload (site : S ⊕ I ↪ U) (g : Op I) :
    house site (payload g) = localize (slot site) g := by
  unfold house
  rw [MonoidHom.comp_apply]
  refine Equiv.ext fun x => funext fun u => ?_
  by_cases h : u ∈ Set.range site
  · obtain ⟨j,rfl⟩ := h
    rw [at_bit]
    cases j with
    | inr i => exact (at_bit (slot site) g x i).symm
    | inl j =>
      have m : site (.inl j) ∉ Set.range (slot site) := by
        rintro ⟨_,e⟩; cases site.injective e
      rw [off _ _ m]; rfl
  · rw [off _ _ h]
    exact (off _ _ (by rintro ⟨_,rfl⟩; exact h ⟨_,rfl⟩)).symm

theorem read_match [Finite I] (r : Finset U) (s : Finset I)
    (e f : I ↪ U) (σ : Perm U) (hit : ∀ i ∈ s, σ (e i) = f i)
    (back : ∀ i, e i ∈ r → i ∈ s)
    (g : Op I) (p : Pres s g) (x) (u) (m : u ∈ r) :
    localize f (lock s g) (move σ x) (σ u) = localize e g x u := by
  by_cases h : u ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    have k := back i m
    rw [hit i k,at_bit,at_bit,lock_eq p,ite_eq_left k]
    exact (p _ _).mpr (fun j z => by
      change move σ x (f j) = _; rw [← hit j z,here]; rfl) i k
  rw [off _ _ h,← here σ x u]
  by_cases z : σ u ∈ Set.range f
  · obtain ⟨i,a⟩ := z
    have k : i ∉ s := fun w => h ⟨_,σ.injective ((hit i w).trans a)⟩
    rw [← a,at_bit,lock_eq p,ite_eq_right k]; rfl
  exact off _ _ z

theorem gate_click {A X : Type} {ok : Perm X → Prop} {f : A → Perm (S × X)}
    (g : Gate ok f) : Click f := by
  rcases g with ⟨_,k⟩ | ⟨_,_,k⟩
  · exact ⟨_,k⟩
  · exact ⟨_,fun a => Or.inr (k a)⟩

/-- Small block recoder preserving the subpacket read. After one
coordinate permutation, its read action is implemented by a word from
a short menu of gates pure on the permuted read set. -/
theorem small_menu [Finite I] [Finite U] (source : Finset (Op I)) (m : ℕ)
    (adm : source.card * 2^(Nat.card I) ≤ 2^m)
    (room : m*(m+1) + Nat.card I ≤ Nat.card U) :
    ∃ menu : Finset (Op U), menu.card ≤ length m (Nat.card I) + 1 ∧
      ∀ (g : Op I), g ∈ source →
        ∀ (e : I ↪ U) (r : Finset U) (s : Finset I), (∀ i, e i ∈ r ↔ i ∈ s) →
          m*(m+1) + Nat.card I ≤ r.card → Pres s g →
          ∃ (σ : Perm U) (w : Fin (length m (Nat.card I)) → Op U),
            (∀ j, w j ∈ menu ∧ Pres (r.map σ.toEmbedding) (w j) ∧
              ∀ x u, u ∉ r.map σ.toEmbedding → w j x u = x u) ∧
            ∀ x u, u ∈ r → word w (move σ x) (σ u) = localize e g x u := by
  let := Fintype.ofFinite I
  let D := Fin (m*(m+1))
  obtain ⟨site⟩ := embed (show Nat.card (D ⊕ I) ≤ Nat.card U by simpa [D,Nat.card_eq_fintype_card] using room)
  let target (a : source × Finset I) := lock a.2 a.1.val
  obtain ⟨w,h,val⟩ := lookup (S := Bits D) (m := m) (n := Nat.card I)
    (fun _ => ())
    (by simpa [Nat.card_eq_fintype_card] using adm)
    (by simp [Bits,D,Nat.card_eq_fintype_card])
    (by simp [Bits,Nat.card_eq_fintype_card]) false target
    (fun _ => ⟨fun _ _ => Iff.rfl, by simp⟩)
  choose turn step using fun j => gate_click (h j)
  refine ⟨insert 1 (Finset.univ.image fun j => house site (turn j)), ?_, ?_⟩
  · exact (Finset.card_insert_le ..).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) _)
  intro g hg e r s eq n p
  obtain ⟨σ,hit,fits⟩ := place site e s r (fun i => (eq i).mpr)
    (by simpa [D,Nat.card_eq_fintype_card] using n)
  let a := ((⟨g,hg⟩ : source),s)
  refine ⟨σ,fun j => house site (w j a), ?_, ?_⟩
  · intro j
    refine ⟨?_,local_pres _ site _ fits⟩
    rcases step j a with z|z
    · simp [z]
    · dsimp only; rw [z]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  · rw [← map_word,val,house_payload]
    exact read_match r s e (slot site) σ hit (fun i => (eq i).mp) g p

end Conjectures.Bsd.ErXtrClean.XTR.Local

/- XTR/Lookup/Rep -/
namespace Conjectures.Bsd.ErXtrClean.XTR
open Lookup

namespace Local
open Equiv
variable {I U : Type} {n : ℕ}

def row (e : Fin n × I ↪ U) (j : Fin n) : I ↪ U :=
  ⟨fun i => e (j,i),fun _ _ h => congrArg Prod.snd (e.injective h)⟩

def echo (e : Fin n × I ↪ U) (g : Op I) : Op U :=
  word (fun j => localize (row e j) g)

theorem quiet {u : U} (w : Fin n → Op U) (h : ∀ j x, w j x u = x u) (x) :
    word w x u = x u := by
  induction n with
  | zero => rw [word_zero]; rfl
  | succ _ ih => rw [word_succ,Perm.mul_apply,h]; exact ih _ (fun j => h _)

theorem echo_off (e : Fin n × I ↪ U) (g : Op I) (x) (u)
    (h : ∀ j i, u ≠ e (j,i)) : echo e g x u = x u :=
  quiet _ (fun j y => off g y (by rintro ⟨i,rfl⟩; exact h j i rfl)) _

theorem echo_at (e : Fin n × I ↪ U) (g : Op I) (x) (j i) :
    echo e g x (e (j,i)) = g (peek (row e j) x) i := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    let f : Fin n × I ↪ U := ⟨fun ji => e (ji.1.succ, ji.2),by
      rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using e.injective h⟩
    rw [echo,word_succ,Perm.mul_apply]
    induction j using Fin.cases with
    | zero =>
      change localize (row e 0) g (echo f g x) (row e 0 i) = _
      rw [at_bit]
      have q : peek (row e 0) (echo f g x) = peek (row e 0) x :=
        funext fun _ => echo_off _ _ _ _ (fun a b h => by simpa using e.injective h.symm)
      rw [q]
    | succ k =>
      rw [off]
      · exact ih f k
      rintro ⟨a,h⟩; simpa using e.injective h.symm

end Local

end Conjectures.Bsd.ErXtrClean.XTR

/- XTR/Launch/Spool -/
namespace Conjectures.Bsd.ErXtrClean.XTR.Player

namespace Reel

open Equiv
variable {P Ω A : Type}

/-- A permutation set chart, with label positions and inert leftover. -/
def Display (act : Perm P → Perm Ω) (width bits : ℕ) : Prop :=
  ∃ (A N : Type) (_ : Finite A) (_ : Finite N) (b : ℕ)
    (e : Ω ≃ (A → P) × N),
    Nat.card A = width ∧ Nat.card N = 2^b ∧ b ≤ bits ∧
    ∀ g x, e (act g x) = (g ∘ (e x).1,(e x).2)

variable {act : Perm P → Perm Ω} {width bits : ℕ}

theorem Display.array (I : Type) [Finite I] (h : Display act width bits) :
    Display (fun g => arrowCongr (Equiv.refl I) (act g))
      (Nat.card I * width) (bits * Nat.card I) := by
  obtain ⟨A,N,f,n,b,e,rfl,c,l,m⟩ := h
  let i := (arrowCongr (Equiv.refl I) e).trans
    ((arrowProdEquivProdArrow I (fun _ => A → P) (fun _ => N)).trans
      (prodCongr (curry I A P).symm (Equiv.refl _)))
  refine ⟨_,_,inferInstance,inferInstance,b * Nat.card I,i,
    Nat.card_prod .., by rw [Nat.card_fun,c,pow_mul], by gcongr, ?_⟩
  intro g x
  refine Prod.ext (funext (fun r => ?_)) (funext (fun j => ?_))
  · exact congrFun (congrArg Prod.fst (m g (x r.1))) r.2
  · have y := congrArg Prod.snd (m g (x j)); exact y

theorem Display.noise (I : Type) [Finite I] (h : Display act width bits)
    (n : ℕ) (s : Nat.card I = 2^n) :
    Display (fun g => prodCongr (act g) (Equiv.refl I)) width (bits+n) := by
  obtain ⟨A,N,f,h,b,e,rfl,c,l,m⟩ := h
  refine ⟨A, N × I, f,inferInstance,b+n,
    ((prodCongr e (Equiv.refl I)).trans (prodAssoc ..)),
    rfl,by rw [Nat.card_prod,s,c,pow_add], by gcongr,?_⟩
  intro g x; simp [m]

/-- Elementary action by permuting packets (applying same permutation
of packet values on each). -/
theorem display_echo {I U : Type} [Finite U] {n : ℕ}
    (e : Fin n × I ↪ U) : Display (Local.echo e) n (Nat.card U) := by
  classical
  let B := {b // b ∉ Set.range e}
  let k : (Fin n × I) ⊕ B ≃ U :=
    (sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (sumCompl (· ∈ Set.range e))
  let g := ((arrowCongr k.symm (Equiv.refl Bool)).trans
    (sumArrowEquivProdArrow ..)).trans
      (prodCongr (curry ..) (Equiv.refl _))
  refine ⟨_,_,inferInstance,inferInstance,Nat.card B,g,Nat.card_fin _,
    by simp [Nat.card_fun,Nat.card_eq_fintype_card],
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective, ?_⟩
  intro p x
  refine Prod.ext (funext (fun j => funext (fun i => ?_))) (funext (fun b => ?_))
  · exact Local.echo_at e p x j i
  · exact Local.echo_off e p x b.val (fun j i h => b.property ⟨(j,i),h.symm⟩)

/-- Sampling with leftover (project the first component; it intertwines). -/
theorem Display.roll [Finite P] [Nonempty P] (h : Display act width bits) (n : ℕ)
    (w : width ≤ n) (b : bits ≤ n) :
    ∃ (S : Type), Finite S ∧ Nonempty S ∧ ∃ (i : (Fin n → P × Bool) ≃ Ω × S),
      ∀ (g : Perm P) (x : Fin n → P × Bool), (i (fun j => (g (x j).1,(x j).2))).1 = act g (i x).1 := by
  obtain ⟨A,N,f,F,r,e,rfl,c,l,m⟩ := h
  let := Fintype.ofFinite A; let := Fintype.ofFinite N
  let B := Fin (n - Nat.card A)
  let C := Fin (2^(n-r))
  let a : Fin n ≃ A ⊕ B := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,← Nat.card_eq_fintype_card]
    omega)
  let d : (Fin n → Bool) ≃ N × C := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin, ← Nat.card_eq_fintype_card (α:=N),c,← pow_add,
      show r + (n-r) = n by omega]; simp)
  let k := (arrowCongr a (Equiv.refl P)).trans (sumArrowEquivProdArrow ..)
  let v := ((arrowProdEquivProdArrow (Fin n) (fun _ => P) (fun _ => Bool)).trans
      (prodCongr k d)).trans (prodProdProdComm ..)
  let : Nonempty C := Fin.pos_iff_nonempty.mp (by positivity)
  refine ⟨_,inferInstance,inferInstance,v.trans (prodCongr e.symm (Equiv.refl _)),?_⟩
  intro g x
  change e.symm (v _).1 = act g (e.symm (v x).1)
  apply e.injective
  rw [m,e.apply_symm_apply,e.apply_symm_apply]; rfl

end Reel

end Conjectures.Bsd.ErXtrClean.XTR.Player

end
