import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Nullstellensatz

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 35.11(1), pp. 1917–1921. -/

namespace ArtB
noncomputable section
open MvPolynomial
open scoped Classical
variable {k A B ι : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
abbrev V (ι k : Type) [Field k] := idealOfVars ι k
abbrev P (ι k : Type) [Field k] := MvPolynomial ι k
theorem X_mem (i : ι) : X i ∈ V ι k := Ideal.subset_span ⟨i,rfl⟩
theorem mapPower {p : Ideal A} {q : Ideal B} {f : A →ₐ[k] B}
    (h : ∀ x ∈ p, f x ∈ q) (m : ℕ) {x : A} (hx : x ∈ p^m) : f x ∈ q^m := by
  have he : Ideal.map f p ≤ q := Ideal.map_le_iff_le_comap.mpr (fun x hx => h _ hx)
  have ht : Ideal.map f (p^m) ≤ q^m := by rw [Ideal.map_pow];exact pow_le_pow_left' he _
  exact (Ideal.map_le_iff_le_comap.mp ht) hx
theorem evalPower {w : ι → A} {p : Ideal A} (h : ∀ i, w i ∈ p) (m : ℕ) {F : P ι k}
    (hF : F ∈ V ι k ^ m) : aeval w F ∈ p^m := by
  apply mapPower (f := aeval w) _ m hF
  have hv : V ι k ≤ Ideal.comap (aeval w) p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change aeval w (X i : P ι k) ∈ p
    rw [aeval_X]
    exact h _
  exact fun _ hx => hv hx
structure Chart (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A]
    (p : Ideal A) (w : ι → A) : Prop where
  mem : ∀ i, w i ∈ p
  residue : ∀ x : A, ∃ c : k, x - algebraMap k A c ∈ p
  span : p ≤ Ideal.span (Set.range w) ⊔ p^2
variable {p : Ideal A} {w : ι → A}
theorem Chart.first (h : Chart k p w) {x : A} (hx : x ∈ p) :
    ∃ F : P ι k, F ∈ V ι k ∧ x - aeval w F ∈ p^2 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (h.span hx)
  suffices H : ∃ F : P ι k, F ∈ V ι k ∧ u - aeval w F ∈ p^2 by
    obtain ⟨F,hF,he⟩ := H
    exact ⟨F,hF,by rw [add_sub_right_comm];exact Ideal.add_mem _ he hv⟩
  clear hx
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨X i,X_mem _,by rw [aeval_X,sub_self];exact Ideal.zero_mem _⟩
  | zero => exact ⟨0,Ideal.zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨F,hF,he⟩ := hx
    obtain ⟨G,hG,hg⟩ := hy
    exact ⟨F+G,Ideal.add_mem _ hF hG,by rw [map_add,add_sub_add_comm];exact Ideal.add_mem _ he hg⟩
  | smul c x hx ih =>
    obtain ⟨F,hF,he⟩ := ih
    obtain ⟨b,hb⟩ := h.residue c
    have hp : x ∈ p := (Ideal.span_le.mpr (show Set.range w ⊆ ↑p by
      rintro _ ⟨i,rfl⟩;exact h.mem i)) hx
    refine ⟨C b*F,Ideal.mul_mem_left _ _ hF,?_⟩
    rw [smul_eq_mul,map_mul,aeval_C,show c*x-algebraMap k A b * aeval w F =
      (c-algebraMap k A b)*x + algebraMap k A b*(x-aeval w F) by ring]
    apply Ideal.add_mem
    · rw [pow_two];exact Ideal.mul_mem_mul hb hp
    · exact Ideal.mul_mem_left _ _ he
end
end ArtB

namespace ArtB
noncomputable section
open MvPolynomial
open scoped Classical
variable {k A ι : Type} [Field k] [CommRing A] [Algebra k A] {p : Ideal A} {w : ι → A}
theorem Chart.layer (h : Chart k p w) (m : ℕ) {x : A} (hx : x ∈ p^m) :
    ∃ F : P ι k, F ∈ V ι k ^ m ∧ x - aeval w F ∈ p^(m+1) := by
  induction m generalizing x with
  | zero =>
    obtain ⟨c,hc⟩ := h.residue x
    exact ⟨C c,by simp,by simpa using hc⟩
  | succ m ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨F,hF,he⟩ := ih ha
      obtain ⟨G,hG,hg⟩ := h.first hb
      refine ⟨F*G,by rw [pow_succ];exact Ideal.mul_mem_mul hF hG,?_⟩
      rw [map_mul,show a*b-aeval w F*aeval w G =
        (a-aeval w F)*b + aeval w F*(b-aeval w G) by ring]
      apply Ideal.add_mem
      · rw [pow_succ];exact Ideal.mul_mem_mul he hb
      · rw [show m+1+1=m+2 by omega,pow_add];exact Ideal.mul_mem_mul (evalPower h.mem m hF) hg
    · rintro a b ⟨F,hF,he⟩ ⟨G,hG,hg⟩
      exact ⟨F+G,Ideal.add_mem _ hF hG,by rw [map_add,add_sub_add_comm];exact Ideal.add_mem _ he hg⟩
theorem Chart.approx (h : Chart k p w) (m : ℕ) (x : A) : ∃ F : P ι k, x - aeval w F ∈ p^m := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨G,_,hG⟩ := h.layer m hF
    exact ⟨F+G,by rw [map_add,← sub_sub];exact hG⟩
theorem ord_iff (m : ℕ) (F : P ι k) :
    F ∈ V ι k ^ m ↔ (m : ℕ∞) ≤ MvPowerSeries.order (F : MvPowerSeries ι k) := by
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro h
    apply MvPowerSeries.nat_le_order
    intro d hd
    rw [coeff_coe,h _ hd]
  · intro h d hd
    rw [← coeff_coe]
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) h)
theorem ord_product (m n : ℕ) {F G : P ι k} (hF : F ∉ V ι k ^ m) (hG : G ∉ V ι k ^ n) :
    F*G ∉ V ι k ^ (m+n) := by
  rw [ord_iff,not_le] at hF hG ⊢
  rw [coe_mul,MvPowerSeries.order_mul,Nat.cast_add]
  exact ENat.add_lt_add hF hG
end
end ArtB

namespace ArtB
noncomputable section
open MvPolynomial
open scoped Classical
variable {k A B ι : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
variable {p : Ideal A} {w : ι → A} {q : Ideal B}
theorem diff_const {f g : P ι k →ₐ[k] B} (h : ∀ i, f (X i) - g (X i) ∈ q) (F : P ι k) :
    f F - g F ∈ q := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    change f (algebraMap k (P ι k) c) - g (algebraMap k (P ι k) c) ∈ _
    rw [AlgHom.commutes,AlgHom.commutes,sub_self];exact Ideal.zero_mem _
  | add F G hF hG => rw [map_add,map_add,add_sub_add_comm];exact Ideal.add_mem _ hF hG
  | mul_X F i hF =>
    rw [map_mul,map_mul,show f F*f (X i)-g F*g (X i) =
      (f F-g F)*f (X i) + g F*(f (X i)-g (X i)) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hF) (Ideal.mul_mem_left _ _ (h i))
theorem diff_pow {f g : P ι k →ₐ[k] B} (h : ∀ i, f (X i) - g (X i) ∈ q^2)
    (hg : ∀ x ∈ V ι k, g x ∈ q) (m : ℕ) {F : P ι k} (hF : F ∈ V ι k^m) :
    f F - g F ∈ q^(m+1) := by
  have hf (x : P ι k) (hx : x ∈ V ι k) : f x ∈ q := by
    have hd := diff_const h x
    have hq : q^2 ≤ q := by rw [pow_two];exact Ideal.mul_le_left
    simpa using Ideal.add_mem q (hq hd) (hg _ hx)
  induction m generalizing F with
  | zero =>
    rw [zero_add,pow_one]
    exact (show q^2 ≤ q by rw [pow_two];exact Ideal.mul_le_left) (diff_const h F)
  | succ m ih =>
    rw [pow_succ] at hF
    refine Submodule.mul_induction_on hF ?_ ?_
    · intro x hx y hy
      rw [map_mul,map_mul,show f x*f y-g x*g y = (f x-g x)*f y + g x*(f y-g y) by ring]
      apply Ideal.add_mem
      · rw [pow_succ];exact Ideal.mul_mem_mul (ih hx) (hf _ hy)
      · rw [show m+1+1=m+2 by omega,pow_add]
        exact Ideal.mul_mem_mul (mapPower hg _ hx) (diff_const h y)
    · intro x y hx hy
      rw [map_add,map_add,add_sub_add_comm]
      exact Ideal.add_mem _ hx hy
abbrev Jet (ι k : Type) [Field k] (m : ℕ) := P ι k ⧸ (V ι k)^m
abbrev π (ι k : Type) [Field k] (m : ℕ) := Ideal.Quotient.mkₐ k ((V ι k)^m)
abbrev N (ι k : Type) [Field k] (m : ℕ) := Ideal.map (π ι k m) (V ι k)
def lifts (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A] (p : Ideal A) (w : ι → A) :=
  ∀ m : ℕ, ∃ f : A →ₐ[k] Jet ι k m, (∀ x ∈ p, f x ∈ N ι k m) ∧
    ∀ i, f (w i) - π ι k m (X i) ∈ (N ι k m)^2
theorem nilN (ι k : Type) [Field k] (m : ℕ) : (N ι k m)^m = ⊥ := by
  rw [N,← Ideal.map_pow]
  apply bot_unique
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change Ideal.Quotient.mk (V ι k ^ m) x ∈ (⊥ : Ideal (Jet ι k m))
  simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hx
theorem faithful (hl : lifts k p w) (m : ℕ) {F : P ι k} (he : aeval w F ∈ p^m) :
    F ∈ V ι k^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hF := ih (Ideal.pow_le_pow_right (Nat.le_succ _) he)
    obtain ⟨f,hf,hw⟩ := hl (m+1)
    have hh := diff_pow (f := f.comp (aeval w)) (g := π ι k (m+1)) (q := N ι k (m+1))
      (fun i => by rw [AlgHom.comp_apply,aeval_X];exact hw i) (fun _ h => Ideal.mem_map_of_mem _ h) m hF
    have hv := mapPower hf (m+1) he
    rw [nilN] at hh hv
    simp only [AlgHom.comp_apply,Submodule.mem_bot] at hh hv
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((sub_eq_zero.mp hh).symm.trans hv)
end
end ArtB

namespace ArtB
noncomputable section
open MvPolynomial
open scoped Classical
variable {k A ι : Type} [Field k] [CommRing A] [Algebra k A]
variable {p : Ideal A} {w : ι → A}
def erase (k : Type) [Field k] (s : Set ι) : P ι k →ₐ[k] P ι k :=
  aeval fun i => if i ∈ s then 0 else X i
theorem erase_pow (s : Set ι) (m : ℕ) {F : P ι k} (hF : F ∈ V ι k^m) : erase k s F ∈ V ι k^m := by
  apply evalPower _ m hF
  intro i
  split
  · exact Ideal.zero_mem _
  · exact X_mem _
theorem approx_mul {x y : A} {m : ℕ} {F G : P ι k}
    (hF : x-aeval w F ∈ p^m) (hG : y-aeval w G ∈ p^m) : x*y-aeval w (F*G) ∈ p^m := by
  rw [map_mul,show x*y-aeval w F*aeval w G = (x-aeval w F)*y + aeval w F*(y-aeval w G) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hF) (Ideal.mul_mem_left _ _ hG)
def sat {k A ι : Type} [Field k] [CommRing A] [Algebra k A] {p : Ideal A} {w : ι → A}
    (h : Chart k p w) (hl : lifts k p w) (s : Set ι) : Ideal A := {
  zero_mem' := by
    intro m F hF
    rw [zero_sub,Ideal.neg_mem_iff] at hF
    exact erase_pow s m (faithful hl m hF)
  carrier := {x | ∀ m : ℕ, ∀ F : P ι k, x-aeval w F ∈ p^m → erase k s F ∈ V ι k^m}, add_mem' := by
    intro x y hx hy m F hF
    obtain ⟨G,hG⟩ := h.approx m x
    have he : y-aeval w (F-G) ∈ p^m := by
      rw [map_sub,show y-(aeval w F-aeval w G) = (x+y-aeval w F)-(x-aeval w G) by ring]
      exact Ideal.sub_mem _ hF hG
    have hz := hy m (F-G) he
    rw [map_sub] at hz
    simpa using Ideal.add_mem _ hz (hx m G hG)
  smul_mem' := by
    intro x y hy m F hF
    rw [smul_eq_mul] at hF
    obtain ⟨G,hG⟩ := h.approx m x
    obtain ⟨H,hH⟩ := h.approx m y
    have hd : aeval w (F-G*H) ∈ p^m := by
      rw [map_sub,show aeval w F-aeval w (G*H) = (x*y-aeval w (G*H))-(x*y-aeval w F) by ring]
      exact Ideal.sub_mem _ (approx_mul hG hH) hF
    have he := erase_pow s m (faithful hl m hd)
    rw [map_sub,map_mul] at he
    simpa using Ideal.add_mem _ he (Ideal.mul_mem_left _ (erase k s G) (hy m H hH)) }
variable (h : Chart k p w) (hl : lifts k p w) (s : Set ι)
theorem sat_test {x : A} {m : ℕ} {F G : P ι k}
    (hF : x-aeval w F ∈ p^m) (hG : x-aeval w G ∈ p^m)
    (he : erase k s G ∈ V ι k^m) (ht : lifts k p w) : erase k s F ∈ V ι k^m := by
  have hd : aeval w (F-G) ∈ p^m := by
    rw [map_sub,show aeval w F-aeval w G = (x-aeval w G)-(x-aeval w F) by ring]
    exact Ideal.sub_mem _ hG hF
  have hu := erase_pow s m (faithful ht m hd)
  rw [map_sub] at hu
  simpa using Ideal.add_mem _ hu he
theorem sat_prime : (sat h hl s).IsPrime := by
  constructor
  · intro ht
    have he : 1 ∈ sat h hl s := by rw [ht];simp
    have hu := he 1 1 (by simp)
    rw [map_one,pow_one] at hu
    exact (isPrime_idealOfVars ι k).one_notMem hu
  · intro x y hxy
    by_contra! he
    have hx := he.1
    have hy := he.2
    change ¬ ∀ m : ℕ, ∀ F : P ι k, x-aeval w F ∈ p^m → erase k s F ∈ V ι k^m at hx
    change ¬ ∀ m : ℕ, ∀ F : P ι k, y-aeval w F ∈ p^m → erase k s F ∈ V ι k^m at hy
    push Not at hx hy
    obtain ⟨m,F,hF,hf⟩ := hx
    obtain ⟨n,G,hG,hg⟩ := hy
    obtain ⟨U,hU⟩ := h.approx (m+n) x
    obtain ⟨W,hW⟩ := h.approx (m+n) y
    have hu : erase k s U ∉ V ι k ^ m := fun e => hf (sat_test s hF (Ideal.pow_le_pow_right (by omega) hU) e hl)
    have hw : erase k s W ∉ V ι k ^ n := fun e => hg (sat_test s hG (Ideal.pow_le_pow_right (by omega) hW) e hl)
    have ht := hxy (m+n) (U*W) (approx_mul hU hW)
    rw [map_mul] at ht
    exact ord_product m n hu hw ht
end
end ArtB

namespace ArtB
noncomputable section
open MvPolynomial
open scoped Classical
variable {k A ι : Type} [Field k] [CommRing A] [Algebra k A]
variable {p : Ideal A} {w : ι → A}
variable (h : Chart k p w) (hl : lifts k p w)
theorem sat_mono {s t : Set ι} (he : s ⊆ t) : sat h hl s ≤ sat h hl t := by
  intro x hx n F hF
  have ht : (erase k t).comp (erase k s) = erase k t := by
    ext i
    by_cases hi : i ∈ s
    · simp [erase,hi,he hi]
    · simp [erase,hi]
  rw [← ht,AlgHom.comp_apply]
  exact erase_pow _ _ (hx n F hF)
theorem sat_var (i : ι) (s : Set ι) : w i ∈ sat h hl s ↔ i ∈ s := by
  constructor
  · intro hw
    have he := hw 2 (X i) (by simp)
    by_contra hi
    simp only [erase,aeval_X,ite_eq_right hi] at he
    have ht := (mem_pow_idealOfVars_iff' _ _).mp he (Finsupp.single i 1) (by simp)
    simp at ht
  · intro hi n F hF
    exact sat_test s hF (G := X i) (by simp) (by simp [erase,hi]) hl
theorem sat_height (s : Finset ι) : (s.card : ℕ∞) ≤ (sat h hl (↑s : Set ι)).height := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ht : sat h hl ↑s < sat h hl ↑(insert i s) := by
      refine lt_of_le_not_ge (sat_mono h hl (by simp)) ?_
      intro he
      exact hi ((sat_var h hl i _).mp (he ((sat_var h hl i _).mpr (by simp))))
    have := sat_prime h hl (↑s : Set ι)
    have := sat_prime h hl (↑(insert i s) : Set ι)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact le_trans (add_le_add_left ih _) (Ideal.height_add_one_le_of_lt_of_isPrime ht)
include h hl in
theorem lower [Fintype ι] :
    (↑(Fintype.card ι : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim A := by
  have := sat_prime h hl (↑(Finset.univ : Finset ι) : Set ι)
  exact le_trans (WithBot.coe_le_coe.mpr (sat_height h hl Finset.univ))
    Ideal.height_le_ringKrullDim_of_isPrime
include h hl in
theorem separated [IsNoetherianRing A] {x : A} (hx : IsNilpotent x) :
    ∃ r ∈ p, r*x = x := by
  have hpr := sat_prime h hl (∅ : Set ι)
  have hx' : x ∈ sat h hl ∅ := by
    obtain ⟨n,hn⟩ := hx
    exact hpr.mem_of_pow_mem n (by rw [hn];exact Ideal.zero_mem _)
  have hx'' : x ∈ (⨅ n : ℕ, p^n • ⊤ : Submodule A A) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨F,hF⟩ := h.approx n x
    have he := hx' _ _ hF
    have ht : erase k (∅ : Set ι) = AlgHom.id k (P ι k) := by ext;simp [erase]
    rw [ht,AlgHom.id_apply] at he
    have hv : x ∈ p^n := by simpa using Ideal.add_mem _ hF (evalPower h.mem n he)
    simpa [smul_eq_mul] using Submodule.smul_mem_smul hv (show (1 : A) ∈ (⊤ : Submodule A A) by simp)
  obtain ⟨r,hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff p x).mp hx''
  exact ⟨r,r.property,hr⟩
end
end ArtB

namespace ArtB
noncomputable section
open MvPolynomial
open scoped Classical
variable {k A ι : Type} [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A]
variable {p : Ideal A} {w : ι → A}
theorem prime_min {q : Ideal A} (hp : p ≠ ⊤) (hq : q.IsPrime) (hqp : q ≤ p)
    (he : p ≤ q ⊔ p^2) : p ≤ q := by
  let f := Ideal.Quotient.mk q
  let J := p.map f
  have hj : J ≠ ⊤ := by
    intro ht
    have hv := congrArg (Ideal.comap f) ht
    unfold J at hv
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      show Ideal.comap (Ideal.Quotient.mk q) ⊥ = q from Ideal.mk_ker,sup_eq_left.mpr hqp,Ideal.comap_top] at hv
    exact hp hv
  have ht := Ideal.map_mono (f := f) he
  rw [Ideal.map_sup,Ideal.map_pow,show q.map f = ⊥ by
    apply bot_unique
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change f x ∈ (⊥ : Ideal (A ⧸ q))
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hx,bot_sup_eq,pow_two] at ht
  have hz : J ≤ J • (J : Submodule (A ⧸ q) (A ⧸ q)) := ht
  obtain ⟨r,hr,heq⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul J J
    (IsNoetherian.noetherian _) hz
  have hne : r ≠ 1 := fun h => hj (by rw [Ideal.eq_top_iff_one];exact h ▸ hr)
  intro x hx
  have h := heq (f x) (Ideal.mem_map_of_mem f hx)
  rw [smul_eq_mul,← sub_eq_zero,← sub_one_mul] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
theorem upper [Fintype ι] (h : Chart k p w) (hp : p.IsPrime) : p.height ≤ Fintype.card ι := by
  have hm : p ∈ (Ideal.span (Set.range w)).minimalPrimes := by
    refine ⟨⟨hp,Ideal.span_le.mpr ?_⟩,?_⟩
    · rintro _ ⟨i,rfl⟩;exact h.mem _
    · intro q hq hqp
      exact prime_min hp.ne_top hq.1 hqp (le_trans h.span (sup_le_sup_right hq.2 _))
  have ht := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := Finset.univ.image w)
    (p := p) (by simpa using hm)
  exact ht.trans (by exact_mod_cast Finset.card_image_le)
theorem global [Fintype ι] (h0 : ∃ (p : Ideal A) (w : ι → A), Chart k p w ∧ lifts k p w)
    (h : ∀ p : Ideal A, p.IsMaximal → ∃ w : ι → A, Chart k p w ∧ lifts k p w) :
    ringKrullDim A = (↑(Fintype.card ι : ℕ∞) : WithBot ℕ∞) ∧ ∀ x : A, IsNilpotent x → x = 0 := by
  obtain ⟨p,w,hp,hl⟩ := h0
  refine ⟨le_antisymm ?_ (lower hp hl),?_⟩
  · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro q hq
    obtain ⟨w,hw,_⟩ := h q hq
    exact WithBot.coe_le_coe.mpr (upper hw hq.isPrime)
  · intro x hx
    by_contra hn
    let I : Ideal A := {
      carrier := {a | a*x = 0}
      zero_mem' := zero_mul _, add_mem' := fun {u v} hu hv => by change (u+v)*x = 0;rw [add_mul,hu,hv,add_zero]
      smul_mem' := fun r u hu => by change (r*u)*x = 0;rw [mul_assoc,hu,mul_zero] }
    have he (a : A) : a ∈ I ↔ a*x=0 := Iff.rfl
    have ht : I ≠ ⊤ := fun e => hn (by simpa using (he 1).mp (by rw [e];simp))
    obtain ⟨q,hq,hle⟩ := Ideal.exists_le_maximal I ht
    obtain ⟨z,hz,ht⟩ := h q hq
    obtain ⟨r,hr,hx'⟩ := separated hz ht hx
    have hh := hle ((he (1-r)).mpr (by rw [sub_mul,one_mul,hx',sub_self]))
    apply hq.ne_top
    rw [Ideal.eq_top_iff_one]
    simpa using Ideal.add_mem q hh hr
end
end ArtB
