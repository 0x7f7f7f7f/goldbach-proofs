import Mathlib
open Finset
noncomputable section
namespace SesamePalette
open scoped Classical
lemma half (q : ℕ) (h : 0 < q) : 2 * (q-1)^q ≤ q^q := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp only [Nat.succ_sub_one]
  have grow (n : ℕ) : (a+n+1) * a^n ≤ (a+1)^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ _ (n+1),pow_succ a]
      apply le_trans _ (Nat.mul_le_mul_right (a+1) ih)
      rw [mul_assoc (a+n+1),mul_comm (a^n),← mul_assoc, mul_comm (a^n), ← mul_assoc]
      apply Nat.mul_le_mul_right
      nlinarith
  rw [pow_succ a]
  apply le_trans _ (grow a)
  rw [mul_comm (a^a),← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)
lemma drop (q m r : ℕ) (hp : 0 < q) (h : q*m ≤ r) :
    2^m * (q-1)^r ≤ q^r := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add,pow_mul,pow_mul,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (half q hp) m)
    (Nat.pow_le_pow_left (Nat.sub_le ..) t)
lemma miss_bound {A : Type} [Fintype A] {q m : ℕ} (D : Finset A)
    (f : A → Fin q) (hp : 0 < q) (hs : q*m ≤ D.card) :
    2^m * (univ.filter fun c : A → Fin q => ∀ a ∈ D, c a ≠ f a).card ≤
      Fintype.card (A → Fin q) := by
  let E := univ.filter fun c : A → Fin q => ∀ a ∈ D, c a ≠ f a
  let K (a : A) := (univ : Finset (Fin q)).erase (f a)
  have hK (a : A) : Fintype.card ↥(K a) = q-1 := by simp [K]
  let enc (a : A) := Fintype.equivFinOfCardEq (hK a)
  let left (c : E) (a : D) : Fin (q-1) :=
    enc a ⟨c.val a, mem_erase.mpr ⟨(mem_filter.mp c.property).2 a a.property,mem_univ _⟩⟩
  let right (c : E) (a : ↥Dᶜ) := c.val a.val
  have hinj : Function.Injective (fun c : E => (left c,right c)) := by
    intro c c' hh
    have he := Prod.mk.inj hh
    apply Subtype.ext
    funext i
    by_cases h : i ∈ D
    · have hl := congrFun he.1 ⟨i,h⟩
      exact congrArg Subtype.val ((enc i).injective hl)
    · exact congrFun he.2 ⟨i,mem_compl.mpr h⟩
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at h
  rw [Fintype.card_fun,Fintype.card_fin,← card_add_card_compl D,pow_add]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (drop q m _ hp hs)
theorem color {A E : Type} [Fintype A] {q m : ℕ}
    (events : Finset E) (D : E → Finset A) (f : E → A → Fin q)
    (hp : 0 < q) (hE : events.card < 2^m)
    (hs : ∀ e ∈ events, q*m ≤ (D e).card) :
    ∃ c : A → Fin q, ∀ e ∈ events, ∃ a ∈ D e, c a = f e a := by
  let B (e : E) := univ.filter fun c : A → Fin q => ∀ a ∈ D e, c a ≠ f e a
  let n := Fintype.card (A → Fin q)
  let _ : NeZero q := ⟨hp.ne'⟩
  have hn : 0 < n := Fintype.card_pos
  have hb : 2^m * (events.biUnion B).card < 2^m * n := calc
    _ ≤ 2^m * ∑ e ∈ events, (B e).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ events.card * n := by
      rw [mul_sum]
      simpa using sum_le_card_nsmul events (fun e => 2^m * (B e).card) n
        (fun e he => miss_bound (D e) (f e) hp (hs e he))
    _ < _ := Nat.mul_lt_mul_of_pos_right hE hn
  by_contra! h
  have eq : events.biUnion B = univ := eq_univ_iff_forall.mpr fun c => by
    obtain ⟨e,he,he'⟩ := h c
    exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,he'⟩⟩
  rw [eq,card_univ] at hb
  exact lt_irrefl _ hb
def number {A : Type} {d : ℕ} (S : Finset A) (h : S.card ≤ d) : ↥S ↪ Fin d :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe,Fintype.card_fin]; exact h)).some
def addr {A : Type} (d : ℕ) (hd : 0 < d) (S : Finset A) (a : A) : Fin d :=
  if h : S.card ≤ d ∧ a ∈ S then number S h.1 ⟨a,h.2⟩ else ⟨0,hd⟩
theorem addr_inj {A : Type} {d : ℕ} (hd : 0 < d) {S : Finset A} (hS : S.card ≤ d) :
    Set.InjOn (addr d hd S) ↑S := by
  intro i hi j hj h
  change i ∈ S at hi
  change j ∈ S at hj
  unfold addr at h
  rw [dite_eq_left ⟨hS,hi⟩,dite_eq_left ⟨hS,hj⟩] at h
  exact congrArg Subtype.val ((number S hS).injective h)
lemma halfCube {A : Type} (D : Finset A) (a : A) (ha : a ∈ D) :
    (D.powerset.filter fun U => a ∈ U).card ≥ 2^(D.card-1) := by
  rw [← card_erase_of_mem ha,← card_powerset]
  apply card_le_card_of_injOn (fun s => insert a s)
  · exact fun s hs => mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset ha ((mem_powerset.mp hs).trans (erase_subset ..))),mem_insert_self ..⟩
  · intro s hs t ht he
    have n1 : a ∉ s := fun h => notMem_erase _ _ (mem_powerset.mp hs h)
    have n2 : a ∉ t := fun h => notMem_erase _ _ (mem_powerset.mp ht h)
    simpa [erase_insert n1,erase_insert n2] using congrArg (fun U : Finset A => U.erase a) he
end SesamePalette
end
open SesamePalette
set_option maxHeartbeats 1800000 in
lemma sesame_coloring : ∀ q r : ℕ, 0 < q → 0 < r →
    let m := 20 * Nat.clog 2 (q*r + 1)
    let N := q * ((m+4)*r + r)
    ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ 2^N →
      ∃ color : Finset Y → Fin N, ∀ D : Finset Y, D.card = m →
        ∀ p ∈ D, ∀ i : Fin N, ∃ U ⊆ D, p ∈ U ∧ color U = i := by
  classical
  intro q r hq hr m N Y _ hy
  let a := Nat.clog 2 (q*r+1)
  have ha : 0 < a := Nat.clog_pos (by decide) (by have := Nat.mul_pos hq hr; omega)
  let A := 2^a
  have ha' : a < A := Nat.lt_two_pow_self
  have hm : m = 20*a := rfl
  have ht : 0 < N := by unfold N; positivity
  have hqr : q*r+1 ≤ A := Nat.le_pow_clog (by decide) _
  have h1 : m + 5 ≤ 25*A := by omega
  have h2 : N ≤ 25*A^2 := calc
    _ = (m+5)*(q*r) := by unfold N; ring
    _ ≤ 25*A*A := Nat.mul_le_mul h1 (by omega)
    _ = _ := by ring
  let K := N*(m+2)
  have hn : (Fintype.card Y)^m * Fintype.card Y * N < 2^K := by
    rw [← pow_succ]
    calc
      _ ≤ (2^N)^(m+1) * N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy _)
      _ < (2^N)^(m+1) * 2^N := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
      _ = _ := by rw [← pow_succ,← pow_mul]
  have hs : N*K ≤ 2^(m-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m),hm,mul_comm 20,pow_mul]
    calc
      _ ≤ 2*(25*A^2*(25*A^2*(25*A))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 (Nat.mul_le_mul h2 (by omega)))
      _ = A^5 * 31250 := by ring
      _ ≤ A^5 * A^15 := Nat.mul_le_mul_left _ (le_trans (by decide : 31250 ≤ 2^15)
        (Nat.pow_le_pow_left (by omega : 2 ≤ A) 15))
      _ = A^20 := (pow_add _ 5 15).symm
  let fam := (univ : Finset Y).powersetCard m
  let events := ((fam ×ˢ (univ : Finset Y)) ×ˢ (univ : Finset (Fin N))).filter (fun e => e.1.2 ∈ e.1.1)
  have hcard : events.card < 2^K := by
    apply lt_of_le_of_lt _ hn
    refine (card_filter_le ..).trans ?_
    simp only [fam,card_product,card_univ,Fintype.card_fin,card_powersetCard]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow ..))
  let sub := fun e : (Finset Y × Y) × Fin N => e.1.1.powerset.filter (fun U => e.1.2 ∈ U)
  let f := fun e : (Finset Y × Y) × Fin N => fun _ : Finset Y => e.2
  have size (e) (he : e ∈ events) : N*K ≤ (sub e).card := by
    obtain ⟨hh,hi⟩ := mem_filter.mp he
    have heq := (mem_powersetCard.mp (mem_product.mp (mem_product.mp hh).1).1).2
    apply hs.trans
    rw [← heq]
    exact halfCube _ _ hi
  obtain ⟨c,hc⟩ := color events sub f ht hcard size
  refine ⟨c,?_⟩
  intro D hd' i hi j
  have he : ((D,i),j) ∈ events := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hd'⟩,mem_univ _⟩,mem_univ _⟩,hi⟩
  obtain ⟨U,hU,hu⟩ := hc _ he
  exact ⟨U,mem_powerset.mp (mem_filter.mp hU).1,(mem_filter.mp hU).2,
    hu⟩


open Finset
noncomputable section
open scoped Classical

namespace SesameSparse
variable {P Y : Type} [DecidableEq P] [DecidableEq Y] {m N : ℕ}
def base (t : P → Y) (a : P → ℕ) (S : Finset P) :=
  S.filter fun p => ∀ x ∈ S, t x = t p → a p ≤ a x
lemma subs (t : P → Y) (a : P → ℕ) (S : Finset P) : base t a S ⊆ S := filter_subset _ _
lemma cover (t : P → Y) (a : P → ℕ) {S : Finset P} {p : P} (hp : p ∈ S) :
    ∃ x ∈ base t a S, t x = t p ∧ a x ≤ a p := by
  have hh : p ∈ S.filter (fun x => t x = t p) := mem_filter.mpr ⟨hp,rfl⟩
  obtain ⟨x,hx,h⟩ := exists_min_image _ a ⟨p,hh⟩
  obtain ⟨hs,he⟩ := mem_filter.mp hx
  exact ⟨x,mem_filter.mpr ⟨hs,fun y hy ey => h _ (mem_filter.mpr ⟨hy,ey.trans he⟩)⟩,he,h p hh⟩
lemma bim (t : P → Y) (a : P → ℕ) (S : Finset P) :
    (base t a S).image t = S.image t := by
  refine Subset.antisymm (image_subset_image (subs ..)) ?_
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨x,hx,e,_⟩ := cover t a hp
  exact mem_image.mpr ⟨x,hx,e⟩
lemma inj (t : P → Y) {a : P → ℕ} (ha : Function.Injective a) (S : Finset P) :
    Set.InjOn t (base t a S) := by
  intro x hx y hy e
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨hy,k⟩ := mem_filter.mp hy
  exact ha (le_antisymm (h _ hy e.symm) (k _ hx e))
lemma persist (t : P → Y) {a : P → ℕ} (ha : Function.Injective a) {S U : Finset P}
    (hu : U ⊆ S) (hs : base t a S ⊆ U) : base t a U = base t a S := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨y,hy,e,l⟩ := cover t a (hu hx)
    exact (ha (le_antisymm l (h _ (hs hy) e))) ▸ hy
  · intro x hx
    exact mem_filter.mpr ⟨hs hx,fun y hy => (mem_filter.mp hx).2 _ (hu hy)⟩
lemma distinct {t : P → Y} (a : P → ℕ) {S : Finset P} (h : Set.InjOn t S) :
    base t a S = S := by
  refine Subset.antisymm (subs ..) ?_
  intro x hx
  exact mem_filter.mpr ⟨hx,fun y hy e => le_of_eq (congrArg a (h hx hy e.symm))⟩
lemma take {t : P → Y} {S : Finset P} (hm : 0 < m) (h : m ≤ (S.image t).card)
    {p : P} (hp : p ∈ S) [Fintype P] :
    ∃ K ⊆ S, K.card = m ∧ p ∈ K ∧ Set.InjOn t K := by
  let a (x : P) := if x = p then 0 else (Fintype.equivFin P x).val + 1
  have hi : Function.Injective a := by
    intro x y hh
    by_cases e : x = p <;> by_cases f : y = p <;> simp [a,e,f] at hh ⊢
    exact (Fintype.equivFin P).injective (Fin.ext hh)
  have hh : p ∈ base t a S := by simp [base,hp,a]
  have hi' := inj t hi S
  rw [← bim t a S,card_image_iff.mpr hi'] at h
  obtain ⟨K,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hh) (by simpa) h
  exact ⟨K,h₂.trans (subs ..),h₃,singleton_subset_iff.mp h₁,hi'.mono h₂⟩
def rich (c : Finset Y → Fin N) (m : ℕ) :=
  ∀ D : Finset Y, D.card = m → ∀ p ∈ D, ∀ i : Fin N, ∃ U ⊆ D, p ∈ U ∧ c U = i
lemma code {c : Finset Y → Fin N} (hc : rich c m) {t : P → Y} {K : Finset P}
    (hk : K.card = m) (hi : Set.InjOn t K) {p : P} (hp : p ∈ K) (i : Fin N) :
    ∃ U ⊆ K, p ∈ U ∧ c (U.image t) = i := by
  obtain ⟨D,hd,he,hc'⟩ := hc _ ((card_image_iff.mpr hi).trans hk) _ (mem_image_of_mem t hp) i
  refine ⟨K.filter fun x => t x ∈ D,filter_subset ..,mem_filter.mpr ⟨hp,he⟩,?_⟩
  rw [← filter_image (p := fun x => x ∈ D),filter_mem_eq_inter,inter_eq_right.mpr hd,hc']

def number {A : Type} {d : ℕ} (S : Finset A) (h : S.card ≤ d) : ↥S ↪ Fin d :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe,Fintype.card_fin]; exact h)).some
def addr {A : Type} (d : ℕ) (hd : 0 < d) (S : Finset A) (a : A) : Fin d :=
  if h : S.card ≤ d ∧ a ∈ S then number S h.1 ⟨a,h.2⟩ else ⟨0,hd⟩
theorem addr_inj {A : Type} {d : ℕ} (hd : 0 < d) {S : Finset A} (hS : S.card ≤ d) :
    Set.InjOn (addr d hd S) ↑S := by
  intro i hi j hj h
  change i ∈ S at hi
  change j ∈ S at hj
  unfold addr at h
  rw [dite_eq_left ⟨hS,hi⟩,dite_eq_left ⟨hS,hj⟩] at h
  exact congrArg Subtype.val ((number S hS).injective h)

variable {F : Type} [DecidableEq F] {q d r : ℕ}
def passes (ok : F → P → Prop) (U : Finset P) (f : F) := ∀ p ∈ U, ok f p
def fitted (ok : F → P → Prop) (H : Finset F) (U : Finset P) :=
  H.filter (passes ok U)
lemma fit {ok : F → P → Prop} {H : Finset F} {U : Finset P} {f : F} :
    f ∈ fitted ok H U ↔ f ∈ H ∧ ∀ p ∈ U, ok f p := mem_filter
lemma fmono {ok : F → P → Prop} {H D : Finset F} {U S : Finset P} {f : F}
    (hd : D ⊆ H) (hu : U ⊆ S) (h : f ∈ fitted ok D S) : f ∈ fitted ok H U :=
  fit.mpr ⟨hd (fit.mp h).1,fun _ hp => (fit.mp h).2 _ (hu hp)⟩
def sig (ok : F → P → Prop) (h : 0 < N) (T : Finset F) (x : P) : Finset (Fin N) :=
  (T.filter fun f => ok f x).image (addr N h T)
lemma transfer {ok : F → P → Prop} {h : 0 < N} {T : Finset F} (ht : T.card ≤ N)
    {a b : P} (he : sig ok h T a = sig ok h T b) {f : F} (hf : f ∈ T)
    (ha : ok f a) : ok f b := by
  have mm : addr N h T f ∈ sig ok h T a := mem_image_of_mem _ (mem_filter.mpr ⟨hf,ha⟩)
  rw [he] at mm
  obtain ⟨g,hg,e⟩ := mem_image.mp mm
  exact (addr_inj h ht (mem_filter.mp hg).1 hf e) ▸ (mem_filter.mp hg).2
def read [Inhabited F] (D : Finset F) (i : Fin N) : F :=
  if h : 0 < N then Function.invFunOn (addr N h D) D i else default
lemma fetch [Inhabited F] {D : Finset F} (hc : D.card ≤ N) {f : F} (hf : f ∈ D) :
    ∃ i : Fin N, read D i = f := by
  have h : 0 < N := lt_of_lt_of_le (card_pos.mpr ⟨_,hf⟩) hc
  exact ⟨addr N h D f,by rw [read,dite_eq_left h]; exact (addr_inj h hc).leftInvOn_invFunOn hf⟩
def fallback [Inhabited F] (D : Finset F) (f : F) :=
  if f ∈ D then f else if h : D.Nonempty then h.choose else default
lemma fallback_in [Inhabited F] {D : Finset F} (h : D.Nonempty) (f : F) :
    fallback D f ∈ D := by
  unfold fallback
  split
  · assumption
  · exact h.choose_spec
lemma fallback_eq [Inhabited F] {D : Finset F} {f : F} (h : f ∈ D) : fallback D f = f :=
  ite_eq_left h
def can (L : Finset P → F) (K : Finset P) (f : F) := ∃ U ⊆ K, L U = f
def win (ok : F → P → Prop) (L : Finset P → F) (S : Finset P) (k : ℕ) :=
  ∃ K ⊆ S, K.card ≤ k ∧ ∃ w : Finset P → ℝ,
    ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
    ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if ok (L U) p then w U else 0
lemma once {ok : F → P → Prop} {L : Finset P → F} {S K : Finset P} {k : ℕ}
    {f : F} (h : K ⊆ S) (hk : K.card ≤ k) (hs : passes ok S f) (hc : can L K f) :
    win ok L S k := by
  obtain ⟨U,hu,rfl⟩ := hc
  have mm := mem_powerset.mpr hu
  refine ⟨K,h,hk,fun V => if V = U then 1 else 0,⟨?_,?_⟩,?_⟩
  · intro V hv; dsimp; split <;> norm_num
  · simp [mm]
  · intro p hp
    rw [sum_eq_single_of_mem U mm]
    · simp [hs p hp]; norm_num
    · intro V hv ne; simp [ne]


lemma majority {ok : F → P → Prop} {L : Finset P → F} {S K : Finset P} {k : ℕ}
    {D : Finset F} (h : K ⊆ S) (hk : K.card ≤ k) (hr : 0 < r) (he : 4*r ≤ D.card)
    (good : ∀ p ∈ S, (D.filter fun f => ¬ ok f p).card ≤ r)
    (hc : ∀ f ∈ D, can L K f) : win ok L S k := by
  unfold can at hc
  choose! R hR hL using hc
  have hin : Set.InjOn R D := fun x hx y hy eq =>
    (hL x hx).symm.trans ((congrArg L eq).trans (hL y hy))
  let w (U : Finset P) : ℝ := if U ∈ D.image R then (D.card : ℝ)⁻¹ else 0
  have ds : D.image R ⊆ K.powerset := by
    intro U hU
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hU
    exact mem_powerset.mpr (hR _ hf)
  have sum (g : Finset P → ℝ) :
      (∑ U ∈ K.powerset, g U * w U) = (∑ f ∈ D, g (R f)) * (D.card : ℝ)⁻¹ := by
    rw [← sum_subset ds (f := fun U => g U * w U) (by intro U _ hn; simp only [w,ite_eq_right hn,mul_zero]),sum_image hin,sum_mul]
    exact sum_congr rfl fun f hf => by simp only [w,ite_eq_left (mem_image_of_mem R hf)]
  have hd : (0:ℝ) < D.card := by exact_mod_cast (by omega : 0 < D.card)
  refine ⟨K,h,hk,w,⟨?_,?_⟩,?_⟩
  · intro U _
    unfold w
    split <;> positivity
  · simpa [hd.ne'] using sum (fun _ => 1)
  · intro p hp
    have eq := sum (fun U => if ok (L U) p then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at eq
    rw [eq,sum_congr rfl (show ∀ f ∈ D, (if ok (L (R f)) p then (1:ℝ) else 0) =
      if ok f p then 1 else 0 from fun f hf => by rw [hL _ hf]),sum_boole,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) hd).2
    exact_mod_cast (by
      have := card_filter_add_card_filter_not (s:=D) (fun f => ok f p)
      have := good p hp
      omega : 3 * D.card ≤ (D.filter fun f => ok f p).card * 4)
def several (ok : F → P → Prop) (H : Finset F) (r : ℕ) (p : P) :=
  r < (H.filter fun f => ok f p).card
lemma plenty {ok : F → P → Prop} {H T : Finset F} {S : Finset P} (ht : T ⊆ H)
    (big : ∀ p ∈ S, (H.filter fun f => ¬ ok f p).card ≤ r)
    (hc : T.card = (m+4)*r) (hs : S.card ≤ m) : 4*r ≤ (fitted ok T S).card := by
  let M := S.biUnion fun p => H.filter fun f => ¬ ok f p
  have hm : M.card ≤ m*r := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ _ big).trans
    exact Nat.mul_le_mul_right _ hs
  have sub : T ⊆ fitted ok T S ∪ M := by
    intro f hf
    by_cases g : ∀ p ∈ S, ok f p
    · exact mem_union_left _ (fit.mpr ⟨hf,g⟩)
    · push Not at g
      obtain ⟨p,hp,hg⟩ := g
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ht hf,hg⟩⟩)
  have := (card_le_card sub).trans (card_union_le ..)
  rw [add_mul] at hc
  omega


def box (ok : F → P → Prop) (a : P → ℕ) (H T : Finset F) (r : ℕ) (S : Finset P) :=
  T ∪ (base (fun _ : P => ()) a (S.filter fun p => ¬ several ok H r p)).biUnion
    (fun p => H.filter fun f => ok f p)
lemma fixbox {ok : F → P → Prop} {a : P → ℕ} (ha : Function.Injective a)
    {H T : Finset F} (ht : T.card ≤ d) (r : ℕ) {S : Finset P} (hs : S.Nonempty) :
    ∃ p ∈ S, (box ok a H T r S).card ≤ d+r ∧
      (∀ U ⊆ S, p ∈ U → box ok a H T r U = box ok a H T r S) ∧
      ((∀ x ∈ S, several ok H r x) ∨ fitted ok H S ⊆ box ok a H T r S) := by
  let R := fun U : Finset P => U.filter fun p => ¬ several ok H r p
  let t := fun _ : P => ()
  by_cases e : (R S).Nonempty
  · obtain ⟨x,hx⟩ := e
    obtain ⟨p,hp,_⟩ := cover t a hx
    have eq : base t a (R S) = {p} := by
      ext u
      exact ⟨fun hu => mem_singleton.mpr (inj t ha _ hu hp rfl),fun hu => (mem_singleton.mp hu).symm ▸ hp⟩
    have hp' := mem_filter.mp (subs _ _ _ hp)
    refine ⟨p,hp'.1,?_,?_,Or.inr ?_⟩
    · unfold box
      rw [eq, singleton_biUnion]
      exact (card_union_le ..).trans (Nat.add_le_add ht (not_lt.mp hp'.2))
    · intro U hU h
      have sub : base t a (R S) ⊆ R U := by
        rw [eq]; exact singleton_subset_iff.mpr (mem_filter.mpr ⟨h,hp'.2⟩)
      unfold box
      rw [persist t ha (filter_subset_filter _ hU) sub]
    · intro f hf
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr
        ⟨(fit.mp hf).1,(fit.mp hf).2 p hp'.1⟩⟩)
  · have big : ∀ p ∈ S, several ok H r p :=
      fun p hp => by_contra fun hn => e ⟨p,mem_filter.mpr ⟨hp,hn⟩⟩
    have eq (U) (hu : U ⊆ S) : box ok a H T r U = T := by
      have h : R U = ∅ := eq_empty_of_forall_notMem fun p hp =>
        (mem_filter.mp hp).2 (big p (hu (mem_filter.mp hp).1))
      unfold box
      unfold R at h
      rw [h]
      simp [base]
    obtain ⟨p,hp⟩ := hs
    exact ⟨p,hp,by rw [eq S Subset.rfl]; omega,
      fun U hu _ => (eq U hu).trans (eq S Subset.rfl).symm,Or.inl big⟩


def thin (ok : F → P → Prop) (H : Finset F) (r : ℕ) :=
  ∀ p, several ok H r p → (H.filter fun f => ¬ ok f p).card ≤ r
lemma thin_aux {H : Finset F} {ok : F → P → Prop} {x : P} {C : Finset F}
    (hs : C.card ≤ r) (h : several ok H r x)
    (e : (∀ f ∈ H, ok f x → f ∈ C) ∨ (∀ f ∈ H, ¬ ok f x → f ∈ C)) :
    (H.filter fun f => ¬ ok f x).card ≤ r := by
  rcases e with a|a
  · refine (not_lt.mpr ((card_le_card ?_).trans hs) h).elim
    intro f hf
    exact a f (mem_filter.mp hf).1 (mem_filter.mp hf).2
  · refine (card_le_card ?_).trans hs
    intro f hf
    exact a f (mem_filter.mp hf).1 (mem_filter.mp hf).2
def shortlist (H T : Finset F) (d : ℕ) :=
  T ⊆ H ∧ T.card ≤ d ∧ (T = H ∨ T.card = d)
def pool (ok : F → P → Prop) (W G : Finset F) (R : Finset P) :=
  if (fitted ok W R).Nonempty then fitted ok W R else fitted ok G R
lemma pool_ok {ok : F → P → Prop} {H T : Fin q → Finset F}
    (ht : ∀ i, shortlist (H i) (T i) ((m+4)*r)) (hr : 0 < r)
    (hh : ∀ i, thin ok (H i) r) {R : Finset P} (hc : R.card ≤ m)
    {W G : Finset F} (hw : W = univ.biUnion T) (hg : G = univ.biUnion H)
    (hwc : W.card ≤ N) (hqn : q*r ≤ N) :
    (pool ok W G R).card ≤ N := by
  unfold pool
  split
  · exact (card_filter_le ..).trans hwc
  next hn =>
    have b (i) : (fitted ok (H i) R).card ≤ r := by
      obtain ⟨sub,_,eq⟩ := ht i
      have none : ¬ (fitted ok (T i) R).Nonempty := by
        rintro ⟨f,hf⟩
        apply hn
        rw [hw]
        exact ⟨_,fmono (subset_biUnion_of_mem T (mem_univ i)) Subset.rfl hf⟩
      by_cases he : ∀ p ∈ R, several ok (H i) r p
      · rcases eq with e | e
        · rw [← e,not_nonempty_iff_eq_empty.mp none]; simp
        · have := plenty sub (fun p hp => hh i p (he p hp)) e hc
          rw [not_nonempty_iff_eq_empty.mp none,card_empty] at this
          omega
      · push Not at he
        obtain ⟨p,hp,hp'⟩ := he
        refine (card_le_card ?_).trans (not_lt.mp hp')
        intro f hf
        exact mem_filter.mpr ⟨(fit.mp hf).1,(fit.mp hf).2 _ hp⟩
    let J := fun i => fitted ok (H i) R
    have sub : fitted ok G R ⊆ univ.biUnion J := by
      intro f hf
      obtain ⟨g,hf'⟩ := fit.mp hf
      rw [hg] at g
      obtain ⟨i,hi,hh'⟩ := mem_biUnion.mp g
      exact mem_biUnion.mpr ⟨i,hi,fit.mpr ⟨hh',hf'⟩⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ _ (fun i _ => b i)).trans
    simpa using hqn


variable [Inhabited F]
def extra (ok : F → P → Prop) (h : 0 < N) (c : Finset (Finset (Fin N)) → Fin N)
    (B : Finset F) (U : Finset P) :=
  fallback (fitted ok B U) (read B (c (U.image (sig ok h B))))
lemma short [Fintype P] {ok : F → P → Prop} {h : 0 < N}
    {c : Finset (Finset (Fin N)) → Fin N} (hc : rich c m) (hm : 0 < m)
    {B : Finset F} {S : Finset P} (hB : B.card ≤ N) (hs : S.Nonempty)
    (hn : (fitted ok B S).Nonempty) :
    ∃ U ⊆ S, U.Nonempty ∧ U.card ≤ m ∧ extra ok h c B U ∈ fitted ok B S := by
  let t := sig ok h B
  obtain ⟨f,hf⟩ := hn
  obtain ⟨p,hp⟩ := hs
  by_cases e : m ≤ (S.image t).card
  · obtain ⟨K,hk,kc,pk,ki⟩ := take hm e hp
    obtain ⟨i,hi⟩ := fetch hB (fit.mp hf).1
    obtain ⟨U,hu,pu,he⟩ := code hc kc ki pk i
    refine ⟨U,hu.trans hk,⟨p,pu⟩,(card_le_card hu).trans kc.le,?_⟩
    unfold extra
    rw [he,hi,fallback_eq (fmono Subset.rfl (hu.trans hk) hf)]
    exact hf
  · let a := fun x => (Fintype.equivFin P x).val
    have ha : Function.Injective a := Fin.val_injective.comp (Fintype.equivFin P).injective
    let U := base t a S
    have hu : U ⊆ S := subs ..
    obtain ⟨x,hx,_⟩ := cover t a hp
    have eq : U.card = (S.image t).card := (card_image_iff.mpr (inj t ha S)).symm.trans (congrArg card (bim t a S))
    refine ⟨U,hu,⟨x,hx⟩,by omega,?_⟩
    have he : extra ok h c B U ∈ fitted ok B U := fallback_in ⟨_,fmono Subset.rfl hu hf⟩ _
    refine fit.mpr ⟨(fit.mp he).1,?_⟩
    intro y hy
    obtain ⟨u,h₁,h₂,_⟩ := cover t a hy
    exact transfer hB h₂ (fit.mp he).1 ((fit.mp he).2 _ h₁)
lemma little [Fintype P] {ok : F → P → Prop} {h : 0 < N}
    {c : Finset (Finset (Fin N)) → Fin N} (hc : rich c m) (hm : 0 < m)
    {S : Finset P} {W G : Finset F} {a : P → ℕ} (ha : Function.Injective a)
    (hw : W.card ≤ N) (wg : W ⊆ G) (hn : (fitted ok G S).Nonempty)
    {L : Finset P → F} (hl : ∀ U, (fitted ok G U).Nonempty → L U ∈ fitted ok G U)
    (small : (S.image (sig ok h W)).card < m)
    (hb : ∀ R : Finset P, R.card ≤ m → (pool ok W G R).card ≤ N)
    (dup : ∀ U, let R := base (sig ok h W) a U
      R ≠ U → L U = fallback (fitted ok G U)
        (extra ok h c (pool ok W G R) (U \ R))) :
    win ok L S (2*m) := by
  let t := sig ok h W
  let R := base t a S
  have rs : R ⊆ S := subs ..
  have rcard : R.card ≤ m := ((card_image_iff.mpr (inj t ha S)).symm.trans (congrArg card (bim t a S))).le.trans small.le
  by_cases e : S ⊆ R
  · exact once Subset.rfl (by have := card_le_card e; omega : S.card ≤ 2*m) (fit.mp (hl S hn)).2
      ⟨S,Subset.rfl,rfl⟩
  let B := pool ok W G R
  have bg : B ⊆ fitted ok G R := by
    unfold B pool
    split
    · exact fun f hf => fmono wg Subset.rfl hf
    · exact Subset.rfl
  have bn : (fitted ok B (S \ R)).Nonempty := by
    unfold B pool
    split
    next hw' =>
      obtain ⟨f,hf⟩ := hw'
      refine ⟨f,fit.mpr ⟨hf,?_⟩⟩
      intro p hp
      obtain ⟨u,hu,he,_⟩ := cover t a (mem_sdiff.mp hp).1
      exact transfer hw he (fit.mp hf).1 ((fit.mp hf).2 _ hu)
    next =>
      obtain ⟨f,hf⟩ := hn
      exact ⟨f,fit.mpr ⟨fmono Subset.rfl rs hf,fun _ hp => (fit.mp hf).2 _ (mem_sdiff.mp hp).1⟩⟩
  obtain ⟨U,hu,ne,uc,hf⟩ := short (h:=h) hc hm (hb R rcard) (sdiff_nonempty.mpr e) bn
  let Z := R ∪ U
  have zs : Z ⊆ S := union_subset rs (hu.trans sdiff_subset)
  have rc : base t a Z = R := persist _ ha zs subset_union_left
  have eq : Z \ R = U := by
    ext x
    simp only [Z,mem_sdiff,mem_union]
    exact ⟨fun hh => hh.1.resolve_left hh.2,fun hx => ⟨Or.inr hx,(mem_sdiff.mp (hu hx)).2⟩⟩
  have nz : R ≠ Z := by intro E; rw [E,sdiff_self] at eq; exact ne.ne_empty eq.symm
  let f := extra ok h c B U
  have fR : f ∈ fitted ok G R := bg (fit.mp hf).1
  have fs : f ∈ fitted ok G S := by
    refine fit.mpr ⟨(fit.mp fR).1,?_⟩
    intro p hp
    by_cases pR : p ∈ R
    · exact (fit.mp fR).2 _ pR
    · exact (fit.mp hf).2 _ (mem_sdiff.mpr ⟨hp,pR⟩)
  refine once zs (by unfold Z; have := card_union_le R U; omega) (fit.mp fs).2 ⟨Z,Subset.rfl,?_⟩
  have E := dup Z
  dsimp only at E
  rw [rc] at E
  rw [E nz,eq]
  exact fallback_eq (fmono Subset.rfl zs fs)


def largeRead (ok : F → P → Prop) (a : P → ℕ) (H T : Fin q → Finset F) (r : ℕ)
    (e : Fin N ≃ Fin q × Fin (d+r)) (v : Fin N) (U : Finset P) :=
  read (box ok a (H (e v).1) (T (e v).1) r U) (e v).2
lemma large [Fintype P] {ok : F → P → Prop} {h : 0 < N}
    {c : Finset (Finset (Fin N)) → Fin N} (hc : rich c m) (hm : 0 < m)
    {S : Finset P} {G W : Finset F} {a : P → ℕ} (ha : Function.Injective a)
    {H T : Fin q → Finset F} (i : Fin q) (hi : H i ⊆ G) (hr : 0 < r)
    (ht : shortlist (H i) (T i) ((m+4)*r)) (thinH : thin ok (H i) r)
    (hn : (fitted ok (H i) S).Nonempty)
    {L : Finset P → F} (big : m ≤ (S.image (sig ok h W)).card)
    {e : Fin N ≃ Fin q × Fin ((m+4)*r+r)}
    (rule : ∀ U : Finset P, Set.InjOn (sig ok h W) U →
      L U = fallback (fitted ok G U)
        (largeRead ok a H T r e (c (U.image (sig ok h W))) U)) :
    win ok L S (2*m) := by
  have sn : S.Nonempty := card_pos.mp ((hm.trans_le big).trans_le card_image_le)
  obtain ⟨p,hp,bd,pr,cases'⟩ := fixbox (ok:=ok) (H:=H i) ha ht.2.1 r sn
  obtain ⟨K,ks,kc,kp,ki⟩ := take hm big hp
  have avail (f) (hf : f ∈ box ok a (H i) (T i) r S) (hg : f ∈ fitted ok G K) :
      can L K f := by
    obtain ⟨j,hj⟩ := fetch bd hf
    obtain ⟨U,uk,up,cu⟩ := code hc kc ki kp (e.symm (i,j))
    refine ⟨U,uk,?_⟩
    rw [rule U (ki.mono uk),cu]
    unfold largeRead
    rw [e.apply_symm_apply,pr _ (uk.trans ks) up,hj]
    exact fallback_eq (fmono Subset.rfl uk hg)
  obtain ⟨f,hf⟩ := hn
  have done (hb : f ∈ box ok a (H i) (T i) r S) :=
    once ks (by omega : K.card ≤ 2*m) (fit.mp hf).2 (avail f hb (fmono hi ks hf))
  rcases cases' with high|low
  · obtain ⟨sub,_,eq⟩ := ht
    rcases eq with eT|eT
    · exact done (mem_union_left _ (eT.symm ▸ (fit.mp hf).1 : f ∈ T i))
    have bad (x) (hx : x ∈ S) := thinH x (high x hx)
    have many := plenty sub (fun x hx => bad x (ks hx)) eT kc.le
    refine majority ks (by omega) hr many ?_ ?_
    · intro x hx
      refine (card_le_card (filter_subset_filter _ ?_)).trans (bad x hx)
      exact fun g hg => sub (fit.mp hg).1
    · intro g hg
      exact avail g (mem_union_left _ (fit.mp hg).1) (fmono (sub.trans hi) Subset.rfl hg)
  · exact done (low hf)


lemma solve [Fintype P] {ok : F → P → Prop} (h : 0 < N)
    {c : Finset (Finset (Fin N)) → Fin N} (hc : rich c m) (hm : 0 < m)
    (H : Fin q → Finset F) (hr : 0 < r) (hh : ∀ i, thin ok (H i) r)
    (hn : N = q * ((m+4)*r+r)) :
    let G := univ.biUnion H
    ∃ L : Finset P → F, (∀ U, (fitted ok G U).Nonempty → L U ∈ fitted ok G U) ∧
      ∀ S, (fitted ok G S).Nonempty → win ok L S (2*m) := by
  intro G
  let d := (m+4)*r
  have ex (i : Fin q) : ∃ T, shortlist (H i) T d := by
    by_cases l : (H i).card ≤ d
    · exact ⟨H i,Subset.rfl,l,Or.inl rfl⟩
    obtain ⟨t,s,e⟩ := exists_subset_card_eq (le_of_not_ge l)
    exact ⟨t,s,e.le,Or.inr e⟩
  choose T ht using ex
  let W := univ.biUnion T
  have wg : W ⊆ G := by
    intro f hf
    obtain ⟨i,hi,hf⟩ := mem_biUnion.mp hf
    exact mem_biUnion.mpr ⟨i,hi,(ht i).1 hf⟩
  have h1 : q*d + q*r = N := by rw [hn, mul_add q]
  have hw : W.card ≤ N := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ _ (fun i _ => (ht i).2.1)).trans
    simpa using (show q*d ≤ N by omega)
  let a := fun x => (Fintype.equivFin P x).val
  have ha : Function.Injective a := Fin.val_injective.comp (Fintype.equivFin P).injective
  let e : Fin N ≃ Fin q × Fin (d+r) := Fintype.equivOfCardEq (by simp [d,hn])
  let t := sig ok h W
  let L (U : Finset P) :=
    let R := base t a U
    fallback (fitted ok G U) (if R = U then largeRead ok a H T r e (c (U.image t)) U
      else extra ok h c (pool ok W G R) (U \ R))
  have hl : ∀ U, (fitted ok G U).Nonempty → L U ∈ fitted ok G U := fun U hu => fallback_in hu _
  refine ⟨L,hl,?_⟩
  intro S hs
  by_cases b : m ≤ (S.image t).card
  · obtain ⟨f,hf⟩ := hs
    obtain ⟨g,pf⟩ := fit.mp hf
    obtain ⟨i,hi,hf'⟩ := mem_biUnion.mp g
    refine large hc hm ha i (subset_biUnion_of_mem H hi) hr (ht i) (hh i) ⟨f,fit.mpr ⟨hf',pf⟩⟩
      b (e := e) ?_
    intro U hu
    simp only [L,t,G,distinct a hu,ite_true]
  · refine little hc hm ha hw wg hs hl (lt_of_not_ge b) ?_ ?_
    · intro R hR
      exact pool_ok ht hr hh hR rfl rfl hw (by omega)
    · intro U R ne
      unfold R at ne
      simp only [L,t,ite_eq_right ne,R]

end SesameSparse
end
open SesameSparse
set_option maxHeartbeats 2400000 in

theorem Conjectures.SampleCompression.MarkedSparseVotes : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  let sparse {X : Type} (G : Set (X → Bool)) (x : X) (r : ℕ) : Prop :=
    ∃ b : Bool, {f | f ∈ G ∧ f x = b}.ncard ≤ r
  let budget {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool)
      (S : Finset (X × Bool)) (k : ℕ) : Prop :=
    ∃ K ⊆ S, K.card ≤ k ∧ ∃ w : Finset (X × Bool) → ℝ,
      ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
      ∀ p ∈ S, (∃ h ∈ G, fits h K ∧ h p.1 ≠ p.2) →
        (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  exact ∀ (X : Type) [Finite X] (q r t : ℕ) (H : Fin q → Set (X → Bool)) (B : Set X),
    let G := ⋃ i, H i
    0 < q → 0 < r → (∀ i, ∀ x ∉ B, sparse (H i) x r) →
    (∀ S, real X G S →
      let D := S.filter fun p => p.1 ∈ B
      ∃ T ⊆ D, T.card ≤ t ∧ ∀ f ∈ G, fits f T → fits f D) →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → budget G L S (t + 40 * Nat.clog 2 (q*r + 1))) := by
  classical
  intro real fits consistent sparse budget X _ q r t H B G hq hr hs hb
  let := Fintype.ofFinite X
  let A := fun i => (H i).toFinset
  let ok := fun (f : X → Bool) (p : X × Bool) => p.1 ∉ B → f p.1 = p.2
  have th (i) : thin ok (A i) r := by
    rintro ⟨x,b⟩ h
    by_cases xb : x ∈ B
    · simp [ok,xb]
    obtain ⟨d,hd⟩ := hs i x xb
    have sm : ((A i).filter fun f => f x = d).card ≤ r := by
      rw [← Set.ncard_coe_finset,coe_filter]
      simpa [A] using hd
    apply thin_aux sm h
    by_cases e : b = d
    · exact Or.inl fun f hf hh => mem_filter.mpr ⟨hf,Eq.trans (hh xb) e⟩
    · right
      intro f hf hne
      refine mem_filter.mpr ⟨hf,?_⟩
      have ne : f x ≠ b := fun he => hne (fun _ => he)
      generalize f x = y at *
      cases y <;> cases b <;> cases d <;> simp_all
  let m := 20 * Nat.clog 2 (q*r+1)
  let N := q * ((m+4)*r+r)
  have hm : 0 < m := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by have := Nat.mul_pos hq hr; omega))
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨c,hc⟩ := sesame_coloring q r hq hr (Finset (Fin N)) (by simp [N,m])
  obtain ⟨L,hl,hw⟩ := SesameSparse.solve hn (c:=c) (m:=m) hc hm A hr th rfl
  have mem (f) : f ∈ univ.biUnion A ↔ f ∈ ⋃ i, H i := by simp [A]
  have okS (S : Finset (X × Bool)) (hs' : ∃ f ∈ ⋃ i, H i, ∀ x b, (x,b) ∈ S → f x = b) :
      (fitted ok (univ.biUnion A) S).Nonempty := by
    obtain ⟨f,hf,h⟩ := hs'
    exact ⟨f,fit.mpr ⟨(mem f).mpr hf,fun p hp _ => h p.1 p.2 hp⟩⟩
  let L' := fun U => fallback (fitted (fun (f : X → Bool) (p : X × Bool) => f p.1 = p.2)
      (univ.biUnion A) U) (L U)
  refine ⟨L',?_,?_⟩
  · intro U hu
    obtain ⟨f,hf,h⟩ := hu
    have hf' : L' U ∈ fitted (fun (f : X → Bool) (p : X × Bool) => f p.1 = p.2)
        (univ.biUnion A) U :=
      fallback_in ⟨f,fit.mpr ⟨(mem _).mpr hf,fun p hp => h p.1 p.2 hp⟩⟩ _
    exact ⟨(mem _).mp (fit.mp hf').1,fun x b h => (fit.mp hf').2 (x,b) h⟩
  · intro S h
    obtain ⟨T,ht,ct,bad⟩ := hb S h
    let R := S.filter fun p => p.1 ∉ B
    have rs : R ⊆ S := filter_subset .. 
    obtain ⟨f,hf,h'⟩ := h
    have aux (U) (u : U ⊆ R) : real X G U := ⟨f,hf,fun x b hx => h' x b (rs (u hx))⟩
    obtain ⟨K,ks,kc,w,ww,b⟩ := hw R (okS R (aux R Subset.rfl))
    have eq (U) (u : U ⊆ R) : L' U = L U := by
      have hx := fit.mp (hl _ (okS U (aux U u)))
      exact fallback_eq (fit.mpr ⟨hx.1,fun p hp => hx.2 p hp (mem_filter.mp (u hp)).2⟩)
    let Z := T ∪ K
    have sz : K.powerset ⊆ Z.powerset := powerset_mono.mpr subset_union_right
    have zc : Z.card ≤ t + 40 * Nat.clog 2 (q*r+1) := by
      unfold Z; unfold m at kc
      have := card_union_le T K
      omega
    let w' := fun U => if U ∈ K.powerset then w U else 0
    have we (U) (u : U ∈ K.powerset) : w' U = w U := ite_eq_left u
    refine ⟨Z,union_subset (ht.trans (filter_subset ..)) (ks.trans rs),zc,w',⟨?_,?_⟩,?_⟩
    · intro U _
      unfold w'
      split
      next u => exact ww.1 U u
      · exact le_rfl
    · rw [← sum_subset sz (f:=w') (fun U _ hn => ite_eq_right hn),sum_congr rfl we,ww.2]
    · intro p hp hh
      have pn : p.1 ∉ B := by
        intro pb
        obtain ⟨g,hg,hgz,ne⟩ := hh
        exact ne (bad g hg (fun x b u => hgz x b (mem_union_left _ u)) p.1 p.2 (mem_filter.mpr ⟨hp,pb⟩))
      apply (b p (mem_filter.mpr ⟨hp,pn⟩)).trans
      apply le_of_eq
      rw [← sum_subset sz (f:=fun U => if L' U p.1 = p.2 then w' U else 0)
        (by intro U _ hn; simp only [w',ite_eq_right hn,ite_self])]
      apply sum_congr rfl
      intro U u
      rw [eq _ ((mem_powerset.mp u).trans ks),we _ u]
      by_cases e : L U p.1 = p.2 <;> simp [ok,pn,e]
