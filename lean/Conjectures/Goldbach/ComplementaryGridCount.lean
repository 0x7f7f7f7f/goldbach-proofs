import Mathlib

open Finset MvPolynomial
noncomputable section
namespace ReciprocalSelection

variable {V R : Type} [CommRing R]

def scale (w : V → R) (a : V →₀ ℕ) : R := a.prod fun i k => w i ^ k

@[simp] theorem scale_zero (w : V → R) : scale w 0 = 1 := Finsupp.prod_zero_index

@[simp] theorem scale_single (w : V → R) (i : V) (k : ℕ) :
    scale w (Finsupp.single i k) = w i ^ k :=
  Finsupp.prod_single_index (by simp)

theorem scale_add (w : V → R) (a b : V →₀ ℕ) :
    scale w (a+b) = scale w a * scale w b :=
  Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _)

def Dual (w : V → R) (d : V →₀ ℕ) (f g : MvPolynomial V R) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a b : I → V →₀ ℕ) (c : I → R),
    (∀ i, a i + b i = d) ∧
    f = ∑ i, monomial (a i) (c i) ∧
    g = ∑ i, monomial (b i) (scale w (b i) * c i)

variable {w : V → R} {d e : V →₀ ℕ} {f g p q : MvPolynomial V R}

theorem Dual.one (w : V → R) : Dual w 0 1 1 := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩ <;>
    simp [monomial_zero']

theorem Dual.mul (h : Dual w d f g) (k : Dual w e p q) :
    Dual w (d+e) (f*p) (g*q) := by
  obtain ⟨I, iI, a, b, c, hab, rfl, rfl⟩ := h
  obtain ⟨J, iJ, u, v, z, huv, rfl, rfl⟩ := k
  refine ⟨I × J, inferInstance, fun t => a t.1 + u t.2,
    fun t => b t.1 + v t.2, fun t => c t.1 * z t.2, ?_, ?_, ?_⟩
  · intro t
    rw [add_add_add_comm, hab, huv]
  · rw [sum_mul, Fintype.sum_prod_type]
    simp only [mul_sum, monomial_mul_monomial]
  · rw [sum_mul, Fintype.sum_prod_type]
    simp only [mul_sum, monomial_mul_monomial, scale_add]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mul_mul_mul_comm]

theorem Dual.coeff (h : Dual w d f g) {a b : V →₀ ℕ} (hab : a+b = d) :
    g.coeff b = scale w b * f.coeff a := by
  classical
  obtain ⟨I, iI, u, v, c, huv, rfl, rfl⟩ := h
  rw [coeff_sum, coeff_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_monomial, coeff_monomial]
  have heq : v i = b ↔ u i = a := by
    constructor
    · intro hv
      exact add_right_cancel (show u i + b = a + b by rw [← hv, huv, hv, hab])
    · intro hu
      exact add_left_cancel (show a + v i = a + b by rw [← hu, huv, hu, hab])
  by_cases hi : v i = b
  · rw [ite_eq_left hi, ite_eq_left (heq.mp hi), hi]
  · rw [ite_eq_right hi, ite_eq_right (mt heq.mpr hi), mul_zero]

theorem Dual.coeff_mul_eq [DecidableEq V] (h : Dual w d f g) :
    (f*g).coeff d = ∑ t ∈ antidiagonal d, scale w t.2 * (f.coeff t.1)^2 := by
  rw [coeff_mul]
  apply sum_congr rfl
  intro t ht
  rw [h.coeff (mem_antidiagonal.mp ht)]
  ring

theorem Dual.coeff_pos [LinearOrder R] [IsStrictOrderedRing R]
    (h : Dual w d f g) (hw : ∀ i, 0 < w i) (hf : f ≠ 0) :
    0 < (f*g).coeff d := by
  classical
  have hpos (a : V →₀ ℕ) : 0 < scale w a := by
    unfold scale Finsupp.prod
    exact prod_pos fun i _ => pow_pos (hw i) _
  rw [h.coeff_mul_eq]
  refine sum_pos' (fun t _ => mul_nonneg (hpos _).le (sq_nonneg _)) ?_
  obtain ⟨m, hm⟩ := support_nonempty.mpr hf
  have hm' := mem_support_iff.mp hm
  obtain ⟨I, iI, u, v, c, huv, hf', _⟩ := h
  have hex : ∃ i, u i = m := by
    by_contra! hnone
    apply hm'
    rw [hf', coeff_sum]
    exact sum_eq_zero fun i _ => by rw [coeff_monomial, ite_eq_right (hnone i)]
  obtain ⟨i, rfl⟩ := hex
  exact ⟨(u i, v i), mem_antidiagonal.mpr (huv i), mul_pos (hpos _) (sq_pos_of_ne_zero hm')⟩

structure Top (n : ℕ) (p f : MvPolynomial V R) : Prop where
  left : p.totalDegree ≤ n
  right : f.totalDegree ≤ n
  same : ∀ a : V →₀ ℕ, Finsupp.degree a = n → p.coeff a = f.coeff a

variable {m n : ℕ}

theorem Top.one : Top 0 (1 : MvPolynomial V R) 1 :=
  ⟨by simp, by simp, fun _ _ => rfl⟩

theorem Top.mul (h : Top m p f) (k : Top n q g) : Top (m+n) (p*q) (f*g) := by
  classical
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.left k.left),
    (totalDegree_mul _ _).trans (Nat.add_le_add h.right k.right), ?_⟩
  intro a ha
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro t ht
  have ht' : Finsupp.degree t.1 + Finsupp.degree t.2 = m+n := by
    rw [← map_add, mem_antidiagonal.mp ht, ha]
  have zero {x : V →₀ ℕ} {r : MvPolynomial V R} {b : ℕ}
      (hr : r.totalDegree ≤ b) (hx : b < Finsupp.degree x) : r.coeff x = 0 :=
    coeff_eq_zero_of_totalDegree_lt (by rw [← Finsupp.degree_apply]; exact hr.trans_lt hx)
  rcases lt_trichotomy (Finsupp.degree t.1) m with hl | he | hg
  · have hh : n < Finsupp.degree t.2 := by omega
    rw [zero k.left hh, zero k.right hh, mul_zero, mul_zero]
  · rw [h.same _ he, k.same _ (by omega)]
  · rw [zero h.left hg, zero h.right hg, zero_mul, zero_mul]

theorem Top.of_lower {r : MvPolynomial V R} (hf : f.totalDegree ≤ n)
    (hr : r.totalDegree < n) : Top n (f+r) f := by
  refine ⟨(totalDegree_add _ _).trans (max_le hf hr.le), hf, ?_⟩
  intro a ha
  change f.coeff a + r.coeff a = f.coeff a
  rw [coeff_eq_zero_of_totalDegree_lt (f := r) (d := a)
    (by rw [← Finsupp.degree_apply, ha]; exact hr), add_zero]

def Certificate (w : V → R) (d : V →₀ ℕ) (p : MvPolynomial V R) : Prop :=
  ∃ f g, Dual w d f g ∧ f ≠ 0 ∧ Top (Finsupp.degree d) p (f*g)

theorem Certificate.one [Nontrivial R] (w : V → R) : Certificate w 0 1 := by
  refine ⟨1, 1, Dual.one w, one_ne_zero, ?_⟩
  simpa only [map_zero, one_mul] using (Top.one (V := V) (R := R))

theorem Certificate.mul [IsDomain R] (h : Certificate w d p)
    (k : Certificate w e q) : Certificate w (d+e) (p*q) := by
  obtain ⟨a, b, hab, ha, hp⟩ := h
  obtain ⟨u, v, huv, hu, hq⟩ := k
  exact ⟨a*u, b*v, hab.mul huv, mul_ne_zero ha hu, by
    rw [map_add, mul_mul_mul_comm]; exact hp.mul hq⟩

theorem Certificate.prod [IsDomain R] {E : Type} (s : Finset E)
    (r : E → MvPolynomial V R) (cost : E → V →₀ ℕ)
    (h : ∀ i ∈ s, Certificate w (cost i) (r i)) :
    Certificate w (∑ i ∈ s, cost i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Certificate.one w)
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Certificate.coeff_pos [LinearOrder R] [IsStrictOrderedRing R]
    (h : Certificate w d p) (hw : ∀ i, 0 < w i) : 0 < p.coeff d := by
  obtain ⟨a, b, hab, ha, hp⟩ := h
  rw [hp.same _ rfl]
  exact hab.coeff_pos hw ha

theorem select_of_coeff [Finite V] [IsDomain R] (hd : p.totalDegree ≤ Finsupp.degree d)
    (hp : p.coeff d ≠ 0) (S : V → Finset R) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → R, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  have hl : Finsupp.degree d ≤ p.totalDegree := by
    exact le_totalDegree (mem_support_iff.mpr hp)
  exact combinatorial_nullstellensatz_exists_eval_ne_zero p d hp (le_antisymm hd hl) S hs

theorem Certificate.select [Finite V] [LinearOrder R] [IsStrictOrderedRing R]
    (h : Certificate w d p) (hw : ∀ i, 0 < w i)
    (S : V → Finset R) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → R, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  have hp := (h.coeff_pos hw).ne'
  obtain ⟨_, _, _, _, ht⟩ := h
  exact select_of_coeff ht.left hp S hs

end ReciprocalSelection
end

open Finset MvPolynomial
noncomputable section
namespace ProjectionRank

variable {V I F Y : Type} [Fintype V] [Fintype I] [Field F]

def outputs (S : V → Finset F) (A : (V → F) → Prop) (f : (V → F) → Y) : Finset Y := by
  classical
  exact (univ.filter fun x : ∀ i, S i => A (fun i => (x i:F))).image fun x =>
    f (fun i => (x i:F))

omit [Field F] in
theorem inside {S : V → Finset F} {A : (V → F) → Prop} (f : (V → F) → Y)
    {x : V → F} (hx : ∀ i, x i ∈ S i) (ha : A x) : f x ∈ outputs S A f := by
  classical
  exact mem_image.mpr ⟨fun i => ⟨x i,hx i⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

end ProjectionRank
end

open Finset MvPolynomial ReciprocalSelection
noncomputable section
namespace ReciprocalRank

variable {V R : Type} [CommRing R] {e d : V →₀ ℕ} {f p : MvPolynomial V R}
  {w : V → R} {n : ℕ}

theorem complete (w : V → R) (hf : f.totalDegree ≤ n)
    (hn : ∃ a ∈ f.support, Finsupp.degree a = n)
    (hb : ∀ a ∈ f.support, Finsupp.degree a = n → a ≤ e) :
    ∃ g, Certificate w e (f*g) := by
  classical
  let u := homogeneousComponent n f
  have hu (a : V →₀ ℕ) : a ∈ u.support ↔ a ∈ f.support ∧ Finsupp.degree a = n := by
    simp only [u,support_homogeneousComponent,mem_filter]
  obtain ⟨a,ha,he⟩ := hn
  have hne : u ≠ 0 := by
    intro hz
    have := (hu a).mpr ⟨ha,he⟩
    simp [hz] at this
  have hn' : n ≤ Finsupp.degree e := he ▸ Finsupp.degree_mono (hb a ha he)
  let b := fun i : u.support => e - i.val
  let g := ∑ i : u.support, monomial (b i) (scale w (b i) * u.coeff i.val)
  have hbe (i : u.support) : i.val + b i = e := by
    obtain ⟨h1,h2⟩ := (hu _).mp i.property
    exact add_tsub_cancel_of_le (hb i.val h1 h2)
  have hd : Dual w e u g := by
    refine ⟨u.support,inferInstance,Subtype.val,b,fun i => u.coeff i.val,hbe,?_,rfl⟩
    simpa only [← Finset.sum_attach u.support (fun i => monomial i (u.coeff i)),Finset.attach_eq_univ] using u.as_sum
  have htop : Top n f u := by
    refine ⟨hf,(totalDegree_le_of_support_subset ?_).trans hf,?_⟩
    · exact fun x hx => ((hu _).mp hx).1
    · intro x hx
      simp only [u,coeff_homogeneousComponent,hx,ite_true]
  have hg : g.totalDegree ≤ Finsupp.degree e - n := by
    refine totalDegree_finsetSum_le fun i _ => (totalDegree_monomial_le _ _).trans ?_
    have hi := congrArg Finsupp.degree (hbe i)
    rw [map_add,((hu _).mp i.property).2] at hi
    change Finsupp.degree (b i) ≤ Finsupp.degree e - n
    omega
  refine ⟨g,u,g,hd,hne,?_⟩
  have hh : Top (Finsupp.degree e - n) g g := ⟨hg,hg,fun _ _ => rfl⟩
  simpa only [add_tsub_cancel_of_le hn'] using htop.mul hh

theorem box (w : V → R) (hf : f ≠ 0) (hb : ∀ a ∈ f.support, a ≤ e) :
    ∃ g, Certificate w e (f*g) := by
  classical
  have hn : f.support.Nonempty := by
    by_contra! h
    apply hf
    rw [f.as_sum,h,sum_empty]
  obtain ⟨a,ha,hm⟩ := exists_max_image _ Finsupp.degree hn
  apply complete (n := Finsupp.degree a) w _ ⟨a,ha,rfl⟩ (fun b h _ => hb b h)
  rw [f.as_sum]
  refine totalDegree_finsetSum_le fun i hi => (totalDegree_monomial_le _ _).trans ?_
  change Finsupp.degree i ≤ Finsupp.degree a
  exact hm i hi

theorem detect [Finite V] [LinearOrder R] [IsStrictOrderedRing R]
    (hp : Certificate w d p) (hw : ∀ i, 0 < w i)
    (S : V → Finset R) (hs : ∀ i, d i + e i < (S i).card)
    (hf : f ≠ 0) (hb : ∀ a ∈ f.support, a ≤ e) :
    ∃ x : V → R, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 ∧ eval x f ≠ 0 := by
  obtain ⟨g,hg⟩ := box w hf hb
  obtain ⟨x,hx,he⟩ := (hp.mul hg).select hw S hs
  rw [map_mul,map_mul] at he
  exact ⟨x,hx,left_ne_zero_of_mul he,left_ne_zero_of_mul (right_ne_zero_of_mul he)⟩

def exponent [Finite V] (e : V →₀ ℕ) (i : ∀ v, Fin (e v + 1)) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v).val

theorem at_index [Finite V] (e : V →₀ ℕ) (i : ∀ v, Fin (e v + 1)) (v : V) :
    exponent e i v = (i v).val := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun w => (i w).val)) v

theorem different [Finite V] (e : V →₀ ℕ) : Function.Injective (exponent e) := by
  intro i j h
  funext v
  exact Fin.ext (by rw [← at_index,← at_index,h])

theorem linear_combination {I : Type} [Fintype I] (a : I → V →₀ ℕ)
    (hi : Function.Injective a) (ha : ∀ i, a i ≤ e) (c : I → R) (j : I) (hc : c j ≠ 0) :
    (∑ i, monomial (a i) (c i)) ≠ (0 : MvPolynomial V R) ∧
      ∀ b ∈ (∑ i, monomial (a i) (c i)).support, b ≤ e := by
  classical
  constructor
  · intro h
    apply hc
    have he := congrArg (fun z : MvPolynomial V R => z.coeff (a j)) h
    rw [coeff_sum] at he
    change (∑ i, (monomial (a i) (c i)).coeff (a j)) = 0 at he
    simpa only [coeff_monomial,hi.eq_iff,sum_ite_eq',mem_univ,ite_true] using he
  · intro b hb
    by_contra hn
    apply mem_support_iff.mp hb
    rw [coeff_sum]
    refine sum_eq_zero fun i _ => ?_
    have hne : a i ≠ b := fun h => hn (h ▸ ha i)
    rw [coeff_monomial,ite_eq_right hne]

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Fintype V]
  {P : MvPolynomial V F} {W : V → F}

theorem size (hp : Certificate W d P) (hw : ∀ i, 0 < W i)
    (S : V → Finset F) (hs : ∀ i, d i + e i < (S i).card) :
    ∏ i, (e i + 1) ≤ (ProjectionRank.outputs S (fun x => eval x P ≠ 0) id).card := by
  classical
  let s := ProjectionRank.outputs S (fun x => eval x P ≠ 0) id
  let f := fun (i : ∀ v, Fin (e v + 1)) (x : s) =>
    (exponent e i).prod fun v k => x.val v ^ k
  have hexp : ∀ i, exponent e i ≤ e := by
    intro i v
    rw [at_index]
    exact Nat.le_of_lt_succ (i v).isLt
  have hl : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro c he j
    by_contra hc
    obtain ⟨hf,hb⟩ := linear_combination _ (different e) hexp c j hc
    obtain ⟨x,hx,hp',hf'⟩ := detect hp hw S hs hf hb
    have hx' : x ∈ s := ProjectionRank.inside id hx hp'
    have hh := congrFun he ⟨x,hx'⟩
    rw [Finset.sum_apply] at hh
    apply hf'
    simpa only [map_sum,eval_monomial,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,f] using hh
  have h := hl.fintype_card_le_finrank
  rw [Fintype.card_pi,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at h
  simpa only [Fintype.card_fin] using h

end ReciprocalRank
end

theorem Conjectures.Goldbach.ComplementaryGridCount :
  (by
  classical
  exact ∀ (V F I : Type) [Fintype V] [Field F] [LinearOrder F] (_ord : IsStrictOrderedRing F) [Fintype I]
    (a b : I → V →₀ ℕ) (c : I → F) (W : V → F) (d e : V →₀ ℕ) (P : MvPolynomial V F)
    (S : V → Finset F),
    let f := ∑ i, MvPolynomial.monomial (a i) (c i)
    let g := ∑ i, MvPolynomial.monomial (b i) (((b i).prod fun v k => W v ^ k) * c i)
    (∀ i, a i+b i=d) → f≠0 → P.totalDegree ≤ Finsupp.degree d →
    (f*g).totalDegree ≤ Finsupp.degree d →
    (∀ h : V →₀ ℕ, Finsupp.degree h = Finsupp.degree d → P.coeff h = (f*g).coeff h) →
    (∀ i, 0 < W i) → (∀ i, d i + e i < (S i).card) →
    ∏ i, (e i + 1) ≤ ((Finset.univ.filter fun x : ∀ i, S i =>
      MvPolynomial.eval (fun i => (x i:F)) P ≠ 0).image fun x => (fun i => (x i:F))).card) := by
  intro V F I _ _ _ ordF _ a b c W d e P S
  letI : IsStrictOrderedRing F := ordF
  dsimp only
  intro hab hf hp hg he hw hs
  classical
  have h := ReciprocalRank.size (d:=d) (e:=e) (P:=P)
    ⟨_,_,⟨I,inferInstance,a,b,c,hab,rfl,rfl⟩,hf,⟨hp,hg,he⟩⟩ hw S hs
  apply h.trans
  apply Finset.card_le_card
  intro x hx
  simpa only [ProjectionRank.outputs,Finset.mem_image,Finset.mem_filter,id_eq] using hx
