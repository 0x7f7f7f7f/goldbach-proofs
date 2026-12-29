import Mathlib

noncomputable section
namespace PaintW
open Finset
abbrev I := ℕ × ℕ × ℕ
def es (b : Bool) : List I :=
  if b then [(0,6,3),(1,6,2),(2,6,3),(2,7,3),(0,7,2),(1,7,3),(2,5,3),(2,4,3),(2,3,4),(1,3,4),(0,3,4),(1,5,3),(3,4,4),(1,4,5),(4,5,3),(0,4,5),(0,5,4)]
  else [(1,7,3),(1,4,4),(1,6,4),(1,5,4),(1,3,3),(0,7,3),(2,7,3),(2,3,3),(2,6,3),(2,5,3),(2,4,4),(3,4,2),(0,3,4),(0,4,4),(0,5,4),(0,6,3),(5,6,3)]
def touches (i : I) (v : ℕ) : Prop := i.1 = v ∨ i.2.1 = v
def Adj (i j : I) : Prop := ∃ v, touches i v ∧ touches j v
def Sol (b : Bool) := ∀ L : I → Finset ℕ, (∀ i ∈ es b, i.2.2 < (L i).card) →
  ∃ f : I → ℕ, (∀ i ∈ es b, f i ∈ L i) ∧
     ∀ i ∈ es b, ∀ j ∈ es b, i ≠ j → Adj i j → f i ≠ f j

def Legal {V E : Type} (ends : E → Sym2 V) (T : Finset E) (L : E → Finset ℕ) (c : E → ℕ) : Prop :=
  (∀ e ∈ T, ∀ f ∈ T, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) ∧
      ∀ e ∈ T, c e ∈ L e
def imageE {V : Type} (p : ℕ → V) (i : I) := s(p i.1, p i.2.1)
def Block {V E : Type} (ends : E → Sym2 V) (S : Finset E) (b : Bool) (p : ℕ → V) := by
  classical
  exact S.filter (fun e => ∃ i ∈ es b, ends e = imageE p i)
def Valid {V : Type} (p : ℕ → V) := ∀ i j, i < 8 → j < 8 → p i = p j → i = j

abbrev K := Polynomial (ZMod 2)
abbrev Pool := ℕ → Finset ℕ
abbrev Poly := MvPolynomial I K
def step (p : Pool) (v a : ℕ) : Pool := Function.update p v ((p v).erase a)
def poly : List (ℕ × I) → Pool → Poly
  | [], _ => 1
  | (v,i)::xs, p => ∑ a ∈ p v, MvPolynomial.X i ^ a * poly xs (step p v a)
def halves (xs : List I) := xs.flatMap (fun i => [(i.1,i),(i.2.1,i)])
def goal (xs : List I) : I →₀ ℕ :=
  (xs.map (fun i => Finsupp.single i i.2.2)).sum


abbrev Bank := ℕ → List ℕ
def drop (p : Bank) (v a : ℕ) : Bank := fun j => if j = v then (p v).erase a else p j

def search : List I → Bank → ℕ
  | [], _ => 1
  | i::xs,p => ((p i.1).map fun a =>
      if a ≤ i.2.2 ∧ (i.2.2 - a) ∈ p i.2.1 then
        search xs (drop (drop p i.1 a) i.2.1 (i.2.2 - a))
      else 0).sum

def rootBank (b : Bool) : Bank :=
  fun j => List.range (if j < 3 then 5 else if b then
    (if j = 4 then 5 else if j = 3 ∨ j = 5 then 4 else 3)
    else if j < 7 then 4 else 3)

theorem countT : search (es true) (rootBank true) = 1 := by decide +kernel
theorem countF : search (es false) (rootBank false) = 5 := by decide +kernel

section gcCoeff
open MvPolynomial

theorem avoid (x : I) (u : List (ℕ × I)) (p : Pool)
    (h : ∀ t ∈ u, t.2 ≠ x) : degreeOf x (poly u p) = 0 := by
  induction u generalizing p with
  | nil => simp [poly]
  | cons e xs ih =>
    obtain ⟨v,i⟩ := e
    rw [poly]
    refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => ?_))
    refine (degreeOf_mul_le _ _ _).trans ?_
    have he : x ≠ i := (h (v,i) List.mem_cons_self).symm
    rw [degreeOf_X_pow_of_ne a he, ih _ (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem skip (x : I) (xs : List I) (h : x ∉ xs) (p : Pool) :
    degreeOf x (poly (halves xs) p) = 0 ∧ goal xs x = 0 := by
  constructor
  · refine avoid _ _ _ ?_
    intro t ht
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl <;> exact fun he => h (he ▸ hi)
  · induction xs with
    | nil => simp [goal]
    | cons i is ih =>
      rw [List.mem_cons, not_or] at h
      simp [goal, Finsupp.single_eq_of_ne h.1]
      exact ih h.2

theorem peel (x : I) (t : I →₀ ℕ) (ht : t x = 0) (f : Poly) (hf : degreeOf x f = 0)
    (k j : ℕ) :
    (X x ^ k * f).coeff (Finsupp.single x j + t) =
      if k = j then f.coeff t else 0 := by
  rw [X_pow_eq_monomial]
  by_cases e : k = j
  · subst k
    simp only [coeff_monomial_mul, one_mul, ↓reduceIte]
  rw [coeff_monomial_mul']
  simp only [e, ↓reduceIte]
  split
  · rename_i h
    rw [one_mul]
    by_contra hn
    have hb := monomial_le_degreeOf x (mem_support_iff.mpr hn)
    have hc := Finsupp.le_def.mp h x
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, ht, hf] at hb hc
    omega
  · rfl

def bankSet (p : Bank) : Pool := fun j => (p j).toFinset
theorem safeDrop (p : Bank) (hp : ∀ i, (p i).Nodup) (i a : ℕ) :
    ∀ j, (drop p i a j).Nodup := by
  intro j
  unfold drop
  split
  · exact (hp i).erase a
  · exact hp j

theorem bankStep (p : Bank) (hp : ∀ i, (p i).Nodup) (i a : ℕ) :
    step (bankSet p) i a = bankSet (drop p i a) := by
  funext j
  by_cases h : j = i
  · subst j
    ext b
    simp [bankSet, step, drop, (hp i).mem_erase_iff]
  · simp [bankSet, step, drop, h]
end gcCoeff

section gcSolve
open MvPolynomial

theorem score_one (xs : List I) (p : Bank) (hn : xs.Nodup)
    (ne : ∀ i ∈ xs, i.1 ≠ i.2.1) (hp : ∀ i, (p i).Nodup) :
    (poly (halves xs) (bankSet p)).coeff (goal xs) = (search xs p : K) := by
  induction xs generalizing p with
  | nil => simp [halves, goal, poly, search]
  | cons i xs ih =>
    have hi := ne i List.mem_cons_self
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hn
    have neq : ∀ j ∈ xs, j.1 ≠ j.2.1 := fun j hj => ne j (List.mem_cons_of_mem _ hj)
    have hh : halves (i::xs) = (i.1,i)::(i.2.1,i)::halves xs := rfl
    have ht : goal (i::xs) = Finsupp.single i i.2.2 + goal xs := by simp [goal]
    rw [hh,ht,poly,coeff_sum,search, ← List.sum_toFinset _ (hp i.1),Nat.cast_sum]
    refine sum_congr rfl ?_
    intro a _
    rw [poly,Finset.mul_sum,coeff_sum]
    have hbank : step (bankSet p) i.1 a i.2.1 = (p i.2.1).toFinset := by
      simp [bankSet,step, Ne.symm hi]
    rw [hbank]
    by_cases h : a ≤ i.2.2 ∧ i.2.2 - a ∈ p i.2.1
    · simp only [h, and_self, ↓reduceIte]
      rw [sum_eq_single_of_mem (i.2.2 - a) (List.mem_toFinset.mpr h.2)]
      · rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h.1, X_pow_eq_monomial,
          coeff_monomial_mul,one_mul, bankStep p hp, bankStep _ (safeDrop p hp _ _),
          ih _ hs neq (safeDrop _ (safeDrop p hp _ _) _ _)]
      · intro c _ hc
        rw [← mul_assoc, ← pow_add, peel i _ (skip i xs hn (bankSet p)).2 _ (skip i xs hn _).1]
        split <;> first | omega | rfl
    · simp only [h, ↓reduceIte, Nat.cast_zero]
      apply sum_eq_zero
      intro c hm
      rw [← mul_assoc, ← pow_add, peel i _ (skip i xs hn (bankSet p)).2 _ (skip i xs hn _).1]
      split
      · rename_i he
        have ee : i.2.2 - a = c := by omega
        exact (h ⟨by omega,ee.symm ▸ (List.mem_toFinset.mp hm)⟩).elim
      · rfl

end gcSolve

section gcWeight
open MvPolynomial

def fuel (p : Pool) := ∑ v ∈ range 8, ∑ k ∈ p v, k

theorem fuelStep (p : Pool) (v a : ℕ) (hv : v < 8) (ha : a ∈ p v) :
    a + fuel (step p v a) = fuel p := by
  unfold fuel
  have hm := mem_range.mpr hv
  rw [← sum_erase_add _ (fun j => ∑ k ∈ step p v a j, k) hm,
      ← sum_erase_add _ (fun j => ∑ k ∈ p j, k) hm]
  have he : ∑ j ∈ (range 8).erase v, ∑ k ∈ step p v a j, k =
      ∑ j ∈ (range 8).erase v, ∑ k ∈ p j, k := by
    apply sum_congr rfl
    intro j hj
    simp [step, (mem_erase.mp hj).1]
  rw [he]
  have hf := sum_erase_add _ (fun x : ℕ => x) ha
  simp only [step, Function.update_self]
  omega

theorem degree_le_fuel (u : List (ℕ × I)) (p : Pool)
    (h : ∀ i ∈ u, i.1 < 8) : (poly u p).totalDegree ≤ fuel p := by
  induction u generalizing p with
  | nil => simp [poly]
  | cons e xs ih =>
    obtain ⟨v,i⟩ := e
    rw [poly]
    apply (totalDegree_finsetSum _ _).trans
    refine Finset.sup_le fun a ha => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow, ← fuelStep p v a (h _ List.mem_cons_self) ha]
    exact Nat.add_le_add_left (ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))) _

theorem computeWeight (xs : List I) : (goal xs).degree = (xs.map (fun i => i.2.2)).sum := by
  induction xs with
  | nil => simp [goal]
  | cons i xs ih =>
    rw [show goal (i::xs) = Finsupp.single i i.2.2 + goal xs by simp [goal], map_add,
      Finsupp.degree_single, ih]
    simp

theorem initWeight (b : Bool) : fuel (bankSet (rootBank b)) = (goal (es b)).degree := by
  rw [computeWeight]
  cases b <;> decide +kernel

theorem cert (b : Bool) :
    let f := poly (halves (es b)) (bankSet (rootBank b))
    f.coeff (goal (es b)) ≠ 0 ∧ f.totalDegree = (goal (es b)).degree := by
  intro f
  have hn : (es b).Nodup := by cases b <;> decide
  have he : ∀ i ∈ es b, i.1 ≠ i.2.1 := by cases b <;> decide
  have hh : ∀ i ∈ halves (es b), i.1 < 8 := by cases b <;> decide
  have hp (j : ℕ) : (rootBank b j).Nodup := List.nodup_range
  have hc : f.coeff (goal (es b)) ≠ 0 := by
    unfold f
    rw [score_one _ _ hn he hp]
    cases b
    · rw [countF]
      rw [show ((5 : ℕ) : K) = 1 by
        norm_num
        have z : (2:K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
        linear_combination 2*z]
      exact one_ne_zero
    · rw [countT]
      simp
  refine ⟨hc,le_antisymm ((degree_le_fuel _ _ hh).trans (initWeight b).le) ?_⟩
  exact le_totalDegree (mem_support_iff.mpr hc)
end gcWeight


section
open MvPolynomial
open scoped Classical

theorem ocAlon (f : Poly) (t : I →₀ ℕ) (hc : f.coeff t ≠ 0) (hd : f.totalDegree = t.degree)
    (S : I → Finset K) (hs : ∀ i, t i < (S i).card) :
    ∃ g : I → K, (∀ i, g i ∈ S i) ∧ eval g f ≠ 0 := by
  obtain ⟨s, q, rfl⟩ := exists_finset_rename f
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hc
  rw [Finsupp.degree_mapDomain] at hd
  have hq : q.totalDegree = u.degree := by
    refine le_antisymm ?_ (le_totalDegree (mem_support_iff.mpr hu))
    unfold totalDegree
    apply Finset.sup_le
    intro v hv
    have hm : v.mapDomain Subtype.val ∈ (rename Subtype.val q).support := by
      rw [mem_support_iff, coeff_rename_mapDomain _ Subtype.val_injective]
      exact mem_support_iff.mp hv
    have hvd : (v.mapDomain Subtype.val).degree ≤ (rename Subtype.val q).totalDegree :=
      le_totalDegree hm
    rw [Finsupp.degree_mapDomain, hd] at hvd
    exact hvd
  have hS (i : s) : u i < (S i.val).card := by
    simpa only [Finsupp.mapDomain_apply_of_injective Subtype.val_injective] using hs i.val
  obtain ⟨g, hg, he⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero q u hu hq
    (fun i => S i.val) hS
  have hex (i : I) : ∃ y, y ∈ S i := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt (hs i))
  choose y hy using hex
  let g' (i : I) := if h : i ∈ s then g ⟨i, h⟩ else y i
  refine ⟨g', ?_, ?_⟩
  · intro i
    unfold g'
    split
    · exact hg _
    · exact hy i
  · have hh : g' ∘ Subtype.val = g := by
      funext i
      simp [g', i.property]
    rw [eval_rename, hh]
    exact he

theorem ocGoal (xs : List I) (hn : xs.Nodup) (i : I) :
    goal xs i = if i ∈ xs then i.2.2 else 0 := by
  induction xs with
  | nil => simp [goal]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    have he : goal (x :: xs) = Finsupp.single x x.2.2 + goal xs := by simp [goal]
    rw [he, Finsupp.add_apply, Finsupp.single_apply, ih hxs]
    by_cases h : x = i
    · subst x
      simp [hx]
    · simp [h, Ne.symm h]

theorem ocStep (p : Pool) (v w a b : ℕ) :
    step (step p v a) w b = step (step p w b) v a := by
  by_cases h : v = w
  · subst w
    simp only [step, Function.update_self, Function.update_idem, erase_right_comm (a := a) (b := b)]
  · simp only [step, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
    exact Function.update_comm h _ _ _

theorem ocSwap (p : Pool) (v w : ℕ) (i j : I) (xs : List (ℕ × I)) :
    poly ((v, i) :: (w, j) :: xs) p = poly ((w, j) :: (v, i) :: xs) p := by
  have hmem (a b : ℕ) : a ∈ p v ∧ b ∈ step p v a w ↔ a ∈ step p w b v ∧ b ∈ p w := by
    by_cases h : v = w
    · subst w
      simp only [step, Function.update_self, mem_erase]
      grind
    · simp [step, h, Ne.symm h]
  simp only [poly, Finset.mul_sum]
  rw [Finset.sum_comm' (s := p v) (t := fun a => step p v a w) (t' := p w)
    (s' := fun b => step p w b v) hmem]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [ocStep, mul_left_comm]

theorem ocPerm {xs ys : List (ℕ × I)} (hp : xs.Perm ys) :
    ∀ p : Pool, poly xs p = poly ys p := by
  induction hp with
  | nil => intro p; rfl
  | cons x _ ih =>
    obtain ⟨v, i⟩ := x
    intro p
    simp only [poly, ih]
  | swap x y l =>
    obtain ⟨v, i⟩ := x
    obtain ⟨w, j⟩ := y
    intro p
    exact ocSwap p w v j i l
  | trans _ _ h₁ h₂ =>
    intro p
    exact (h₁ p).trans (h₂ p)

theorem ocVanish (p : Pool) (v : ℕ) (i j : I) (xs : List (ℕ × I)) (g : I → K)
    (h : g i = g j) : eval g (poly ((v, i) :: (v, j) :: xs) p) = 0 := by
  simp only [poly, Finset.mul_sum, map_sum, map_mul, map_pow, eval_X, h]
  rw [Finset.sum_sigma' (σ := fun _ => ℕ)]
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ _
    change g j ^ a * (g j ^ b * eval g (poly xs (step (step p v a) v b))) +
      g j ^ b * (g j ^ a * eval g (poly xs (step (step p v b) v a))) = 0
    rw [ocStep, mul_left_comm, CharTwo.add_self_eq_zero]
  · rintro ⟨a, b⟩ hab _
    have hne : b ≠ a := by
      simp only [mem_sigma, step, Function.update_self, mem_erase] at hab
      exact hab.2.1
    exact fun he => hne (congrArg Sigma.fst he)
  · rintro ⟨a, b⟩ hab
    simp only [mem_sigma, step, Function.update_self, mem_erase] at hab ⊢
    exact ⟨hab.2.2, Ne.symm hab.2.1, hab.1⟩
  · intro x _
    rfl

theorem ocHalves {i : I} {xs : List I} {v : ℕ} (hi : i ∈ xs) (hv : touches i v) :
    (v, i) ∈ halves xs := by
  apply List.mem_flatMap.mpr
  refine ⟨i, hi, ?_⟩
  rcases hv with rfl | rfl <;> simp

theorem ocDistinct {i j : I} {xs : List I} (hi : i ∈ xs) (hj : j ∈ xs)
    (hne : i ≠ j) (ha : Adj i j) (p : Pool) (g : I → K)
    (hg : eval g (poly (halves xs) p) ≠ 0) : g i ≠ g j := by
  obtain ⟨v, hv, hw⟩ := ha
  have hne' : (v, j) ≠ (v, i) := fun e => hne (congrArg Prod.snd e.symm)
  have h1 := List.perm_cons_erase (ocHalves hi hv)
  have h2 := List.perm_cons_erase ((List.mem_erase_of_ne hne').mpr (ocHalves hj hw))
  intro he
  apply hg
  rw [ocPerm (h1.trans (h2.cons (v, i))) p]
  exact ocVanish p v i j _ g he

theorem ocSol (b : Bool) (p : Pool) (hn : (es b).Nodup)
    (hc : (poly (halves (es b)) p).coeff (goal (es b)) ≠ 0)
    (hd : (poly (halves (es b)) p).totalDegree = (goal (es b)).degree) : Sol b := by
  intro L hL
  let code : ℕ → K := fun i => Polynomial.X ^ i
  have hcode : Function.LeftInverse Polynomial.natDegree code :=
    fun i => Polynomial.natDegree_X_pow i
  let S := fun i => if i ∈ es b then (L i).image code else {1}
  have hs (i : I) : goal (es b) i < (S i).card := by
    rw [ocGoal _ hn]
    by_cases hi : i ∈ es b
    · simpa [S, hi, Finset.card_image_of_injective _ hcode.injective] using hL i hi
    · simp [S, hi]
  obtain ⟨g, hg, he⟩ := ocAlon _ _ hc hd S hs
  let f (i : I) := (g i).natDegree
  have hf (i : I) (hi : i ∈ es b) : f i ∈ L i ∧ code (f i) = g i := by
    have hh : g i ∈ (L i).image code := by simpa [S, hi] using hg i
    obtain ⟨a, ha, hag⟩ := Finset.mem_image.mp hh
    have hh' : f i = a := by
      unfold f
      rw [← hag, hcode a]
    rw [hh']
    exact ⟨ha, hag⟩
  refine ⟨f, fun i hi => (hf i hi).1, ?_⟩
  intro i hi j hj hne ha eq
  apply ocDistinct hi hj hne ha p g he
  rw [← (hf i hi).2, ← (hf j hj).2, eq]

end


section

def wsStar (b : Bool) (v : ℕ) : Finset I :=
  (es b).toFinset.filter (fun i => i.1 = v ∨ i.2.1 = v)

theorem wsInput (b : Bool) :
    ∀ i ∈ es b, i.1 < i.2.1 ∧ i.2.1 < 8 ∧ i.2.2 < 6 ∧
      i.2.2 + 5 ≤ (wsStar b i.1).card + (wsStar b i.2.1).card := by
  cases b <;> decide

theorem wsSimple (b : Bool) : ∀ i ∈ es b, ∀ j ∈ es b, i.1 = j.1 → i.2.1 = j.2.1 → i = j := by
  cases b <;> decide

open scoped Classical
variable {V E : Type} {S : Finset E} {ends : E → Sym2 V} {b : Bool} {p : ℕ → V}

theorem wsInj (hp : Valid p) {i j : I} (hi : i ∈ es b) (hj : j ∈ es b)
    (he : imageE p i = imageE p j) : i = j := by
  obtain ⟨h1,h2,_⟩ := wsInput b i hi
  obtain ⟨h3,h4,_⟩ := wsInput b j hj
  rcases Sym2.eq_iff.mp he with ⟨h,h'⟩|⟨h,h'⟩
  · exact wsSimple b i hi j hj (hp _ _ (by omega) (by omega) h) (hp _ _ h2 h4 h')
  · have hx := hp _ _ (by omega) h4 h
    have hy := hp _ _ h2 (by omega) h'
    omega

theorem wsAdj (hp : Valid p) {i j : I} (hi : i ∈ es b) (hj : j ∈ es b)
    (he : ∃ v, v ∈ imageE p i ∧ v ∈ imageE p j) : Adj i j := by
  obtain ⟨h1,h2,_⟩ := wsInput b i hi
  obtain ⟨h3,h4,_⟩ := wsInput b j hj
  obtain ⟨v,hv,hv'⟩ := he
  rcases Sym2.mem_iff.mp hv with h|h <;> rcases Sym2.mem_iff.mp hv' with h'|h'
  · exact ⟨j.1,Or.inl (hp _ _ (by omega) (by omega) (h.symm.trans h')),Or.inl rfl⟩
  · exact ⟨j.2.1,Or.inl (hp _ _ (by omega) h4 (h.symm.trans h')),Or.inr rfl⟩
  · exact ⟨j.1,Or.inr (hp _ _ h2 (by omega) (h.symm.trans h')),Or.inl rfl⟩
  · exact ⟨j.2.1,Or.inr (hp _ _ h2 h4 (h.symm.trans h')),Or.inr rfl⟩

def wsOutside (ends : E → Sym2 V) (S : Finset E) (b : Bool) (p : ℕ → V)
    (v : ℕ) : Finset E :=
  (S \ Block ends S b p).filter (fun e => p v ∈ ends e)

def wsBan (ends : E → Sym2 V) (S : Finset E) (b : Bool) (p : ℕ → V)
    (c : E → ℕ) (i : I) : Finset ℕ :=
  (wsOutside ends S b p i.1).image c ∪ (wsOutside ends S b p i.2.1).image c

theorem wsOut (deg : ∀ v : V, (S.filter (fun e => v ∈ ends e)).card ≤ 5)
    (hp : Valid p) (full : ∀ i ∈ es b, ∃ e ∈ S, ends e = imageE p i) (v : ℕ) :
    (wsStar b v).card + (wsOutside ends S b p v).card ≤ 5 := by
  let U := (Block ends S b p).filter (fun e => p v ∈ ends e)
  have hi : (wsStar b v).card ≤ (U.image ends).card := by
    apply card_le_card_of_injOn (imageE p)
    · intro i hi
      obtain ⟨hi',hv⟩ := mem_filter.mp hi
      have h := List.mem_toFinset.mp hi'
      obtain ⟨e,he,he'⟩ := full i h
      refine mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨he,i,h,he'⟩,?_⟩,he'⟩
      rw [he']
      exact Sym2.mem_iff.mpr (hv.imp (fun hv => congrArg p hv.symm) (fun hv => congrArg p hv.symm))
    · intro i hi j hj he
      exact wsInj hp (List.mem_toFinset.mp (mem_filter.mp hi).1)
        (List.mem_toFinset.mp (mem_filter.mp hj).1) he
  have hd : Disjoint U (wsOutside ends S b p v) := by
    apply Finset.disjoint_left.mpr
    exact fun _ he hf => (mem_sdiff.mp (mem_filter.mp hf).1).2 (mem_filter.mp he).1
  have hsub : U ∪ wsOutside ends S b p v ⊆ S.filter (fun e => p v ∈ ends e) := by
    intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨he,hv⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_filter.mp he).1,hv⟩
    · obtain ⟨he,hv⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_sdiff.mp he).1,hv⟩
  have hle := (card_le_card hsub).trans (deg (p v))
  rw [card_union_of_disjoint hd] at hle
  exact (Nat.add_le_add_right (hi.trans card_image_le) _).trans hle

theorem wsRoom (deg : ∀ v : V, (S.filter (fun e => v ∈ ends e)).card ≤ 5)
    (hp : Valid p) (c : E → ℕ) (full : (∀ i ∈ es b, ∃ e ∈ S, ends e = imageE p i) ∨
      S = Block ends S b p) (i : I) (hi : i ∈ es b) (l : Finset ℕ) (hl : l.card = 6) :
    i.2.2 < (l \ wsBan ends S b p c i).card := by
  obtain ⟨_,_,hi6,hdeg⟩ := wsInput b i hi
  rcases full with h|h
  · have h₁ := wsOut deg hp h i.1
    have h₂ := wsOut deg hp h i.2.1
    have hle : (wsBan ends S b p c i).card ≤ (wsOutside ends S b p i.1).card +
        (wsOutside ends S b p i.2.1).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have hh := card_le_card_sdiff_add_card (s:=l) (t:=wsBan ends S b p c i)
    omega
  · simp [wsBan,wsOutside, ← h,hl,hi6]

theorem wsBanMem {i : I} {e : E} {c : E → ℕ} (he : e ∈ S \ Block ends S b p)
    (hadj : ∃ v, v ∈ imageE p i ∧ v ∈ ends e) : c e ∈ wsBan ends S b p c i := by
  obtain ⟨v,hv,hv'⟩ := hadj
  rcases Sym2.mem_iff.mp hv with rfl|rfl
  · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hv'⟩,rfl⟩))
  · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hv'⟩,rfl⟩))

theorem wsEq (simpE : ∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1)
    {e f : E} (he : e ∈ S) (hf : f ∈ S) (h : ends e = ends f) : e = f :=
  card_le_one.mp (simpE f hf).le e (mem_filter.mpr ⟨he,h⟩) f (mem_filter.mpr ⟨hf,rfl⟩)

theorem wsLists (L : E → Finset ℕ)
    (simpE : ∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1)
    (deg : ∀ v : V, (S.filter (fun e => v ∈ ends e)).card ≤ 5)
    (hL : ∀ e ∈ S, (L e).card = 6)
    (hp : Valid p) (c : E → ℕ)
    (full : (∀ i ∈ es b, ∃ e ∈ S, ends e = imageE p i) ∨ S = Block ends S b p) :
    ∃ LL : I → Finset ℕ, (∀ i ∈ es b, i.2.2 < (LL i).card) ∧
      ∀ i : I, ∀ e ∈ S, ends e = imageE p i → LL i = L e \ wsBan ends S b p c i := by
  have one (i : I) : ∃ l : Finset ℕ, (i ∈ es b → i.2.2 < l.card) ∧
      ∀ e ∈ S, ends e = imageE p i → l = L e \ wsBan ends S b p c i := by
    by_cases h : ∃ e ∈ S, ends e = imageE p i
    · obtain ⟨e,he,hi⟩ := h
      refine ⟨L e \ wsBan ends S b p c i,
        (fun h' => wsRoom deg hp c full i h' _ (hL e he)), ?_⟩
      intro f hf hfi
      rw [wsEq simpE he hf (hi.trans hfi.symm)]
    · refine ⟨range (i.2.2+1), by simp, ?_⟩
      exact fun e he hi => (h ⟨e,he,hi⟩).elim
  choose LL hl hle using one
  exact ⟨LL,hl,hle⟩

theorem wsMerge {V E : Type} (ends : E → Sym2 V) (S : Finset E) (L : E → Finset ℕ)
    (simpE : ∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1)
    (deg : ∀ v : V, (S.filter (fun e => v ∈ ends e)).card ≤ 5)
    (hL : ∀ e ∈ S, (L e).card = 6) (b : Bool) (p : ℕ → V) (hp : Valid p)
    (sol : Sol b) (c : E → ℕ) (hc : Legal ends (S \ Block ends S b p) L c)
    (full : (∀ i ∈ es b, ∃ e ∈ S, ends e = imageE p i) ∨ S = Block ends S b p) :
    ∃ d : E → ℕ, Legal ends S L d ∧ ∀ e ∈ S \ Block ends S b p, d e = c e := by
  obtain ⟨LL,hl,hll⟩ := wsLists L simpE deg hL hp c full
  obtain ⟨f,hf,hcol⟩ := sol LL hl
  let T := Block ends S b p
  have rep (e : E) : ∃ i : I, e ∈ T → i ∈ es b ∧ ends e = imageE p i := by
    by_cases h : e ∈ T
    · obtain ⟨i,hi,hie⟩ := (mem_filter.mp h).2
      exact ⟨i,fun _ => ⟨hi,hie⟩⟩
    · exact ⟨(0,0,0),fun h' => (h h').elim⟩
  choose idx hidx using rep
  let d := fun e => if e ∈ T then f (idx e) else c e
  have hOut (e : E) (he : e ∈ S \ T) : d e = c e := by
    simp [d,(mem_sdiff.mp he).2]
  have hIn (e : E) (he : e ∈ T) : d e ∈ L e ∧ d e ∉ wsBan ends S b p c (idx e) := by
    obtain ⟨hi,hee⟩ := hidx e he
    have h := hf _ hi
    rw [hll (idx e) e (mem_filter.mp he).1 hee] at h
    simpa [d,he] using mem_sdiff.mp h
  have mix (e : E) (he : e ∈ T) (g : E) (hg : g ∈ S \ T)
      (ht : ∃ v, v ∈ ends e ∧ v ∈ ends g) : d e ≠ d g := by
    rw [(hidx e he).2] at ht
    rw [hOut g hg]
    exact fun heq => (hIn e he).2 (heq.symm ▸ wsBanMem (c:=c) hg ht)
  refine ⟨d,⟨?_,?_⟩,hOut⟩
  · rintro e he g hg ⟨hne,ht⟩
    by_cases h1 : e ∈ T
    · by_cases h2 : g ∈ T
      · obtain ⟨hi,hei⟩ := hidx e h1
        obtain ⟨hj,hgj⟩ := hidx g h2
        have hne' : idx e ≠ idx g := by
          intro heq
          exact hne (wsEq simpE he hg (by rw [hei,hgj,heq]))
        rw [hei,hgj] at ht
        simpa only [d,h1,h2,↓reduceIte] using hcol _ hi _ hj hne' (wsAdj hp hi hj ht)
      · exact mix e h1 g (mem_sdiff.mpr ⟨hg,h2⟩) ht
    · have he' : e ∈ S \ T := mem_sdiff.mpr ⟨he,h1⟩
      by_cases h2 : g ∈ T
      · exact (mix g h2 e he' (by simpa only [and_comm] using ht)).symm
      · have hg' : g ∈ S \ T := mem_sdiff.mpr ⟨hg,h2⟩
        rw [hOut e he',hOut g hg']
        exact hc.1 e he' g hg' ⟨hne,ht⟩
  · intro e he
    by_cases h : e ∈ T
    · exact (hIn e h).1
    · have he' : e ∈ S \ T := mem_sdiff.mpr ⟨he,h⟩
      rw [hOut e he']
      exact hc.2 e he'

end

theorem game (b : Bool) : Sol b := by
  obtain ⟨hc,hd⟩ := cert b
  exact ocSol b _ (by cases b <;> decide) hc hd


section avLabel
open scoped Classical
variable {V E : Type} {A B : Finset V} {x y z w : V} {S : Finset E}

lemma avPattern (p : ℕ → V) (b : Bool) (e : Sym2 V) :
    (∃ i ∈ es b, e = imageE p i) ↔
    (∃ a ∈ ({p 0,p 1,p 2} : Finset V), ∃ t ∈ ({p 3,p 4,p 5,p 6,p 7} : Finset V),
      e = s(a,t)) ∨ e = s(p 3,p 4) ∨ e = if b then s(p 4,p 5) else s(p 5,p 6) := by
  cases b <;>
    simp only [es, Bool.false_eq_true, ↓reduceIte, List.mem_cons, or_and_right, exists_or, List.not_mem_nil,
      or_false, exists_mem_insert, mem_singleton, exists_eq_left,
      imageE] <;> apply iff_of_eq <;> ac_rfl

lemma avThree (hb : B.card = 5) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ u v : V, B = {x,y,z,u,v} := by
  have hs : ({x,y,z} : Finset V) ⊆ B := by simp [insert_subset_iff,hx,hy,hz]
  have hc := card_sdiff_add_card_eq_card hs
  rw [hb, (card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩ : ({x,y,z} : Finset V).card = 3)] at hc
  obtain ⟨u,v,_,he⟩ := card_eq_two.mp (show (B \ {x,y,z}).card = 2 by omega)
  have heq := union_sdiff_of_subset hs
  rw [he] at heq
  exact ⟨u,v,by simpa only [insert_union,singleton_union] using heq.symm⟩

lemma avFour (hb : B.card = 5) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hw : w ∈ B)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    ∃ v : V, B = {x,y,z,w,v} := by
  have hs : ({x,y,z,w} : Finset V) ⊆ B := by simp [insert_subset_iff,hx,hy,hz,hw]
  have hc := card_sdiff_add_card_eq_card hs
  have h4 : ({x,y,z,w} : Finset V).card = 4 := by
    simp [hxy,hxz,hxw,hyz,hyw,hzw]
  rw [hb, h4] at hc
  obtain ⟨v,he⟩ := card_eq_one.mp (show (B \ {x,y,z,w}).card = 1 by omega)
  have heq := union_sdiff_of_subset hs
  rw [he] at heq
  exact ⟨v,by simpa only [insert_union,singleton_union] using heq.symm⟩

lemma avPair (u : Sym2 V) (hu : ∀ x ∈ u, x ∈ B) (hn : ¬u.IsDiag) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ u = s(x,y) := by
  induction u using Sym2.inductionOn with
  | _ x y =>
    exact ⟨x,hu x (Sym2.mem_mk_left _ _),y,hu y (Sym2.mem_mk_right _ _),
      mt Sym2.mk_isDiag_iff.mpr hn,rfl⟩

lemma avOrder (hb : B.card = 5) (u v : Sym2 V)
    (hu : ∀ a ∈ u, a ∈ B) (hv : ∀ a ∈ v, a ∈ B)
    (hnu : ¬ u.IsDiag) (hnv : ¬ v.IsDiag) (hne : u ≠ v) :
    ∃ (b : Bool) (i j k l m : V), B = {i,j,k,l,m} ∧ u = s(i,j) ∧
      v = if b then s(j,k) else s(k,l) := by
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := avPair u hu hnu
  obtain ⟨z,hz,w,hw,hzw,rfl⟩ := avPair v hv hnv
  by_cases hxz : x = z
  · subst z
    have hyw : y ≠ w := by rintro rfl; contradiction
    obtain ⟨l,m,he⟩ := avThree hb hy hx hw hxy.symm hyw hzw
    exact ⟨true,y,x,w,l,m,he,Sym2.eq_swap,rfl⟩
  by_cases hxw : x = w
  · subst w
    have hyz : y ≠ z := by rintro rfl; exact hne Sym2.eq_swap
    obtain ⟨l,m,he⟩ := avThree hb hy hx hz hxy.symm hyz hxz
    exact ⟨true,y,x,z,l,m,he,Sym2.eq_swap,Sym2.eq_swap⟩
  by_cases hyz : y = z
  · subst z
    obtain ⟨l,m,he⟩ := avThree hb hx hy hw hxy hxw hzw
    exact ⟨true,x,y,w,l,m,he,rfl,rfl⟩
  by_cases hyw : y = w
  · subst w
    obtain ⟨l,m,he⟩ := avThree hb hx hy hz hxy hxz hyz
    exact ⟨true,x,y,z,l,m,he,rfl,Sym2.eq_swap⟩
  obtain ⟨m,he⟩ := avFour hb hx hy hz hw hxy hxz hxw hyz hyw hzw
  exact ⟨false,x,y,z,w,m,he,rfl,rfl⟩

lemma avLayout (hd : Disjoint A B) (ha : A.card = 3) (hb : B.card = 5)
    (u v : Sym2 V) (hu : ∀ x ∈ u, x ∈ B) (hv : ∀ x ∈ v, x ∈ B)
    (hnu : ¬ u.IsDiag) (hnv : ¬ v.IsDiag) (hne : u ≠ v) :
    ∃ b p, Valid p ∧ ∀ z : Sym2 V, (∃ i ∈ es b, z = imageE p i) ↔
      (∃ a ∈ A, ∃ t ∈ B, z = s(a,t)) ∨ z = u ∨ z = v := by
  obtain ⟨x,y,z,_,_,_,hA⟩ := card_eq_three.mp ha
  obtain ⟨b,i,j,k,l,m,hB,h1,h2⟩ := avOrder hb u v hu hv hnu hnv hne
  let p : ℕ → V
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => i
    | 4 => j
    | 5 => k
    | 6 => l
    | _ => m
  refine ⟨b,p,?_,?_⟩
  · have hi : (range 8).image p = A ∪ B := by
      have hr : range 8 = ({0,1,2,3,4,5,6,7} : Finset ℕ) := by decide
      rw [hr,hA,hB]
      simp only [image_insert,image_singleton,insert_union,singleton_union]
      rfl
    have hinj : Set.InjOn p ↑(range 8) := card_image_iff.mp (by
      rw [hi,card_union_of_disjoint hd,ha,hb,card_range])
    exact fun i j hi hj hij => hinj (mem_range.mpr hi) (mem_range.mpr hj) hij
  · intro t
    rw [hA,hB,h1,h2]
    exact avPattern p b t

def avSpokes (ends : E → Sym2 V) (S : Finset E) (A B : Finset V) :=
  S.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, ends e = s(a,b))

def avInside (ends : E → Sym2 V) (S : Finset E) (B : Finset V) :=
  S.filter (fun e => ∀ v ∈ ends e, v ∈ B)

lemma avSetup (ends : E → Sym2 V) (hn : ∀ e, ¬ (ends e).IsDiag)
    (hs : ∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1)
    (hd : Disjoint A B) (ha : A.card = 3) (hb : B.card = 5)
    (hsp : ∀ a ∈ A, ∀ b ∈ B, ∃ e ∈ S, ends e = s(a,b))
    (p q : E) (hp : p ∈ avInside ends S B) (hq : q ∈ avInside ends S B) (hne : p ≠ q) :
    ∃ b t, Valid t ∧ Block ends S b t = insert p (insert q (avSpokes ends S A B)) ∧
      ∀ i ∈ es b, ∃ e ∈ S, ends e = imageE t i := by
  have hinj : Set.InjOn ends ↑S := by
    intro e he f hf h
    exact card_le_one_iff.mp (hs f hf).le (mem_filter.mpr ⟨he,h⟩) (mem_filter.mpr ⟨hf,rfl⟩)
  obtain ⟨hps,hpb⟩ := mem_filter.mp hp
  obtain ⟨hqs,hqb⟩ := mem_filter.mp hq
  obtain ⟨b,t,ht,he⟩ := avLayout hd ha hb (ends p) (ends q) hpb hqb (hn p) (hn q)
    (fun h => hne (hinj hps hqs h))
  refine ⟨b,t,ht,?_,?_⟩
  · ext e
    rw [Block,mem_filter, he, mem_insert,mem_insert,avSpokes,mem_filter]
    constructor
    · rintro ⟨h,e'|hp|hq⟩
      · exact .inr (.inr ⟨h,e'⟩)
      · exact .inl (hinj h hps hp)
      · exact .inr (.inl (hinj h hqs hq))
    · rintro (rfl|rfl|⟨h,h'⟩)
      · exact ⟨hps,.inr (.inl rfl)⟩
      · exact ⟨hqs,.inr (.inr rfl)⟩
      · exact ⟨h,.inl h'⟩
  · intro i hi
    rcases (he (imageE t i)).mp ⟨i,hi,rfl⟩ with ⟨x,hx,y,hy,h⟩|h|h
    · rw [h]; exact hsp x hx y hy
    · exact ⟨p,hps,h.symm⟩
    · exact ⟨q,hqs,h.symm⟩

lemma avGreedy (ends : E → Sym2 V) (L : E → Finset ℕ) (T : Finset E)
    (hd : ∀ x, (T.filter (fun e => x ∈ ends e)).card ≤ 2)
    (hL : ∀ e ∈ T, (L e).card = 6) : ∃ c, Legal ends T L c := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [Legal]⟩
  | @insert e T he ih =>
    have hd' (x : V) : (T.filter (fun f => x ∈ ends f)).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ (subset_insert e T))).trans (hd _)
    obtain ⟨c,hc⟩ := ih hd' (fun f h => hL f (mem_insert_of_mem h))
    have hxy : ∃ x y, ends e = s(x,y) := by
      generalize ends e = u
      induction u using Sym2.inductionOn with
      | _ x y => exact ⟨x,y,rfl⟩
    obtain ⟨x,y,hxy⟩ := hxy
    let X := T.filter (fun f => x ∈ ends f)
    let Y := T.filter (fun f => y ∈ ends f)
    have hl : ((X ∪ Y).image c).card < (L e).card := by
      rw [hL e (mem_insert_self _ _)]
      have hh := card_image_le (s := X ∪ Y) (f := c)
      have h1 : X.card ≤ 2 := hd' x
      have h2 : Y.card ≤ 2 := hd' y
      have h3 := card_union_le X Y
      omega
    obtain ⟨r,hr,hn⟩ := exists_mem_notMem_of_card_lt_card hl
    let d : E → ℕ := fun f => if f = e then r else c f
    have hde : d e = r := by simp [d]
    have hdT (f) (hf : f ∈ T) : d f = c f := by
      have hfe : f ≠ e := by rintro rfl; contradiction
      simp [d,hfe]
    have hdiff (f) (hf : f ∈ T) (v) (hv : v ∈ ends e) (hvf : v ∈ ends f) : d e ≠ d f := by
      rw [hde,hdT f hf]
      intro her
      apply hn
      apply mem_image.mpr
      refine ⟨f,?_,her.symm⟩
      rw [hxy,Sym2.mem_iff] at hv
      rcases hv with rfl|rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hf,hvf⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hf,hvf⟩)
    refine ⟨d,?_,?_⟩
    · rintro f hf g hg ⟨hfg,v,hv,hv'⟩
      rcases mem_insert.mp hf with rfl|hf0 <;> rcases mem_insert.mp hg with rfl|hg0
      · exact (hfg rfl).elim
      · exact hdiff g hg0 v hv hv'
      · exact (hdiff f hf0 v hv' hv).symm
      · rw [hdT f hf0,hdT g hg0]
        exact hc.1 f hf0 g hg0 ⟨hfg,v,hv,hv'⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|hf
      · rw [hde]; exact hr
      rw [hdT f hf]; exact hc.2 f hf

lemma avCount (ends : E → Sym2 V) {T P : Finset E}
    (hd : ∀ v : V, (S.filter (fun e => v ∈ ends e)).card ≤ 5)
    (hp : P ⊆ S) (ht : T ⊆ S \ P)
    (x : V) (W : Finset V) (h : ∀ y ∈ W, ∃ e ∈ P, ends e = s(x,y)) :
    (T.filter (fun e => x ∈ ends e)).card + W.card ≤ 5 := by
  let F := fun U : Finset E => U.filter (fun e => x ∈ ends e)
  have hdj : Disjoint (F T) (F P) := by
    refine disjoint_left.mpr fun e he he' => ?_
    exact (mem_sdiff.mp (ht (mem_filter.mp he).1)).2 (mem_filter.mp he').1
  have hsub : F T ∪ F P ⊆ F S := by
    intro e he
    rcases mem_union.mp he with he|he
    · exact filter_subset_filter _ (ht.trans sdiff_subset) he
    exact filter_subset_filter _ hp he
  have hle : W.card ≤ (F P).card := by
    choose f hf using fun y : W => h y y.property
    rw [← card_attach (s := W)]
    apply card_le_card_of_injOn f
    · intro y _
      exact mem_filter.mpr ⟨(hf y).1, by rw [(hf y).2]; exact Sym2.mem_mk_left _ _⟩
    · intro y _ z _ h
      have he : s(x,y.val) = s(x,z.val) := by rw [← (hf y).2,h,(hf z).2]
      apply Subtype.ext
      rcases Sym2.eq_iff.mp he with he|he
      · exact he.2
      exact he.2.trans he.1
  have hh := (card_le_card hsub).trans (hd x)
  rw [card_union_of_disjoint hdj] at hh
  exact le_trans (Nat.add_le_add_left hle _) hh

lemma avRest (ends : E → Sym2 V) (hd : ∀ v : V, (S.filter (fun e => v ∈ ends e)).card ≤ 5)
    (ha : A.card = 3) (hb : B.card = 5)
    (hsp : ∀ a ∈ A, ∀ b ∈ B, ∃ e ∈ S, ends e = s(a,b))
    (hall : A ∪ B = S.biUnion (fun e => (ends e).toFinset)) :
    S \ avSpokes ends S A B ⊆ avInside ends S B ∧
    ∀ x : V, ((S \ avSpokes ends S A B).filter (fun e => x ∈ ends e)).card ≤ 2 := by
  let P := avSpokes ends S A B
  let T := S \ P
  have hp : P ⊆ S := filter_subset _ _
  have h (a) (h1 : a ∈ A) (b) (h2 : b ∈ B) : ∃ e ∈ P, ends e = s(a,b) := by
    obtain ⟨e,he,hh⟩ := hsp a h1 b h2
    exact ⟨e,mem_filter.mpr ⟨he,a,h1,b,h2,hh⟩,hh⟩
  have hv (e : E) (he : e ∈ T) (x) (hx : x ∈ ends e) : x ∈ B := by
    have hu : x ∈ A ∪ B := by
      rw [hall]
      exact mem_biUnion.mpr ⟨e,(mem_sdiff.mp he).1,Sym2.mem_toFinset.mpr hx⟩
    rcases mem_union.mp hu with h1|h2
    · have hc := avCount ends hd hp (T := T) Subset.rfl x B (h x h1)
      have hpos : 0 < (T.filter (fun e => x ∈ ends e)).card :=
        card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hx⟩⟩
      omega
    exact h2
  refine ⟨fun e he => mem_filter.mpr ⟨(mem_sdiff.mp he).1,hv e he⟩,?_⟩
  intro x
  change (T.filter (fun e => x ∈ ends e)).card ≤ 2
  by_cases hx : x ∈ B
  · have hc := avCount ends hd hp (T := T) Subset.rfl x A (fun a ha => by
      obtain ⟨e,he,hh⟩ := h a ha x hx
      exact ⟨e,he,hh.trans Sym2.eq_swap⟩)
    omega
  by_contra! hh
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (T.filter (fun e => x ∈ ends e)).card by omega)
  exact hx (hv e (mem_filter.mp he).1 x (mem_filter.mp he).2)

lemma avSmall (ends : E → Sym2 V) (hn : ∀ e, ¬ (ends e).IsDiag)
    (hd : Disjoint A B) (ha : A.card = 3) (hb : B.card = 5)
    (ht : S \ avSpokes ends S A B ⊆ avInside ends S B)
    (hone : ∀ p ∈ avInside ends S B, ∀ q ∈ avInside ends S B, p = q) :
    ∃ b t, Valid t ∧ S = Block ends S b t := by
  have hex : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ∀ p ∈ avInside ends S B, ends p = s(x,y) := by
    by_cases h : (avInside ends S B).Nonempty
    · obtain ⟨e,he⟩ := h
      obtain ⟨x,hx,y,hy,hxy,h⟩ := avPair (ends e) (mem_filter.mp he).2 (hn e)
      exact ⟨x,hx,y,hy,hxy,fun p hp => by rw [hone p hp e he, h]⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨y,hy,hyx⟩ := exists_mem_ne (show 1 < B.card by omega) x
    exact ⟨x,hx,y,hy,hyx.symm,fun e he => (h ⟨e,he⟩).elim⟩
  obtain ⟨x,hx,y,hy,hxy,hh⟩ := hex
  have h2 : ({x,y} : Finset V).card ≤ 2 := card_le_two
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < B.card by omega)
  simp only [mem_insert,mem_singleton, not_or] at hz'
  have h1 : ∀ a ∈ s(x,y), a ∈ B := by
    intro a ha
    rcases Sym2.mem_iff.mp ha with rfl|rfl <;> assumption
  have h2' : ∀ a ∈ s(y,z), a ∈ B := by
    intro a ha
    rcases Sym2.mem_iff.mp ha with rfl|rfl <;> assumption
  have hne : s(x,y) ≠ s(y,z) := by
    intro h
    rcases Sym2.eq_iff.mp h with h|h
    · exact hxy h.1
    exact hz'.1 h.1.symm
  obtain ⟨b,t,hv,he⟩ := avLayout hd ha hb _ _ h1 h2' (mt Sym2.mk_isDiag_iff.mp hxy)
    (mt Sym2.mk_isDiag_iff.mp (Ne.symm hz'.2)) hne
  refine ⟨b,t,hv,Subset.antisymm ?_ (filter_subset _ _)⟩
  intro e h
  apply mem_filter.mpr
  refine ⟨h,(he _).mpr ?_⟩
  by_cases hs : e ∈ avSpokes ends S A B
  · exact Or.inl (mem_filter.mp hs).2
  exact Or.inr (Or.inl (hh e (ht (mem_sdiff.mpr ⟨h,hs⟩))))

theorem avAll (sol : ∀ b, Sol b)
    (join : ∀ {V E : Type} (ends : E → Sym2 V) (S : Finset E) (L : E → Finset ℕ),
      (∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1) →
      (∀ v : V, (S.filter (fun e => v ∈ ends e)).card ≤ 5) →
      (∀ e ∈ S, (L e).card = 6) →
      ∀ (b : Bool) (p : ℕ → V), Valid p → Sol b → ∀ c : E → ℕ,
      Legal ends (S \ Block ends S b p) L c →
      ((∀ i ∈ es b, ∃ e ∈ S, ends e = imageE p i) ∨ S = Block ends S b p) →
      ∃ d : E → ℕ, Legal ends S L d ∧ ∀ e ∈ S \ Block ends S b p, d e = c e) :
    (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let Legal (T : Finset E) (L : E → Finset ℕ) (c : E → ℕ) : Prop :=
      (∀ e ∈ T, ∀ f ∈ T, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) ∧
      ∀ e ∈ T, c e ∈ L e
    (∀ e, ¬ (ends e).IsDiag) →
    ∀ (S : Finset E) (L : E → Finset ℕ),
      (∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1) →
      (∀ v : V, (S.filter (fun e => v ∈ ends e)).card ≤ 5) →
      (∀ e ∈ S, (L e).card = 6) →
      ∀ A B : Finset V, Disjoint A B → A.card = 3 → B.card = 5 →
        (∀ a ∈ A, ∀ b ∈ B, ∃ e ∈ S, ends e = s(a, b)) →
        let spokes := S.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, ends e = s(a, b))
        let internal := S.filter (fun e => ∀ v ∈ ends e, v ∈ B)
        (∀ p ∈ internal, ∀ q ∈ internal, p ≠ q →
          let outside := S \ insert p (insert q spokes)
          ∀ c : E → ℕ, Legal outside L c →
            ∃ d : E → ℕ, Legal S L d ∧ ∀ e ∈ outside, d e = c e) ∧
        (A ∪ B = S.biUnion (fun e => (ends e).toFinset) → ∃ d : E → ℕ, Legal S L d)) := by
  intro V E _ ends
  dsimp only
  intro hn S L hs hd hl A B hAB ha hb hsp
  have hpair (p : E) (hp : p ∈ avInside ends S B) (q : E) (hq : q ∈ avInside ends S B)
      (hne : p ≠ q) (c : E → ℕ)
      (hc : Legal ends (S \ insert p (insert q (avSpokes ends S A B))) L c) :
      ∃ d : E → ℕ, Legal ends S L d ∧
        ∀ e ∈ S \ insert p (insert q (avSpokes ends S A B)), d e = c e := by
    obtain ⟨b,t,ht,he,hh⟩ := avSetup ends hn hs hAB ha hb hsp p q hp hq hne
    rw [← he] at hc ⊢
    exact join ends S L hs hd hl b t ht (sol b) c hc (.inl hh)
  refine ⟨hpair,?_⟩
  intro hall
  obtain ⟨hsub,hdeg⟩ := avRest ends hd ha hb hsp hall
  by_cases hex : ∃ p ∈ avInside ends S B, ∃ q ∈ avInside ends S B, p ≠ q
  · obtain ⟨p,hp,q,hq,hne⟩ := hex
    let T := S \ insert p (insert q (avSpokes ends S A B))
    have ht : T ⊆ S \ avSpokes ends S A B := by
      intro e he
      obtain ⟨he,hne⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨he,fun h => hne (mem_insert_of_mem (mem_insert_of_mem h))⟩
    obtain ⟨c,hc⟩ := avGreedy ends L T
      (fun x => (card_le_card (filter_subset_filter _ ht)).trans (hdeg x))
      (fun e h => hl e (mem_sdiff.mp h).1)
    obtain ⟨d,hlegal,_⟩ := hpair p hp q hq hne c hc
    exact ⟨d,hlegal⟩
  push Not at hex
  obtain ⟨b,t,hv,he⟩ := avSmall ends hn hAB ha hb hsub hex
  have hzero : Legal ends (S \ Block ends S b t) L (fun _ => 0) := by
    rw [← he,sdiff_self]
    simp [Legal]
  obtain ⟨d,hlegal,_⟩ := join ends S L hs hd hl b t hv (sol b) (fun _ => 0) hzero (.inr he)
  exact ⟨d,hlegal⟩

end avLabel

end PaintW
end

theorem Conjectures.ListEdgeColouring.TwoEdgeExtensionAcrossThreeByFive : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let Legal (T : Finset E) (L : E → Finset ℕ) (c : E → ℕ) : Prop :=
      (∀ e ∈ T, ∀ f ∈ T, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) ∧
      ∀ e ∈ T, c e ∈ L e
    (∀ e, ¬ (ends e).IsDiag) →
    ∀ (S : Finset E) (L : E → Finset ℕ),
      (∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1) →
      (∀ v : V, (S.filter (fun e => v ∈ ends e)).card ≤ 5) →
      (∀ e ∈ S, (L e).card = 6) →
      ∀ A B : Finset V, Disjoint A B → A.card = 3 → B.card = 5 →
        (∀ a ∈ A, ∀ b ∈ B, ∃ e ∈ S, ends e = s(a, b)) →
        let spokes := S.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, ends e = s(a, b))
        let internal := S.filter (fun e => ∀ v ∈ ends e, v ∈ B)
        (∀ p ∈ internal, ∀ q ∈ internal, p ≠ q →
          let outside := S \ insert p (insert q spokes)
          ∀ c : E → ℕ, Legal outside L c →
            ∃ d : E → ℕ, Legal S L d ∧ ∀ e ∈ outside, d e = c e) ∧
        (A ∪ B = S.biUnion (fun e => (ends e).toFinset) → ∃ d : E → ℕ, Legal S L d)) := by
  exact PaintW.avAll PaintW.game PaintW.wsMerge
