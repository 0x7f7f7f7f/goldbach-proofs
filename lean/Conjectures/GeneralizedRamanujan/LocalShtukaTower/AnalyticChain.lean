import Conjectures.GeneralizedRamanujan.LocalShtukaRigidity

/-! EDGE II Appendix A, line 268. Clearing moving poles modulo powers.
The extra order is additive in the nilpotence index, even with repeated legs. -/
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
open PowerSeries
variable {R : Type} [CommRing R]

noncomputable def denominator (legs : List R) : PowerSeries R :=
  (legs.map (fun a => (X : PowerSeries R) - C a)).prod

theorem clear_weighted (n : ℕ) (legs : List R) (c : R)
    (h : ∀ l : List R, l.length = n+1 → (∀ a ∈ l, a ∈ legs) → c*l.prod = 0) :
    denominator legs ∣ C c * X^(legs.length+n) := by
  induction n generalizing legs c with
  | zero =>
    induction legs with
    | nil => simp [denominator]
    | cons a t ih =>
      have hz : c*a = 0 := by simpa using h [a] rfl (by simp)
      have hd := ih (fun l hl hh => h l hl (fun z hz => List.mem_cons_of_mem _ (hh z hz)))
      rw [show denominator (a::t) = (X-C a)*denominator t by simp [denominator]]
      have hc : C c * (X-C a) = C c * X := by rw [mul_sub,← map_mul,hz,map_zero,sub_zero]
      rw [List.length_cons,Nat.add_zero,pow_succ',← mul_assoc,← hc,mul_comm (C c),mul_assoc]
      exact mul_dvd_mul_left _ (by simpa using hd)
  | succ n ih =>
    induction legs with
    | nil => simp [denominator]
    | cons a t ht =>
      have h₁ := ht (fun l hl hh => h l hl (fun z hz => List.mem_cons_of_mem _ (hh z hz)))
      have h₂ := ih (a::t) (c*a) (by
        intro l hl hh
        rw [mul_assoc]
        exact h (a::l) (by simp [hl]) (by
          intro z hz
          rcases List.mem_cons.mp hz with rfl|e
          · simp
          · exact hh _ e))
      have he : C c * X^((a::t).length+(n+1)) =
          (X-C a) * (C c * X^(t.length+(n+1))) + C (c*a) * X^((a::t).length+n) := by
        rw [show (a::t).length + (n+1) = t.length + (n+1) + 1 by simp; omega,
          show (a::t).length + n = t.length + (n+1) by simp; omega,pow_succ',map_mul]
        ring
      rw [he]
      apply dvd_add _ h₂
      rw [show denominator (a::t) = (X-C a)*denominator t by simp [denominator]]
      exact mul_dvd_mul_left _ h₁

theorem clear_denominator (I : Ideal R) (n : ℕ) (hn : I^(n+1) = ⊥) (legs : List R)
    (hl : ∀ a ∈ legs, a ∈ I) : denominator legs ∣ X^(legs.length+n) := by
  rw [← one_mul (X^_ : PowerSeries R),← map_one (C : R →+* PowerSeries R)]
  apply clear_weighted
  intro l he hm
  rw [one_mul]
  have aux (t : List R) (h : ∀ a ∈ t, a ∈ I) : t.prod ∈ I^t.length := by
    induction t with
    | nil => simp
    | cons a t ih =>
      rw [List.prod_cons,List.length_cons,pow_succ']
      exact Ideal.mul_mem_mul (h a (by simp)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
  have ha := aux l (fun a h => hl a (hm a h))
  rw [he,hn] at ha
  exact ha

end ResearchSupport.Defs.Ramanujan.C3.Disc



namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {R S k : Type} [CommRing R] [CommRing S] [Field k] [Algebra k R] [Algebra k S]

abbrev inc (R : Type) [CommRing R] := algebraMap R⟦X⟧ (Punctured R)
def Clears (d : R⟦X⟧) (x : Punctured R) : Prop := ∃ y, inc R d * x = inc R y
def Pole (n : ℕ) (x : Punctured R) := Clears (X^n) x

theorem Clears.of_dvd {a b : R⟦X⟧} {x : Punctured R} (h : Clears a x) (e : a ∣ b) :
    Clears b x := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨c,rfl⟩ := e
  exact ⟨c*y,by rw [mul_comm a,map_mul,mul_assoc,hy,map_mul]⟩

variable {m n : ℕ} {x y : Punctured R}
theorem Pole.mono (h : Pole m x) (e : m ≤ n) : Pole n x :=
  Clears.of_dvd h (pow_dvd_pow _ e)

theorem Pole.mul (h : Pole m x) (g : Pole n y) : Pole (m+n) (x*y) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  refine ⟨u*v,?_⟩
  rw [map_mul,← hu,← hv,pow_add,map_mul]
  ring

theorem Pole.add (h : Pole n x) (g : Pole n y) : Pole n (x+y) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  exact ⟨u+v,by rw [mul_add,hu,hv,map_add]⟩

theorem Pole.change (h : Pole n x) (f : R →ₐ[k] S) : Pole n (punctMap f x) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨discMap f u,?_⟩
  have he := congrArg (punctMap f) hu
  change punctMap f (inclusion k R _ * x) = punctMap f (inclusion k R u) at he
  rw [map_mul,punct_inc,punct_inc,map_pow,show discMap f X = X from PowerSeries.map_X _] at he
  exact he

variable {l : ℕ}
abbrev LoopMatrix (R : Type) [CommRing R] (l : ℕ) := Matrix (Fin l) (Fin l) (Punctured R)
def MatrixPole (n : ℕ) (a : LoopMatrix R l) := ∀ i j, Pole n (a i j)
def Both (n : ℕ) (a : (LoopMatrix R l)ˣ) := MatrixPole n a.val ∧ MatrixPole n (a⁻¹).val

theorem MatrixPole.mul {a b : LoopMatrix R l} (ha : MatrixPole m a) (hb : MatrixPole n b) :
    MatrixPole (m+n) (a*b) := by
  intro i j
  rw [Matrix.mul_apply]
  apply Finset.sum_induction
  · exact fun _ _ => Pole.add
  · exact ⟨0,by rw [mul_zero,map_zero]⟩
  · exact fun u _ => (ha i u).mul (hb u j)

theorem Both.inv {a : (LoopMatrix R l)ˣ} (ha : Both n a) : Both n a⁻¹ :=
  ⟨ha.2,by rw [inv_inv];exact ha.1⟩

theorem Both.mul {a b : (LoopMatrix R l)ˣ} (ha : Both m a) (hb : Both n b) :
    Both (m+n) (a*b) := by
  refine ⟨ha.1.mul hb.1,?_⟩
  rw [mul_inv_rev,add_comm]
  exact hb.2.mul ha.2

theorem Both.mono {a : (LoopMatrix R l)ˣ} (ha : Both m a) (e : m ≤ n) : Both n a :=
  ⟨fun i j => (ha.1 i j).mono e,fun i j => (ha.2 i j).mono e⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
variable {R : Type} [CommRing R] (I : Ideal R)
abbrev Thick (n : ℕ) := R ⧸ (I^(n+1))
def thickIdeal (n : ℕ) : Ideal (Thick I n) := I.map (Ideal.Quotient.mk (I^(n+1)))

theorem thick_nil (n : ℕ) : thickIdeal I n ^ (n+1) = ⊥ := by
  rw [thickIdeal,← Ideal.map_pow,Ideal.map_quotient_self]

variable (k : Type) [Field k] [Fintype k] [Algebra k R]
theorem frob_order (n : ℕ) :
    Ideal.map (FiniteField.frobeniusAlgHom k R) (I^(n / Fintype.card k + 1)) ≤ I^(n+1) := by
  let q := Fintype.card k
  have he : Ideal.map (FiniteField.frobeniusAlgHom k R) I ≤ I ^ q := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact Ideal.pow_mem_pow hx q
  rw [Ideal.map_pow]
  apply le_trans (pow_le_pow_left' he _)
  rw [← pow_mul]
  apply Ideal.pow_le_pow_right
  change n+1 ≤ q * (n/q+1)
  have := Nat.mod_lt n (show 0 < q from Fintype.card_pos)
  have := Nat.div_add_mod n q
  rw [mul_add,mul_one]
  omega

def shrink (n : ℕ) : Thick I (n / Fintype.card k) →ₐ[k] Thick I n :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k (I^(n+1))).comp
    (FiniteField.frobeniusAlgHom k R)) (by
      intro a ha
      rw [AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.map_le_iff_le_comap.mp (frob_order I k n) ha)

theorem shrink_coeff (n : ℕ) (x : R) :
    shrink I k n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (x^Fintype.card k) := rfl

variable {S : Type} [CommRing S] [Algebra k S] {l n : ℕ}
def onMatrix (f : R →ₐ[k] S) : (LoopMatrix R l)ˣ →* (LoopMatrix S l)ˣ :=
  Matrix.GeneralLinearGroup.map (punctMap f).toRingHom

omit [Fintype k] in
theorem Both.change {a : (LoopMatrix R l)ˣ} (h : Both n a) (f : R →ₐ[k] S) :
    Both n (onMatrix k f a) := by
  constructor
  · exact fun i j => (h.1 i j).change f
  · rw [← map_inv]
    exact fun i j => (h.2 i j).change f

end
end ResearchSupport.Defs.Ramanujan.C3.Disc



namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {R : Type} [CommRing R] {l d : ℕ}

theorem finite_pole (x : Punctured R) : ∃ n, Pole n x := by
  obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj (X : PowerSeries R) x
  exact ⟨n,y,by rw [map_pow,mul_comm];exact hy⟩

theorem finite_bound {α : Type} [Finite α] (p : α → ℕ → Prop)
    (mono : ∀ a, Monotone (p a)) (h : ∀ a, ∃ n, p a n) :
    ∃ n, ∀ a, p a n := by
  choose f hf using h
  obtain ⟨n,hn⟩ := (Set.finite_range f).bddAbove
  exact ⟨n,fun a => mono a (hn (Set.mem_range_self a)) (hf a)⟩

theorem matrix_bound (x : LoopMatrix R l) : ∃ n, MatrixPole n x := by
  obtain ⟨n,h⟩ := finite_bound (fun p : Fin l × Fin l => fun n => Pole n (x p.1 p.2))
    (fun _ _ _ e h => h.mono e) (fun _ => finite_pole _)
  exact ⟨n,fun i j => h (i,j)⟩

theorem uniform_bound (x : Fin (d+1) → (LoopMatrix R l)ˣ) : ∃ n, ∀ i, Both n (x i) := by
  apply finite_bound (fun i n => Both n (x i)) (fun _ _ _ e h => h.mono e)
  intro i
  obtain ⟨u,hu⟩ := matrix_bound (x i).val
  obtain ⟨v,hv⟩ := matrix_bound ((x i)⁻¹).val
  exact ⟨max u v,fun i j => (hu i j).mono (le_max_left _ _),
    fun i j => (hv i j).mono (le_max_right _ _)⟩

theorem backwards {a b : Fin d → (LoopMatrix R l)ˣ} {x : Fin (d+1) → (LoopMatrix R l)ˣ}
    {m n : ℕ} (h : CommutesAlong a b x) (ha : ∀ i, Both m (a i))
    (hb : ∀ i, Both m (b i)) (hn : Both n (x (Fin.last d))) (i : Fin (d+1)) :
    Both (n + d*(2*m)) (x i) := by
  suffices hh : ∀ j : Fin (d+1), Both (n + (d-j.val)*(2*m)) (x j) from
    (hh i).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
  intro j
  induction j using Fin.reverseInduction with
  | last => simpa using hn
  | cast j hj =>
    have he : x j.castSucc = (b j)⁻¹ * (x j.succ * a j) := by rw [← h,inv_mul_cancel_left]
    rw [he]
    apply ((hb j).inv.mul (hj.mul (ha j))).mono
    rw [Fin.val_castSucc,Fin.val_succ,show d-j.val = d-(j.val+1)+1 by omega,add_mul]
    omega

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


/-! EDGE II Appendix A, line 268. Linear pole growth on a tower of
nilpotent thickenings. The index n denotes reduction modulo I^(n+1). -/
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
variable {R : Type} [CommRing R] (I : Ideal R) {l d : ℕ}

def MovingBound (n C : ℕ) (u : (LoopMatrix (Thick I n) l)ˣ) : Prop :=
  ∃ legs : List (Thick I n), legs.length ≤ C ∧ (∀ a ∈ legs, a ∈ thickIdeal I n) ∧
    ∀ i j, Clears (denominator legs) (u.val i j) ∧ Clears (denominator legs) ((u⁻¹).val i j)

theorem moving_bound {n C : ℕ} {u : (LoopMatrix (Thick I n) l)ˣ}
    (h : MovingBound I n C u) : Both (C+n) u := by
  obtain ⟨legs,hlen,hi,hx⟩ := h
  have he := clear_denominator _ _ (thick_nil I n) legs hi
  apply Both.mono (m := legs.length+n) _ (by omega)
  exact ⟨fun i j => (hx i j).1.of_dvd he,fun i j => (hx i j).2.of_dvd he⟩

theorem growth_step (C d n q D : ℕ) (hq : 2 ≤ q) (hn : 0 < n)
    (hd : 4*d*(C+1) ≤ D) :
    D*(n/q+1) + d*(2*(C+n)) ≤ D*(n+1) := by
  have hdiv : n/q ≤ n/2 := Nat.div_le_div_left hq (by decide)
  have he : 2*(C+n) ≤ 4*(C+1)*(n-n/q) := by
    have hu : 1 ≤ n - n / q := by omega
    have hm := Nat.mul_le_mul_left C hu
    rw [show 4*(C+1)*(n-n/q) = 4*(C*(n-n/q))+4*(n-n/q) by ring]
    omega
  calc
    _ ≤ D*(n/q+1) + d*(4*(C+1)*(n-n/q)) := by gcongr
    _ = D*(n/q+1) + 4*d*(C+1)*(n-n/q) := by ring
    _ ≤ D*(n/q+1) + D*(n-n/q) := by gcongr
    _ = _ := by rw [← mul_add,show n/q+1+(n-n/q)=n+1 by omega]

variable (k : Type) [Field k] [Fintype k] [Algebra k R]
theorem linear_poles (C : ℕ)
    (a b : ∀ n : ℕ, Fin d → (LoopMatrix (Thick I n) l)ˣ)
    (x : ∀ n : ℕ, Fin (d+1) → (LoopMatrix (Thick I n) l)ˣ)
    (ha : ∀ n i, MovingBound I n C (a n i))
    (hb : ∀ n i, MovingBound I n C (b n i))
    (hx : ∀ n, CommutesAlong (a n) (b n) (x n))
    (hend : ∀ n, x n (Fin.last d) = onMatrix k (shrink I k n) (x (n / Fintype.card k) 0)) :
    ∃ D : ℕ, 0 < D ∧ ∀ n i, Both (D*(n+1)) (x n i) := by
  obtain ⟨m,hm⟩ := uniform_bound (x 0)
  let D := m + 4*d*(C+1) + 1
  refine ⟨D,by unfold D;omega,?_⟩
  have hq : 2 ≤ Fintype.card k := Fintype.one_lt_card
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i
    by_cases hn : n = 0
    · subst n
      apply (hm i).mono
      simp [D]
      omega
    have lt := Nat.div_lt_self (show 0 < n by omega) (show 1 < Fintype.card k from hq)
    have hlast : Both (D*(n/Fintype.card k+1)) (x n (Fin.last d)) := by
      rw [hend]
      exact Both.change k (ih _ lt 0) _
    exact (backwards (hx n) (fun j => moving_bound I (ha n j))
      (fun j => moving_bound I (hb n j)) hlast i).mono
      (growth_step C d n _ D hq (by omega) (by unfold D;omega))

end
end ResearchSupport.Defs.Ramanujan.C3.Disc



namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {R S k : Type} [CommRing R] [CommRing S]

theorem presentation (x : Punctured R) : ∃ n : ℕ, ∃ f, inc R (X^n) * x = inc R f :=
  finite_pole x

/-- Coefficient at z^(-h), also defined at h = 0. -/
def negative (h : ℕ) (x : Punctured R) : R :=
  coeff (presentation x).choose (X^h * (presentation x).choose_spec.choose)

theorem negative_eq (h n : ℕ) (x : Punctured R) (f : R⟦X⟧)
    (hf : inc R (X^n) * x = inc R f) :
    negative h x = coeff n (X^h * f) := by
  let m := (presentation x).choose
  let g := (presentation x).choose_spec.choose
  have hg : inc R (X^m) * x = inc R g := (presentation x).choose_spec.choose_spec
  have he : X^n * g = X^m * f := by
    apply punctured_injective
    change inc R _ = inc R _
    rw [map_mul,map_mul,← hf,← hg]
    ring
  change coeff m (X^h * g) = _
  rw [← coeff_X_pow_mul (X^h * g) n m,← coeff_X_pow_mul (X^h * f) m n,add_comm m n]
  congr 1
  rw [mul_left_comm _ (X^h),he,mul_left_comm (X^m)]

theorem negative_zero {x : Punctured R} {n h : ℕ} (p : Pole n x) (lt : n < h) :
    negative h x = 0 := by
  obtain ⟨f,hf⟩ := p
  rw [negative_eq h n x f hf]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ f) n lt

theorem negative_change [Field k] [Algebra k R] [Algebra k S] (p : R →ₐ[k] S)
    (x : Punctured R) (h : ℕ) :
    negative h (punctMap p x) = p (negative h x) := by
  obtain ⟨n,f,hf⟩ := presentation x
  have he := congrArg (punctMap p) hf
  change punctMap p (inclusion k R _ * x) = punctMap p (inclusion k R f) at he
  rw [map_mul,punct_inc,punct_inc,map_pow,show discMap p X = X from PowerSeries.map_X _] at he
  rw [negative_eq h n x f hf,negative_eq h n _ (discMap p f) he]
  have hx : discMap p (X^h * f) = X^h * discMap p f := by
    rw [map_mul,map_pow,show discMap p X = X from PowerSeries.map_X _]
  rw [← hx]
  exact coeff_map p.toRingHom n _

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
variable {R : Type} [CommRing R] (I : Ideal R) [IsAdicComplete I R]

theorem lift_coefficients (u : ∀ n : ℕ, Thick I n)
    (hu : ∀ {m n} (e : m ≤ n),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) (Nat.succ_le_succ e)) (u n) = u m) :
    ∃! a : R, ∀ n : ℕ, Ideal.Quotient.mk (I^(n+1)) a = u n := by
  choose x hx using fun n => Ideal.Quotient.mk_surjective (u n)
  let f := fun n : ℕ => x (n-1)
  have he {m n : ℕ} (hmn : m ≤ n) :
      Ideal.Quotient.mk (I^m) (f m) = Ideal.Quotient.mk (I^m) (f n) := by
    cases m with
    | zero => rw [Ideal.Quotient.eq, pow_zero,Ideal.one_eq_top]; trivial
    | succ m =>
      have e : m ≤ n-1 := by omega
      change Ideal.Quotient.mk _ (x m) =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) (Nat.succ_le_succ e))
          (Ideal.Quotient.mk _ (x (n-1)))
      rw [hx,hx,hu e]
  obtain ⟨a,ha⟩ := IsPrecomplete.prec' (I := I) f (fun {_ _} e => by simpa using! he e)
  have h : ∀ n, Ideal.Quotient.mk (I^(n+1)) a = u n := by
    intro n
    have hg : Ideal.Quotient.mk (I^(n+1)) (f (n+1)) = Ideal.Quotient.mk (I^(n+1)) a := by
      simpa using! ha (n+1)
    exact hg.symm.trans (hx n)
  refine ⟨a,h,?_⟩
  intro b hb
  have hh : (fun _ : Unit => b) = fun _ => a :=
    IsHausdorff.StrictMono.funext' I (a := Nat.succ) (fun _ _ hmn => Nat.succ_lt_succ hmn)
      (fun n _ => (hb n).trans (h n).symm)
  exact congrFun hh ()

variable (k : Type) [Field k] [Algebra k R]
def reduceDisc {m n : ℕ} (e : m ≤ n) : Thick I n →ₐ[k] Thick I m :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (Nat.succ_le_succ e))

def CompatibleEntry (x : ∀ n, Punctured (Thick I n)) : Prop :=
  ∀ {m n} (e : m ≤ n), punctMap (reduceDisc I k e) (x n) = x m

theorem negative_lift (x : ∀ n, Punctured (Thick I n)) (hx : CompatibleEntry I k x) (h : ℕ) :
    ∃! a : R, ∀ n : ℕ, Ideal.Quotient.mk (I^(n+1)) a = negative h (x n) := by
  apply lift_coefficients
  intro m n e
  change reduceDisc I k e (negative h (x n)) = _
  rw [← negative_change,hx]

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
variable {R : Type} [CommRing R] (I : Ideal R) {D : ℕ}

theorem negative_order (x : ∀ n, Punctured (Thick I n))
    (p : ∀ n, Pole (D*(n+1)) (x n)) (h : ℕ) (u : R)
    (hu : ∀ n, Ideal.Quotient.mk (I^(n+1)) u = negative h (x n))
    (t : ℕ) (e : D*t < h) : u ∈ I^t := by
  cases t with
  | zero => rw [pow_zero,Ideal.one_eq_top];trivial
  | succ t =>
    rw [← Ideal.Quotient.eq_zero_iff_mem,hu]
    exact negative_zero (p t) e

theorem radius_ineq {a b : ℕ} (e : a*D < b) (N h : ℕ) (hh : b*(D*N+1) ≤ h) :
    D*(a*h/b + N) < h := by
  have hb : 0 < b := by omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
  calc
    b * (D*(a*h/b + N)) = D*(b*(a*h/b)) + b*(D*N) := by ring
    _ ≤ D*(a*h) + b*(D*N) := Nat.add_le_add_right (Nat.mul_le_mul_left D (Nat.mul_div_le _ _)) _
    _ < (a*D+1)*h := by
      rw [mul_add,mul_one] at hh
      rw [add_mul,one_mul,mul_comm a D,mul_assoc]
      omega
    _ ≤ b*h := Nat.mul_le_mul_right h e

def RadialDecay (D : ℕ) (u : ℕ → R) : Prop :=
  (∀ h, u h ∈ I^((h-1)/D)) ∧
  ∀ a b : ℕ, a*D < b → ∀ N : ℕ, ∀ h ≥ b*(D*N+1), u h ∈ I^(a*h/b + N)

variable (k : Type) [Field k] [Algebra k R] [IsAdicComplete I R]

theorem decay (x : ∀ n, Punctured (Thick I n)) (hx : CompatibleEntry I k x)
    (p : ∀ n, Pole (D*(n+1)) (x n)) :
    ∃! u : ℕ → R, (∀ h n, Ideal.Quotient.mk (I^(n+1)) (u h) = negative h (x n)) ∧
      RadialDecay I D u := by
  choose u hu using fun h => (negative_lift I k x hx h).exists
  refine ⟨u,⟨hu,?_,?_⟩,?_⟩
  · intro h
    by_cases hz : h = 0
    · simp [hz,Ideal.one_eq_top]
    apply negative_order I x p h _ (hu h)
    exact lt_of_le_of_lt (Nat.mul_div_le (h-1) D) (by omega)
  · intro a b e N h hh
    exact negative_order I x p h _ (hu h) _ (radius_ineq e N h hh)
  · intro v hv
    funext h
    exact (negative_lift I k x hx h).unique (hv.1 h) (hu h)

end
end ResearchSupport.Defs.Ramanujan.C3.Disc



namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {R : Type} [CommRing R] (I : Ideal R) (k : Type) [Field k] [Fintype k] [Algebra k R]
  (H : Type) [CommRing H] [HopfAlgebra k⟦X⟧ H]

abbrev level (n : ℕ) := Loop k (Thick I n) H
def restriction {m n : ℕ} (e : m ≤ n) : level I k H n →* level I k H m :=
  changeBase (reduceDisc I k e) H

omit [Fintype k] in
theorem restrict_twice {l m n : ℕ} (e : l ≤ m) (f : m ≤ n) (x : level I k H n) :
    restriction I k H e (restriction I k H f x) = restriction I k H (e.trans f) x := by
  unfold restriction
  rw [change_comp]
  have h : (reduceDisc I k e).comp (reduceDisc I k f) = reduceDisc I k (e.trans f) := by
    apply AlgHom.ext
    intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ a
    rfl
  rw [h]

def backToLevel (n : ℕ) : Thick I 0 →ₐ[k] Thick I n :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k (I^(n+1))).comp (coeffPower k R n)) (by
    intro x hx
    rw [AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem,power_apply]
    rw [pow_one] at hx
    have le : n+1 ≤ Fintype.card k ^ n := Nat.lt_pow_self Fintype.one_lt_card
    exact Ideal.pow_le_pow_right le (Ideal.pow_mem_pow hx _))

theorem back_restrict (n : ℕ) :
    (backToLevel I k n).comp (reduceDisc I k (Nat.zero_le n)) = coeffPower k (Thick I n) n := by
  apply AlgHom.ext
  intro a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ a
  change Ideal.Quotient.mkₐ k _ (coeffPower k R n x) = _
  rw [power_apply,power_apply,map_pow]

theorem restrict_back (n : ℕ) :
    (reduceDisc I k (Nat.zero_le n)).comp (backToLevel I k n) = coeffPower k (Thick I 0) n := by
  apply AlgHom.ext
  intro a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ a
  change Ideal.Quotient.mkₐ k (I^(0+1)) (coeffPower k R n x) = _
  rw [power_apply,power_apply,map_pow]

abbrev twist (n : ℕ) := τ k (Thick I n) H

theorem lift_to_level (n : ℕ) (a b : level I k H n) (y : level I k H 0)
    (hy : IsQuasi (twist I k H 0) (restriction I k H (Nat.zero_le n) a)
      (restriction I k H (Nat.zero_le n) b) y) :
    ∃! x, IsQuasi (twist I k H n) a b x ∧ restriction I k H (Nat.zero_le n) x = y := by
  apply quasi_unique_lift _ _ _ a b (τ_natural (reduceDisc I k (Nat.zero_le n)) H) n _ _ y hy
  · intro x z hx
    have e := congrArg (changeBase (backToLevel I k n) H) hx
    rw [change_comp,change_comp,back_restrict,power_base,power_base] at e
    exact e
  · intro u
    refine ⟨changeBase (backToLevel I k n) H u,?_⟩
    rw [change_comp,restrict_back,power_base]

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {R : Type} [CommRing R] (I : Ideal R) (k : Type) [Field k] [Fintype k] [Algebra k R]
  (H : Type) [CommRing H] [HopfAlgebra k⟦X⟧ H] {d : ℕ}

def Coherent (a : ∀ n : ℕ, Fin d → level I k H n) : Prop :=
  ∀ {m n} (e : m ≤ n) i, restriction I k H e (a n i) = a m i

variable {I k H} {a b : ∀ n : ℕ, Fin d → level I k H n}
  (ha : Coherent I k H a) (hb : Coherent I k H b)
  {y : Fin (d+1) → level I k H 0}
  (hy : IsChainQuasi (twist I k H 0) (a 0) (b 0) y)
include ha hb

theorem restrict_quasi {m n : ℕ} (e : m ≤ n) (x : Fin (d+1) → level I k H n)
    (hx : IsChainQuasi (twist I k H n) (a n) (b n) x) :
    IsChainQuasi (twist I k H m) (a m) (b m) (restriction I k H e ∘ x) := by
  constructor
  · intro i
    have h := congrArg (restriction I k H e) (hx.1 i)
    rw [map_mul,map_mul,ha e,hb e] at h
    exact h
  · simp only [Function.comp_apply,hx.2]
    exact τ_natural _ _ _

include hy
theorem lift_chain_level (n : ℕ) :
    ∃! x, IsChainQuasi (twist I k H n) (a n) (b n) x ∧
      restriction I k H (Nat.zero_le n) ∘ x = y := by
  let r := restriction I k H (Nat.zero_le n)
  have he : IsChainQuasi (twist I k H 0) (r ∘ a n) (r ∘ b n) y := by
    have ea : r ∘ a n = a 0 := funext (ha (Nat.zero_le n))
    have eb : r ∘ b n = b 0 := funext (hb (Nat.zero_le n))
    rw [ea,eb]
    exact hy
  rw [chain_total,travel_map,travel_map] at he
  obtain ⟨g,⟨hg,hr⟩,hu⟩ := lift_to_level I k H n _ _ _ he.2
  refine ⟨propagate (a n) (b n) g,⟨?_,?_⟩,?_⟩
  · rw [chain_total,propagate_zero]
    exact ⟨propagate_commutes _ _ _,hg⟩
  · funext i
    change r (propagate (a n) (b n) g i) = y i
    rw [congrFun (chain_formula he.1) i]
    unfold propagate
    rw [travel_map,travel_map,map_mul,map_mul,map_inv,show r g = y 0 from hr]
  · rintro x ⟨hx,hxy⟩
    rw [chain_total] at hx
    rw [chain_formula hx.1,hu (x 0) ⟨hx.2,congrFun hxy 0⟩]

theorem lift_chain_tower :
    ∃! x : ∀ n, Fin (d+1) → level I k H n, Coherent I k H x ∧ x 0 = y ∧
      ∀ n, IsChainQuasi (twist I k H n) (a n) (b n) (x n) := by
  choose x hx using fun n => (lift_chain_level ha hb hy n).exists
  have hc : Coherent I k H x := by
    intro m n e i
    have h : restriction I k H e ∘ x n = x m := by
      apply (lift_chain_level ha hb hy m).unique _ (hx m)
      refine ⟨restrict_quasi ha hb e _ (hx n).1,?_⟩
      funext j
      exact (restrict_twice I k H (Nat.zero_le m) e (x n j)).trans (congrFun (hx n).2 j)
    exact congrFun h i
  have h0 : x 0 = y := (funext (hc (Nat.zero_le 0))).symm.trans (hx 0).2
  refine ⟨x,⟨hc,h0,fun n => (hx n).1⟩,?_⟩
  rintro z ⟨hz,h0z,hq⟩
  funext n
  exact (lift_chain_level ha hb hy n).unique ⟨hq n,(funext (hz (Nat.zero_le n))).trans h0z⟩ (hx n)

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries

/-- An integral representation specified by its action on points of every
algebra over the disc, with compatibility on all algebra morphisms. -/
structure DiscRepresentation (k H : Type) [Field k] [CommRing H]
    [HopfAlgebra k⟦X⟧ H] (l : ℕ) where
  act : ∀ (A : Type) [CommRing A] [Algebra k⟦X⟧ A],
    Points k⟦X⟧ H A →* Matrix.GeneralLinearGroup (Fin l) A
  natural : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra k⟦X⟧ A] [Algebra k⟦X⟧ B]
    (f : A →ₐ[k⟦X⟧] B) (x : Points k⟦X⟧ H A),
    act B (extend H f x) = Matrix.GeneralLinearGroup.map f.toRingHom (act A x)

variable {R : Type} [CommRing R] {I : Ideal R} {k : Type} [Field k] [Algebra k R]
  {H : Type} [CommRing H] [HopfAlgebra k⟦X⟧ H] {l d : ℕ}
  (ρ : DiscRepresentation k H l)

def inMatrix (a : ∀ n : ℕ, Fin d → level I k H n) (n : ℕ) (i : Fin d) :
    (LoopMatrix (Thick I n) l)ˣ := ρ.act _ (a n i)

theorem coherent_matrix {a : ∀ n : ℕ, Fin d → level I k H n} (ha : Coherent I k H a)
    {m n : ℕ} (e : m ≤ n) (i : Fin d) :
    onMatrix k (reduceDisc I k e) (inMatrix ρ a n i) = inMatrix ρ a m i := by
  exact (ρ.natural (punctMap (reduceDisc I k e)) (a n i)).symm.trans
    (congrArg (ρ.act _) (ha e i))

variable [Fintype k]
theorem shrink_reduction (n : ℕ) :
    (shrink I k n).comp (reduceDisc I k (Nat.div_le_self n (Fintype.card k))) =
      FiniteField.frobeniusAlgHom k (Thick I n) := by
  apply AlgHom.ext
  intro u
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ u
  exact map_pow (Ideal.Quotient.mkₐ k (I^(n+1))) x (Fintype.card k)

variable {a b : ∀ n : ℕ, Fin d → level I k H n}
  {x : ∀ n : ℕ, Fin (d+1) → level I k H n}

theorem end_matrix (hc : Coherent I k H x)
    (hx : ∀ n, IsChainQuasi (twist I k H n) (a n) (b n) (x n)) (n : ℕ) :
    inMatrix ρ x n (Fin.last d) =
      onMatrix k (shrink I k n) (inMatrix ρ x (n / Fintype.card k) 0) := by
  unfold inMatrix onMatrix
  rw [(hx n).2,← ρ.natural]
  apply congrArg (ρ.act _)
  rw [← hc (Nat.div_le_self n (Fintype.card k)) 0]
  change τ _ _ _ _ = changeBase _ _ (changeBase _ _ _)
  rw [change_comp,shrink_reduction,frob_base]

theorem matrix_growth {C : ℕ}
    (ha : ∀ n i, MovingBound I n C (inMatrix ρ a n i))
    (hb : ∀ n i, MovingBound I n C (inMatrix ρ b n i))
    (hc : Coherent I k H x)
    (hx : ∀ n, IsChainQuasi (twist I k H n) (a n) (b n) (x n)) :
    ∃ D : ℕ, 0 < D ∧ ∀ n i, Both (D*(n+1)) (inMatrix ρ x n i) := by
  refine linear_poles I k C _ _ _ ha hb ?_ (end_matrix ρ hc hx)
  intro n i
  have he := congrArg (ρ.act _) ((hx n).1 i)
  rw [map_mul,map_mul] at he
  exact he

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {R : Type} [CommRing R] {I : Ideal R} {k : Type} [Field k] [Algebra k R]
  {H : Type} [CommRing H] [HopfAlgebra k⟦X⟧ H] {l d : ℕ}
  (ρ : DiscRepresentation k H l)

def matrixEntry (x : ∀ n, Fin d → level I k H n)
    (i : Fin d) (inv : Bool) (u v : Fin l) (n : ℕ) : Punctured (Thick I n) :=
  if inv then ((inMatrix ρ x n i)⁻¹).val u v else (inMatrix ρ x n i).val u v

theorem coherent_entry {x : ∀ n, Fin d → level I k H n} (hc : Coherent I k H x)
    (i : Fin d) (inv : Bool) (u v : Fin l) :
    CompatibleEntry I k (matrixEntry ρ x i inv u v) := by
  intro m n e
  have he := coherent_matrix ρ hc e i
  cases inv with
  | false => exact congrArg (fun z => z.val u v) he
  | true =>
    have ht := congrArg (fun z => z⁻¹) he
    rw [← map_inv] at ht
    exact congrArg (fun z => z.val u v) ht

variable [Fintype k] [IsAdicComplete I R]
  {a b : ∀ n : ℕ, Fin d → level I k H n}
  {y : Fin (d+1) → level I k H 0}

theorem analytic_chain_lift {C : ℕ}
    (ca : Coherent I k H a) (cb : Coherent I k H b)
    (ha : ∀ n i, MovingBound I n C (inMatrix ρ a n i))
    (hb : ∀ n i, MovingBound I n C (inMatrix ρ b n i))
    (hy : IsChainQuasi (twist I k H 0) (a 0) (b 0) y) :
    ∃! x : ∀ n, Fin (d+1) → level I k H n, Coherent I k H x ∧ x 0 = y ∧
      (∀ n, IsChainQuasi (twist I k H n) (a n) (b n) (x n)) ∧
      ∃ D : ℕ, 0 < D ∧ (∀ n i, Both (D*(n+1)) (inMatrix ρ x n i)) ∧
        ∀ i inv u v, ∃! f : ℕ → R,
          (∀ h n, Ideal.Quotient.mk (I^(n+1)) (f h) = negative h (matrixEntry ρ x i inv u v n)) ∧
          RadialDecay I D f := by
  obtain ⟨x,⟨hc,he,hx⟩,hu⟩ := lift_chain_tower ca cb hy
  obtain ⟨D,hd,hp⟩ := matrix_growth ρ ha hb hc hx
  refine ⟨x,⟨hc,he,hx,D,hd,hp,?_⟩,?_⟩
  · intro i inv u v
    apply decay I k _ (coherent_entry ρ hc i inv u v)
    intro n
    cases inv with
    | false => exact (hp n i).1 u v
    | true => exact (hp n i).2 u v
  · rintro z ⟨hz,he',hz',_⟩
    exact hu z ⟨hz,he',hz'⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Disc
