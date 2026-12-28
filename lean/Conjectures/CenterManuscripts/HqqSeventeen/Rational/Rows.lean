import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Readout

-- Rational.Integer.Engine
section

/-!
Polynomial synthesis on signed indexed trajectories. The given
parameter t is the half-trace in Binding.coefficient. The value s is
never a polynomial variable. Every use of s is justified by a reduced
slow expression or the fixed progression for H.
-/

namespace Hqq17.Window

open Lucas Terminal MvPolynomial

structure Input where
  t : ℤ
  h : ℤ
  x : ℤ
  l : ℤ
  s : ℤ
  w : ℤ

namespace Input

abbrev Base := Unit ⊕ Fin 3

def base (i : Input) := Sum.elim (fun _ : Unit => i.t) ![i.h,i.x,i.l]
def slow (A : ℤ) (i : Input) := atRoot i.base (T A i.s)
def fast (A : ℤ) (i : Input) := atRoot (i.slow A) i.w
def lock (A M : ℤ) (i : Input) := D A i.s = 1+M*i.h

end Input

def PolyOn {σ : Type} (A M : ℤ) (z : Input → σ → ℤ) (u : Input → ℤ) : Prop :=
  ∃ p : Terminal.Poly σ, ∀ i, i.lock A M → eval (z i) p = u i

abbrev First (A M : ℤ) := PolyOn A M (Input.slow A)
abbrev Second (A M : ℤ) := PolyOn A M (Input.fast A)

namespace PolyOn

variable {σ : Type} {A M : ℤ} {z : Input → σ → ℤ} {u v : Input → ℤ}

theorem const (a : ℤ) : PolyOn A M z (fun _ => a) :=
  ⟨C a,fun _ _ => by simp⟩

theorem variableAt (j : σ) : PolyOn A M z (fun i => z i j) :=
  ⟨X j,fun _ _ => by simp⟩

theorem add (hu : PolyOn A M z u) (hv : PolyOn A M z v) :
    PolyOn A M z (fun i => u i+v i) := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨q,hq⟩ := hv
  exact ⟨p+q,fun i h => by rw [map_add,hp _ h,hq _ h]⟩

theorem sub (hu : PolyOn A M z u) (hv : PolyOn A M z v) :
    PolyOn A M z (fun i => u i-v i) := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨q,hq⟩ := hv
  exact ⟨p-q,fun i h => by rw [map_sub,hp _ h,hq _ h]⟩

theorem mul (hu : PolyOn A M z u) (hv : PolyOn A M z v) :
    PolyOn A M z (fun i => u i*v i) := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨q,hq⟩ := hv
  exact ⟨p*q,fun i h => by rw [map_mul,hp _ h,hq _ h]⟩

theorem pow (hu : PolyOn A M z u) (n : ℕ) :
    PolyOn A M z (fun i => u i^n) := by
  obtain ⟨p,hp⟩ := hu
  exact ⟨p^n,fun i h => by rw [map_pow,hp _ h]⟩

theorem post (hu : PolyOn A M z u) (p : Polynomial ℤ) :
    PolyOn A M z (fun i => p.eval (u i)) := by
  obtain ⟨q,hq⟩ := hu
  exact ⟨insertPoly q p,fun i h => by rw [eval_insert,hq _ h]⟩

theorem sum {ι : Type} (s : Finset ι) (f : ι → Input → ℤ)
    (h : ∀ j ∈ s, PolyOn A M z (f j)) :
    PolyOn A M z (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact const _
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem product {ι : Type} (s : Finset ι) (f : ι → Input → ℤ)
    (h : ∀ j ∈ s, PolyOn A M z (f j)) :
    PolyOn A M z (fun i => ∏ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty];exact const _
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem lift (hu : First A M u) : Second A M u := by
  obtain ⟨p,hp⟩ := hu
  refine ⟨rename Sum.inl p,fun i h => ?_⟩
  rw [eval_rename]
  exact hp i h

theorem input : First A M Input.t :=
  variableAt (z := Input.slow A) (.inl (.inl ()))
theorem h : First A M Input.h :=
  variableAt (z := Input.slow A) (.inl (.inr 0))
theorem x : First A M Input.x :=
  variableAt (z := Input.slow A) (.inl (.inr 1))
theorem l : First A M Input.l :=
  variableAt (z := Input.slow A) (.inl (.inr 2))
theorem y : First A M (fun i => T A i.s) :=
  variableAt (z := Input.slow A) (.inr ())
theorem w : Second A M Input.w :=
  variableAt (z := Input.fast A) (.inr ())

theorem slow : First A M (fun i => D A i.s) := by
  obtain ⟨p,hp⟩ := (show First A M (fun i => 1+M*i.h) from
    (const 1).add ((const M).mul h))
  exact ⟨p,fun i hi => (hp _ hi).trans hi.symm⟩

theorem reduced {r : ℤ → ℤ} (hr : Reduced A r) :
    First A M (fun i => r i.s) := by
  obtain ⟨p,q,hq⟩ := hr
  simp only [hq]
  exact (slow.post p).add ((slow.post q).mul y)

theorem pair (hu : PolyOn A M z u) (k : ℤ) :
    PolyOn A M z (fun i => T (u i) k) ∧ PolyOn A M z (fun i => D (u i) k) := by
  obtain ⟨p,q,hq⟩ := polynomials k
  simp only [← (hq _).1,← (hq _).2]
  exact ⟨hu.post p,hu.post q⟩

theorem translated {b : ℤ} (hu : Second A M u) (k : ℤ) :
    Second A M (fun i => translatedD A k b (u i) i.w) :=
  ((w.pair k).1.mul (const (D A b))).add ((hu.mul (w.pair k).2).mul (const (T A b)))

theorem doubled (hu : PolyOn A M z u) (k : ℕ) :
    PolyOn A M z (fun i => phi A (u i) k) := by
  induction k with
  | zero => exact (const 1).add ((const (2*delta A)).mul (hu.pow 2))
  | succ k ih => exact ((const 2).mul (ih.pow 2)).sub (const 1)

end PolyOn

/-- Every numerical function built on the two kinds of trajectories
can now be used in a terminal chart. Only the indexed equalities are
needed; off-trajectory branch regularity is supplied by chart_of_supports. -/
theorem express {A : ℕ} (ha : 1 < A) (ha₄ : (A:ℤ) ≡ 1 [ZMOD 4])
    (ha₆ : (A:ℤ) ≡ 3 [ZMOD 6]) {M : ℤ} (hM : 6 ∣ M)
    {β : Type} [Fintype β] (sign g : Input → ℤ)
    (hs : First A M sign) (hg : First A M g)
    (d : β → ℤ → ℤ) (hd : ∀ j, Reduced A (d j))
    (hu : ∀ j, IsCoprime 12 (d j 1))
    (hp : ∀ h s : ℤ, D A s = 1+M*h →
      Pairwise (fun i j => IsCoprime (d i s) (d j s)))
    (test : β → Input → ℤ) (ht : ∀ j, Second A M (test j)) :
    ∃ p : Presentation Unit, ∀ t : ℤ, p.Regular (fun _ => t) ∧
      (p.Accepts (fun _ => t) ↔ ∃ i : Input, i.t = t ∧ i.lock A M ∧
        i.w^2 = g i ∧ 0 ≤ sign i ∧ i.w ≡ 1 [ZMOD 3] ∧ ∀ j, d j i.s ∣ test j i) := by
  classical
  let H : Terminal.Poly Input.Base := 1+C M*X (.inr 0)
  have hH (v : Input.Base → ℤ) : eval v H = 1+M*v (.inr 0) := by simp [H]
  have hh (v : Input.Base → ℤ) : eval v H ≡ 1 [ZMOD 6] := by
    rw [hH,Int.modEq_comm,Int.modEq_iff_dvd,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left hM _
  obtain ⟨ps,hs⟩ := hs
  obtain ⟨pg,hg⟩ := hg
  unfold Second PolyOn at ht
  choose pt ht using ht
  obtain ⟨p,hp⟩ := chart_of_supports ha ha₄ ha₆ H hh ps pg d hd hu
    (fun v s h => hp _ _ (h.trans (hH v))) pt
  refine ⟨p,fun t => ⟨(hp (fun _ => t)).1,?_⟩⟩
  rw [(hp (fun _ => t)).2]
  have he (i : Input) : eval i.base H = 1+M*i.h := hH i.base
  constructor
  · rintro ⟨h,x,l,s,w,hi,hg',hs',hw,ht'⟩
    let i : Input := ⟨t,h,x,l,s,w⟩
    have h₀ : i.lock A M := hi.trans (he i)
    refine ⟨i,rfl,h₀,?_,?_,hw,fun j => ?_⟩
    · rw [← hg i h₀]
      exact hg'
    · rw [← hs i h₀]
      exact hs'
    · rw [← ht j i h₀]
      exact ht' j
  · rintro ⟨i,rfl,hi,hg',hs',hw,ht'⟩
    refine ⟨i.h,i.x,i.l,i.s,i.w,?_,hg'.trans (hg i hi).symm,?_,hw,fun j => ?_⟩
    · exact (show D A i.s = 1+M*i.h from hi).trans (he i).symm
    · exact hs'.trans_eq (hs i hi).symm
    · exact (ht j i hi).symm ▸ ht' j

end Hqq17.Window

/-!
One positive fast Pell base. At an active site we either prescribe the
given half-trace or the doubled trace of the row selected by the
measurement. All inactive sites see the slow base, including at order two.
The inverse denominators are chosen before fixing the slow progression.
-/

namespace Hqq17.Window.Grid

open Lucas Finset

variable {n : ℕ} {β : Type} [Fintype β] [DecidableEq β] (g : Grid n β)
variable {A : ℕ} {Q M : ℤ} {l : ℕ}

theorem inv_family (ha : 1 < A) (ha₃ : 3 ∣ (A:ℤ)) (hq : ∃ k : ℕ, Q = 2^k)
    (hl : 2*g.cap+2 ≤ l) :
    ∃ C : ℤ, 0 < C ∧ ∀ M : ℤ, C ∣ M →
      ∃ I : β → ℤ → ℤ → ℤ, (∀ j, First A M (fun i => I j i.h i.s)) ∧
        ∀ i : Input, i.lock A M → ∀ j, g.mixed j →
          I j i.h i.s * g.multiplier A Q l i.s j ≡ 1 [ZMOD g.modulus A i.s j] := by
  let J := {j : β // g.mixed j}
  let a (j : J) := (2:ℤ)^((g.site j.val).level-1)
  let b (j : J) := (2:ℤ)^(g.site j.val).depth-2^(g.site j.val).level
  let K (j : J) (s : ℤ) := g.modulus A s j.val
  let z (j : J) (s : ℤ) := g.multiplier A Q l s j.val
  have hK (j : J) (s : ℤ) : K j s = T A (2*a j*s+b j) := by
    have hp : 2 ≤ (g.site j.val).depth := g.positive _ j.property
    have hh : 1 ≤ (g.site j.val).level := by unfold Label.level; omega
    have he : 2*a j = 2^(g.site j.val).level := by
      unfold a
      rw [← pow_succ', Nat.sub_add_cancel hh]
    unfold K b
    rw [g.active j.property,Label.index_eq,he]
  have hk (j : J) : 1 < K j 1 := by
    unfold K
    rw [g.active j.property,Label.index,Scale.parent,sub_self,mul_zero,add_zero,mul_one]
    let d := (g.site j.val).depth
    have ht := T_lower ha (2^d)
    push_cast at ht
    exact lt_of_lt_of_le (one_lt_pow₀ (by exact_mod_cast ha) (by positivity)) ht
  obtain ⟨C,hc,hi⟩ := FixedResidue.simultaneous K z a b hK hk
    (fun j => g.multiplier_residue ha₃ hq hl j.property)
  refine ⟨C,hc,fun M hM => ?_⟩
  obtain ⟨p,v,hv,hp⟩ := hi M hM
  let I (j : β) (x s : ℤ) :=
    if h : g.mixed j then (p ⟨j,h⟩).eval x*v ⟨j,h⟩ s else 0
  refine ⟨I,fun j => ?_,fun i hi j hj => ?_⟩
  · by_cases h : g.mixed j
    · simp only [I,dite_eq_left h]
      exact (PolyOn.h.post (p ⟨j,h⟩)).mul (PolyOn.reduced (hv ⟨j,h⟩))
    · simp only [I,dite_eq_right h]
      exact PolyOn.const _
  · simp only [I,dite_eq_left hj]
    exact hp i.h i.s hi ⟨j,hj⟩

omit [Fintype β] [DecidableEq β] in
theorem B_reduced (A : ℤ) (l : ℕ) : Reduced A (g.B A l) :=
  Reduced.product univ (fun i s => g.N A l s i) (fun i _ => ((g.row l i).reduced A).1)

omit [Fintype β] [DecidableEq β] in
theorem B_pos (ha : 1 < A) (l : ℕ) (s : ℤ) : 0 < g.B A l s :=
  prod_pos fun _ _ => T_pos ha _

omit [Fintype β] [DecidableEq β] in
theorem B_three (ha₃ : 3 ∣ (A:ℤ)) (hl : 2*g.cap+2 ≤ l) (s : ℤ) :
    g.B A l s ≡ 1 [ZMOD 3] := by
  apply Program.prod_one
  intro i
  have hp := g.shallow i
  have he : l-g.order i = l-g.order i-2+2 := by omega
  unfold N row Label.index
  dsimp only
  rw [he]
  exact Depth.trace_three ha₃ _ _

def gain (A : ℤ) (l : ℕ) (s : ℤ) (j : β) :=
  Program.G (g.B A l s) (2^n) (g.modulus A s) j

theorem gain_reduced (A : ℤ) (l : ℕ) (j : β) :
    Reduced A (fun s => g.gain A l s j) :=
  ((Reduced.const (2^n)).mul (g.B_reduced A l)).mul
    (Reduced.product (univ.erase j) (fun k s => g.modulus A s k) (fun k _ => g.reduced A k))

theorem value_first (Y : β → Input → ℤ) (hy : ∀ j, First A M (Y j)) (Q : ℤ) (l : ℕ) :
    First A M (fun i => Program.value A Q (g.B A l i.s) (2^n)
      (g.modulus A i.s) (fun j => Y j i)) := by
  have hb : First A M (fun i => A+Q*g.B A l i.s*(∏ j, g.modulus A i.s j)) :=
    (PolyOn.const A).add (((PolyOn.const Q).mul (PolyOn.reduced (g.B_reduced A l))).mul
      (PolyOn.reduced (Reduced.product univ (fun j s => g.modulus A s j)
        (fun j _ => g.reduced A j))))
  refine hb.add (PolyOn.sum univ (fun j i => 3*Q*g.gain A l i.s j *
    boosted (g.modulus A i.s j) (Y j i)) ?_)
  intro j _
  exact ((PolyOn.const (3*Q)).mul (PolyOn.reduced (g.gain_reduced A l j))).mul
    ((hy j).add ((PolyOn.reduced (g.reduced A j)).mul
      (((hy j).pow 2).add (PolyOn.const 1))))

/-- The specification used by the numerical decoding. In particular the
base has no dependence on the fast winding beyond E. -/
structure Based (A Q : ℤ) (l : ℕ) (pin : β → Bool) (t s E F : ℤ) : Prop where
  positive : 1 < F
  main : ∀ i, F ≡ A [ZMOD g.N A l s i]
  dyadic : F ≡ 1 [ZMOD Q]
  three : F ≡ 1 [ZMOD 3]
  inactive : ∀ j, ¬g.mixed j → F ≡ A [ZMOD g.modulus A s j]
  pinned : ∀ j, g.mixed j → pin j → F ≡ t [ZMOD g.modulus A s j]
  product : ∀ j, g.mixed j → ¬pin j → ∀ r : ℤ,
    E ≡ g.gain A l s j * D A r [ZMOD g.modulus A s j] →
    F ≡ T A (2*r) [ZMOD g.modulus A s j]

theorem program (ha : 1 < A) (ha₃ : 3 ∣ (A:ℤ)) (hq : ∃ k : ℕ, Q = 2^k)
    (hq₃ : Q ≡ 1 [ZMOD 3]) (haq : (A:ℤ) ≡ 1 [ZMOD Q])
    (hl : 2*g.cap+2 ≤ l) (pin : β → Bool) :
    ∃ C : ℤ, 0 < C ∧ ∀ M : ℤ, C ∣ M →
      ∃ F : ℤ → ℤ → ℤ → ℤ → ℤ,
        (∀ E : Input → ℤ, First A M E → First A M (fun i => F i.t i.h i.s (E i))) ∧
        ∀ t h s E : ℤ, D A s = 1+M*h → Odd s → g.Based A Q l pin t s E (F t h s E) := by
  obtain ⟨C,hc,hC⟩ := g.inv_family ha ha₃ hq hl
  have hQ : 0 < Q := by obtain ⟨k,rfl⟩ := hq; positivity
  refine ⟨C,hc,fun M hM => ?_⟩
  obtain ⟨I,hi,hu⟩ := hC M hM
  let Y (t h s E : ℤ) (j : β) : ℤ :=
    if g.mixed j then
      if pin j then I j h s*(t-A) else programmed A (3*Q) (I j h s) E
    else 0
  let F (t h s E : ℤ) :=
    Program.value A Q (g.B A l s) (2^n) (g.modulus A s) (Y t h s E)
  refine ⟨F,fun E he => ?_, fun t h s E hs ho => ?_⟩
  · refine g.value_first (fun j i => Y i.t i.h i.s (E i) j) ?_ Q l
    intro j
    by_cases hm : g.mixed j
    · by_cases hp : pin j
      · simp only [Y,ite_eq_left hm,ite_eq_left hp]
        exact (hi j).mul (PolyOn.input.sub (PolyOn.const A))
      · simp only [Y,ite_eq_left hm,ite_eq_right hp]
        exact (hi j).mul ((PolyOn.const (1-(A:ℤ))).add
          ((PolyOn.const (2*delta A)).mul ((((PolyOn.const (3*Q)).mul (hi j)).mul he).pow 2)))
    · simp only [Y,ite_eq_right hm]
      exact PolyOn.const _
  have hm : F t h s E ≡ A [ZMOD Q*g.B A l s] :=
    Program.main (g.modulus A s) (Y t h s E)
  have hj (j : β) (hj : g.mixed j) :=
    hu (⟨t,h,0,0,s,0⟩ : Input) hs j hj
  refine ⟨Program.positive (by exact_mod_cast ha) hQ (g.B_pos ha l s)
    (by positivity) (g.modulus_pos ha ho) _,fun i => ?_,
    (hm.of_dvd (dvd_mul_right _ _)).trans haq,
    Program.mod_three ha₃ hq₃ (g.B_three ha₃ hl s) (g.mod_three ha₃ ho) _,
    fun j hn => ?_,fun j hm hp => ?_,fun j hm hp r he => ?_⟩
  · exact hm.of_dvd (dvd_mul_of_dvd_right (dvd_prod_of_mem (g.N A l s) (mem_univ i)) _)
  · exact Program.inactive (i := j) (by simp only [Y,ite_eq_right hn])
  · exact Program.active (i := j) (I := I j h s) (hj j hm)
      (by simp only [Y,ite_eq_left hm,ite_eq_left hp])
  · have hz : Y t h s E j = programmed A (3*Q) (I j h s) E := by
      simp only [Y,ite_eq_left hm,ite_eq_right hp]
    refine (Program.local_read (g.modulus A s) (Y t h s E) j).trans ?_
    have hv : 3*Q*I j h s*E ≡ D A r [ZMOD g.modulus A s j] := by
      refine (he.mul_left (3*Q*I j h s)).trans ?_
      rw [show 3*Q*I j h s*(g.gain A l s j*D A r) =
        I j h s*g.multiplier A Q l s j*D A r by unfold gain multiplier; ring]
      have hh : I j h s*g.multiplier A Q l s j ≡ 1 [ZMOD g.modulus A s j] := hj j hm
      simpa only [one_mul] using hh.mul_right (D A r)
    rw [hz,programmed]
    have hh : I j h s*g.multiplier A Q l s j ≡ 1 [ZMOD g.modulus A s j] := hj j hm
    let z := 1-(A:ℤ)+2*delta A*(3*Q*I j h s*E)^2
    change (A:ℤ)+g.multiplier A Q l s j*(I j h s*z) ≡ _ [ZMOD _]
    rw [show g.multiplier A Q l s j*(I j h s*z) = I j h s*g.multiplier A Q l s j*z by ring]
    refine ((hh.mul_right z).add_left (A:ℤ)).trans ?_
    rw [one_mul]
    refine ((((hv.pow 2).mul_left (2*delta A)).add_left (1-(A:ℤ))).add_left (A:ℤ)).trans ?_
    rw [T_double]
    exact Int.modEq_iff_dvd.mpr ⟨0,by linear_combination 2*pell A r⟩

end Hqq17.Window.Grid

/-!
A single choice of the main slope for *all* read coefficients.
The additive starting index alone depends on the growth constants.
The sign polynomial forces this starting index even for a signed
slow Pell trajectory; in the other direction no sign choice remains.
-/

namespace Hqq17.Window.Grid

open Lucas Finset

variable {n : ℕ} {β : Type} [Fintype β] (g : Grid n β)

def inner := g.cost+1
def outer := g.inner*(2*n+3)+3

def span (l : ℕ) := 2^l-(g.inner+3)
def slack (l : ℕ) := 2^l-g.outer

theorem exists_level : ∃ l : ℕ, 2*g.cap+2 ≤ l ∧ g.outer+1 ≤ 2^l := by
  let l := 2*g.cap+2+g.outer
  exact ⟨l,by unfold l;omega,(show g.outer+1 ≤ l by unfold l;omega).trans
    l.lt_two_pow_self.le⟩

def length (l s : ℕ) (i : Fin n) := ((g.row l i).index s).toNat

omit [Fintype β] in
theorem length_bounds {l s : ℕ} (hl : 2*g.cap+2 ≤ l) (hs : 2^l ≤ s) (i : Fin n) :
    (g.length l s i : ℤ) = (g.row l i).index s ∧
    2^l*s ≤ g.length l s i+s ∧ g.length l s i ≤ 2^l*s := by
  have hp := g.shallow i
  have he : (g.row l i).level = l := by unfold row Label.level; dsimp; omega
  have hi := (g.row l i).index_eq s
  rw [he] at hi
  have h₁ : (2:ℤ)^(g.row l i).depth ≤ 2^l :=
    pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)
  have h₂ : (2:ℤ)^l ≤ (s:ℤ) := by exact_mod_cast hs
  have h₃ : 1 ≤ (2:ℤ)^l := one_le_pow₀ (by decide)
  have h₄ : (2:ℤ)^l ≤ 2^l*(s:ℤ) := le_mul_of_one_le_right (by positivity) (by omega)
  have h₅ : 0 ≤ (2:ℤ)^(g.row l i).depth := by positivity
  have h₆ : 0 ≤ (g.row l i).index s := by omega
  have he' : (g.length l s i : ℤ) = (g.row l i).index s := Int.toNat_of_nonneg h₆
  refine ⟨he',?_,?_⟩
  · have : (2:ℤ)^l*(s:ℤ) ≤ (g.length l s i:ℤ)+s := by omega
    exact_mod_cast this
  · have : (g.length l s i:ℤ) ≤ (2:ℤ)^l*(s:ℤ) := by omega
    exact_mod_cast this

theorem spacing {l s : ℕ} (hl : 2*g.cap+2 ≤ l) (hw : g.outer+1 ≤ 2^l)
    (hs : 2^l ≤ s) :
    g.slack l*s+g.inner*s*(2*n+2) ≤ g.span l*s ∧
    ∀ i, g.inner*s+s+s+g.span l*s ≤ g.length l s i ∧
      g.length l s i ≤ g.outer*s+g.slack l*s ∧ 0 < g.length l s i := by
  have h₀ : 2^l = g.outer+g.slack l := (Nat.add_sub_of_le (by omega : g.outer ≤ 2^l)).symm
  have he : g.outer = g.inner*(2*n+2)+g.inner+3 := by unfold outer; ring
  have h₁ : g.span l = g.slack l+g.inner*(2*n+2) := by unfold span; omega
  have h₂ : (g.inner+3+g.span l)*s = 2^l*s := by congr 1; omega
  have h₃ : g.outer*s+g.slack l*s = 2^l*s := by rw [← Nat.add_mul,← h₀]
  constructor
  · exact le_of_eq (by rw [h₁];ring)
  intro i
  obtain ⟨_,hlo,hhi⟩ := g.length_bounds hl hs i
  rw [Nat.add_mul,Nat.add_mul] at h₂
  omega

def ledger (A l S : ℕ) (V : ℤ → Fin n → ℤ) (t : ℤ) (s : ℕ) : Ledger n :=
  ⟨A,g.length l s,V s,D A s,T A S+t,g.span l*s⟩

def residual (A Q : ℤ) (l : ℕ) (V : ℤ → Fin n → ℤ) (s x k : ℤ) :=
  (1+Q*x)*(∑ i, V s i*other (g.N A l s) i)-g.B A l s*k

def measure (A : ℤ) (l : ℕ) (V : ℤ → Fin n → ℤ) (s : ℤ) (r : Fin n → ℤ) :=
  readSum (g.N A l s) (V s) (fun i => D A (r i))

def testSign (A : ℤ) (l S : ℕ) (t s E : ℤ) :=
  sign A (D A s) (T A S+t) (g.B A l s) (T A ((g.span l:ℤ)*s)) E

theorem ledger_eq {l s : ℕ} (hl : 2*g.cap+2 ≤ l) (hs : 2^l ≤ s)
    (A S : ℕ) (V : ℤ → Fin n → ℤ) (t : ℤ) :
    let z := g.ledger A l S V t s
    z.N = g.N A l s ∧ z.B = g.B A l s ∧
    (∀ Q x k, z.residualValue (1+Q*x) k = g.residual A Q l V s x k) ∧
    (∀ r, z.measure r = g.measure A l V s r) ∧
    ∀ E, z.passes E ↔ 0 ≤ g.testSign A l S t s E := by
  intro z
  have hn : z.N = g.N A l s := by
    funext i
    change T A (g.length l s i) = _
    rw [(g.length_bounds hl hs i).1]
    rfl
  have hb : z.B = g.B A l s := by unfold Ledger.B; rw [hn]; rfl
  refine ⟨hn,hb,fun Q x k => ?_,fun r => ?_,fun E => ?_⟩
  · rw [Ledger.residualValue,hn,hb]; rfl
  · rw [Ledger.measure,hn]; rfl
  · have hm : z.M = T A ((g.span l:ℤ)*s) := by
      change T A (↑(g.span l*s:ℕ)) = _
      rw [Nat.cast_mul]
    rw [Ledger.passes,hb,hm]
    rfl

variable {A l S : ℕ} {V : ℤ → Fin n → ℤ}

/-- The bounds needed to pass between the numerical ledger and the
polynomial sign, at every sufficiently large slow index. -/
structure Margin (A l S : ℕ) (V : ℤ → Fin n → ℤ) : Prop where
  high : 2*g.cap+2 ≤ l
  wide : g.outer+1 ≤ 2^l
  start : 2^l ≤ S
  bound : ∀ s : ℕ, S ≤ s → ∃ c : ℝ, 0 ≤ c ∧ (∀ i, |(V s i:ℝ)| ≤ c) ∧
    4*(1+n*c) ≤ (T A (↑(g.inner*s:ℕ)):ℝ) ∧ (A:ℝ)*(n*c) ≤ T A (↑(g.inner*s:ℕ))

theorem margin (ha : 1 < A) (hl : 2*g.cap+2 ≤ l) (hw : g.outer+1 ≤ 2^l)
    (hv : ∀ i, Growth A g.cost (fun s => V s i)) (R : ℕ) :
    ∃ S : ℕ, R ≤ S ∧ g.Margin A l S V := by
  obtain ⟨S,hS⟩ := Growth.margin ha (fun s => V s) hv
  exact ⟨S+2^l+R,by omega,hl,hw,by omega,fun s hs => hS s (by omega)⟩

theorem cutoff (ha : 1 < A) {t s E : ℤ} (ht : 0 < t)
    (hs : 0 ≤ g.testSign A l S t s E) :
    T A S+t ≤ D A s ∧ ∃ u : ℕ, s = u ∧ S < u := by
  have hp : 0 < g.B A l s := prod_pos fun _ _ => T_pos ha _
  have hh : T A S+t ≤ D A s := by
    by_contra! h
    unfold testSign sign at hs
    exact (not_lt_of_ge hs) (sub_neg.mpr ((mul_neg_of_neg_of_pos
      (sub_neg.mpr h) (pow_pos hp 2)).trans_le (sq_nonneg _)))
  refine ⟨hh,?_⟩
  rcases Int.eq_nat_or_neg s with ⟨u,rfl | rfl⟩
  · refine ⟨u,rfl,(T_mono ha).lt_iff_lt.mp ?_⟩
    have h₁ : T A S < T A u :=
      (lt_of_lt_of_le (lt_add_of_pos_right _ ht) hh).trans (D_lt_T ha _)
    exact_mod_cast h₁
  · rw [D_neg,(nat_pair ha u).2] at hh
    have h₁ := T_pos ha S
    omega

theorem small (ha : 1 < A) (hm : g.Margin A l S V) {t Q F m s : ℤ} (hs : (S:ℤ) ≤ s)
    (hh : T A S+t+1 ≤ D A s) {r : Fin n → ℤ} (hr : ∀ i, |r i| ≤ s)
    (hf : ∀ i, F ≡ (A:ℤ) [ZMOD g.N A l s i])
    (hn : ∀ i, m ≡ r i [ZMOD 4*(g.row l i).index s])
    {x : ℤ} (hx : D F m = 1+Q*x) :
    ∃ k : ℤ, g.residual A Q l V s x k = g.measure A l V s r ∧
      0 ≤ g.testSign A l S t s (g.measure A l V s r) := by
  obtain ⟨u,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ s)
  have hu : S ≤ u := by omega
  have hs' := hm.start.trans hu
  obtain ⟨c,hc,hv,_,ht⟩ := hm.bound u hu
  let z := g.ledger A l S V t u
  obtain ⟨hN,_,hres,hmeas,hpass⟩ := g.ledger_eq hm.high hs' A S V t
  have h₁ : |(z.H:ℝ)| ≤ T z.A u := by
    change |(D A u:ℝ)| ≤ T A u
    have hd : 0 ≤ D A u := by rw [(nat_pair ha u).2];exact Int.natCast_nonneg _
    rw [abs_of_nonneg (by exact_mod_cast hd)]
    exact_mod_cast (D_lt_T ha u).le
  have h₂ : ∀ i, g.inner*u+u+u+z.b ≤ z.L i :=
    fun i => ((g.spacing hm.high hm.wide hs').2 i).1
  have h₃ (i) : (r i).natAbs ≤ u := by
    have h := hr i
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have h₄ (i) : F ≡ (z.A:ℤ) [ZMOD z.N i] := by
    change F ≡ (A:ℤ) [ZMOD (g.ledger A l S V t u).N i]
    rw [hN];exact hf i
  have h₅ (i) : m ≡ r i [ZMOD 4*z.L i] := by
    change m ≡ r i [ZMOD 4*(g.length l u i:ℤ)]
    rw [(g.length_bounds hm.high hs' i).1]
    exact hn i
  obtain ⟨k,hk,hp⟩ := z.forward ha h₁ hh hc ht h₂ hv h₃ h₄ h₅
  rw [hx,hres,hmeas] at hk
  rw [hmeas,hpass] at hp
  exact ⟨k,hk,hp⟩

theorem large (ha : 1 < A) (ha₂ : (A:ℤ) ≡ 1 [ZMOD 2]) (hm : g.Margin A l S V)
    (hd : ∀ s, Odd s → ∀ i, ∃ a : ℤ, V s i = 2^i.val*(2*a+1))
    {t Q F m s : ℤ} (ht : 0 < t) (ho : Odd s)
    (hf : ∀ i, F ≡ (A:ℤ) [ZMOD g.N A l s i]) (hn : Odd m)
    {x k : ℤ} (hx : D F m = 1+Q*x)
    (hp : 0 ≤ g.testSign A l S t s (g.residual A Q l V s x k)) :
    T A S+t ≤ D A s ∧ (S:ℤ) < s ∧
    ∃ r : Fin n → ℤ, g.residual A Q l V s x k = g.measure A l V s r ∧
      ∀ i, Odd (r i) ∧ Fold m ((g.row l i).index s) (r i) ∧ |r i| ≤ g.outer*s := by
  obtain ⟨hh,u,rfl,hu⟩ := g.cutoff ha ht hp
  have hs' := hm.start.trans hu.le
  obtain ⟨c,hc,hv,ht',_⟩ := hm.bound u hu.le
  let z := g.ledger A l S V t u
  obtain ⟨hN,_,hres,hmeas,hpass⟩ := g.ledger_eq hm.high hs' A S V t
  obtain ⟨hb,hL⟩ := g.spacing hm.high hm.wide hs'
  have h₁ (i) : z.b ≤ z.L i := by
    change g.span l*u ≤ g.length l u i
    exact (Nat.le_add_left _ _).trans (hL i).1
  have h₂ (i) : 0 < z.L i := (hL i).2.2
  have h₃ : 1 ≤ z.cutoff := by change 1 ≤ T A S+t;have := T_pos ha S;omega
  have h₄ (i) : F ≡ (z.A:ℤ) [ZMOD z.N i] := by
    change F ≡ (A:ℤ) [ZMOD (g.ledger A l S V t u).N i]
    rw [hN];exact hf i
  have h₅ : z.passes (z.residualValue (D F m) k) := by
    rw [hx,hres,hpass];exact hp
  obtain ⟨_,r,hr,hr'⟩ := z.reverse ha ha₂ hc ht' hb h₁ h₂ hv (hd u ho) h₃ h₄ hn h₅
  rw [hx,hres,hmeas] at hr
  refine ⟨hh,by omega,r,hr,fun i => ?_⟩
  obtain ⟨h₆,h₇,h₈⟩ := hr' i
  have h₉ : (r i).natAbs ≤ g.outer*u :=
    Nat.le_of_add_le_add_right (h₈.trans (hL i).2.1)
  rw [← (g.length_bounds hm.high hs' i).1,Int.abs_eq_natAbs]
  exact ⟨h₆,h₇,by exact_mod_cast h₉⟩

end Hqq17.Window.Grid

/-!
The raw support moduli are required to be disjoint for all signed slow
indices admitted by the chart. We absorb the odd factors of the pairwise
slope differences in the slow Pell lock. A larger, fixed progression
of slow indices is still available to the two cofinal sieves.
-/

namespace Hqq17.Window.Grid

open Finset Lucas

variable {n : ℕ} {β : Type} (g : Grid n β)

def oddPart (c : ℕ) := ∏ i ∈ range c, ((2:ℤ)^(i+1)-1)

theorem oddPart_odd (c : ℕ) : Odd (oddPart c) := by
  induction c with
  | zero => simp [oddPart]
  | succ c ih =>
    rw [oddPart,prod_range_succ]
    exact ih.mul ⟨2^c-1,by rw [pow_succ];ring⟩

theorem diff_dvd {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) (hne : a ≠ b) :
    (2:ℤ)^a-2^b ∣ 2^c*oddPart c := by
  have h (x y : ℕ) (hx : x ≤ c) (hxy : y < x) :
      (2:ℤ)^x-2^y ∣ 2^c*oddPart c := by
    have hd : (2:ℤ)^(x-y)-1 ∣ oddPart c := by
      have hh := dvd_prod_of_mem (fun i : ℕ => (2:ℤ)^(i+1)-1)
        (mem_range.mpr (by omega : x-y-1 < c))
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ x-y)] at hh
    rw [show (2:ℤ)^x-2^y = 2^y*(2^(x-y)-1) by
      rw [mul_sub,← pow_add,Nat.add_sub_of_le hxy.le,mul_one]]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega : y ≤ c)) hd
  rcases lt_or_gt_of_ne hne with h₁ | h₁
  · rw [← neg_sub,neg_dvd]
    exact h b a hb h₁
  · exact h a b ha h₁

theorem slopes {Q : ℤ} (hd : (2:ℤ)^g.cap ∣ Q) {i j : Fin n} (hne : i ≠ j) :
    (2:ℤ)^g.order i-2^g.order j ∣ Q*oddPart g.cap :=
  (diff_dvd (g.shallow i) (g.shallow j) (g.injective.ne hne)).trans (mul_dvd_mul_right hd _)

theorem odd_of_class {Q x : ℤ} (hQ : 2 ∣ Q) (h : x ≡ 1 [ZMOD Q]) : Odd x := by
  obtain ⟨k,hk⟩ := (h.of_dvd hQ).symm.dvd
  exact ⟨k,by omega⟩

structure Locked (A Q M : ℤ) : Prop where
  six : 6 ∣ M
  nonzero : M ≠ 0
  classes : ∀ h s : ℤ, D A s = 1+M*h → s ≡ 1 [ZMOD Q] ∧ Odd s ∧
    Pairwise (fun i j => IsCoprime (g.parent s i) (g.parent s j))

theorem lock {A : ℕ} {C Q : ℤ} (ha : 1 < A) (haq : (A:ℤ) ≡ 1 [ZMOD Q])
    (hQ : ∃ k : ℕ, Q = 2^k) (hq : 2 ∣ Q) (hd : (2:ℤ)^g.cap ∣ Q) (hc : 0 < C) :
    ∃ M : ℤ, C ∣ M ∧ g.Locked A Q M := by
  let L := oddPart g.cap
  have hl : Odd L := oddPart_odd _
  have hn : L ≠ 0 := by obtain ⟨k,hk⟩ := hl;omega
  have hn' : Q ≠ 0 := by obtain ⟨k,rfl⟩ := hQ;positivity
  have hD := D_ne_zero ha (mul_ne_zero hn' hn)
  let M := 6*C*(2*D A (Q*L))
  refine ⟨M,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_,fun h s hs => ?_⟩
  · exact mul_ne_zero (by positivity) (mul_ne_zero (by decide) hD)
  have he : D A s = slow A Q L (6*C*h) := by rw [hs]; unfold M slow;ring
  obtain ⟨h₁,h₂⟩ := slow_reverse ha haq hq hl he
  have hu : IsCoprime Q L := by
    obtain ⟨k,rfl⟩ := hQ
    obtain ⟨z,hz⟩ := hl
    exact (show IsCoprime 2 L from ⟨-z,1,by omega⟩).pow_left
  have hh : s ≡ 1 [ZMOD Q*L] := Int.modEq_iff_dvd.mpr (hu.mul_dvd h₁.dvd h₂.dvd)
  exact ⟨h₁,odd_of_class hq h₁,fun _ _ hij => Scale.parent_pair hh (g.slopes hd hij)⟩

theorem parameters (l : ℕ) :
    ∃ (A : ℕ) (Q : ℤ), 1 < A ∧ (∃ k : ℕ, Q = 2^k) ∧ 4*2^l ∣ Q ∧
      Q ≡ 1 [ZMOD 3] ∧ (A:ℤ) ≡ 1 [ZMOD Q] ∧ (A:ℤ) ≡ 3 [ZMOD 6] := by
  let q := (4:ℕ)^(l+1)
  have h : (q:ℤ) = 2^(2*(l+1)) := by unfold q;push_cast;rw [pow_mul];norm_num
  have hp : (q:ℤ) ≡ 1 [ZMOD 3] := by
    unfold q
    push_cast
    simpa only [one_pow] using (show (4:ℤ) ≡ 1 [ZMOD 3] by decide).pow (l+1)
  have hq : 0 < q := by unfold q;positivity
  refine ⟨1+2*q,q,by omega,⟨_,h⟩,?_,hp,?_,?_⟩
  · rw [h,show (4:ℤ) = 2^2 by decide,← pow_add]
    exact pow_dvd_pow _ (by omega : 2+l ≤ 2*(l+1))
  · exact Int.modEq_iff_dvd.mpr ⟨-2,by push_cast;ring⟩
  · obtain ⟨k,hk⟩ := hp.dvd
    exact Int.modEq_iff_dvd.mpr ⟨k,by push_cast;omega⟩

/-- A larger forward progression enforces every lock, including the
denominator clearing in all mixed interpolation sites. -/
theorem progression {A : ℕ} (ha : 1 < A) {Q M : ℤ} (hm : g.Locked A Q M)
    (hq : 1 < Q) (hd : (2:ℤ)^g.cap ∣ Q) (o : Fin n) (ho : g.order o = 0)
    {m : ℤ} (hmp : 0 < m) :
    ∃ L : ℤ, Scale.Lock o (fun i => (2:ℤ)^g.order i) L Q m ∧ delta A ∣ L ∧
      ∀ s, s ≡ 1 [ZMOD L] → ∃ h : ℤ, D A s = 1+M*h := by
  obtain ⟨z,hz,hM⟩ := Scale.period A M hm.nonzero
  let k := Fintype.card (Scale.Pairs (Fin n))+Fintype.card (Fin n)
  let W := Q*oddPart g.cap
  let L := |W| * m * delta A * (↑(Nat.factorial k):ℤ) * |2*z|
  have hw : W ≠ 0 := by
    obtain ⟨a,ha⟩ := oddPart_odd g.cap
    exact mul_ne_zero (by omega) (by omega)
  have hd' : 0 < delta A := by unfold delta; nlinarith [show 1 < (A:ℤ) by omega]
  have hw' : 0 < |W| := abs_pos.mpr hw
  have hk : 0 < (↑(Nat.factorial k):ℤ) := by exact_mod_cast Nat.factorial_pos k
  have hz' : 0 < |2*z| := abs_pos.mpr (by omega)
  have hL : 0 < L := by unfold L; positivity
  have h₁ : W ∣ L :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (self_dvd_abs _) _) _) _) _
  have h₂ : Q ∣ L := (dvd_mul_right Q _).trans h₁
  have h₃ (p : ℕ) (hp : p.Prime) (hh : p ≤ k) : (p:ℤ) ∣ L := by
    have hh' : (p:ℤ) ∣ (↑(Nat.factorial k):ℤ) := by
      exact_mod_cast Nat.dvd_factorial hp.pos hh
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh' _) _
  refine ⟨L,⟨hq.trans_le (Int.le_of_dvd hL h₂),h₂,?_,hmp.ne',by rw [ho,pow_zero],
    fun i => ?_,fun i j hij => ?_,fun p hp hp' => ?_,fun p hp hp' => ?_⟩,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,fun s hs => ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _
  · exact (pow_dvd_pow _ (g.shallow i)).trans (hd.trans h₂)
  · exact (g.slopes hd hij).trans h₁
  · exact h₃ p hp (hp'.trans (Nat.le_add_right _ _))
  · exact h₃ p hp (hp'.trans (Nat.le_add_left _ _))
  · have h₄ : 2*z ∣ L := dvd_mul_of_dvd_right (self_dvd_abs _) _
    obtain ⟨x,hx⟩ := slow_forward A 1 z s (by rw [one_mul];exact hs.of_dvd h₄)
    obtain ⟨y,hy⟩ := hM
    rw [slow,one_mul,hy] at hx
    exact ⟨2*y*x,by rw [hx];ring⟩

theorem N_unit {A s : ℤ} (hs : Odd s) {l : ℕ} (hl : 2*g.cap+2 ≤ l)
    (j : β) (i : Fin n) : IsCoprime (g.modulus A s j) (g.N A l s i) := by
  have hh := (g.high hl i j).2
  have h : IsCoprime (g.raw A s j) (g.N A l s i) := by
    cases he : g.kind j with
    | ordinary =>
      rw [raw,he]
      exact D_odd_T A _ (g.parent_odd hs _)
    | trace d =>
      simp only [site,he,Depth.exponent] at hh
      rw [raw,he]
      exact distinct_depth A _ _ (g.parent_odd hs _) hh
  unfold modulus
  split
  · exact h
  · exact h.pow_left

end Hqq17.Window.Grid

/-!
Compilation of a finite table of local tests to a terminal presentation.
The forward quantification over E and F is important: it lets the
synchronization lemma use the predicted measurement before choosing X.
Conversely, the two root constraints and the signed short window recover
a folded row vector and the exact same local measurements.
-/

namespace Hqq17.Window.Grid

open Finset Lucas Terminal

variable {n : ℕ} {β : Type} [Fintype β] [DecidableEq β] (g : Grid n β)
variable {A l S : ℕ} {Q M : ℤ}

theorem gain_unit (ha₃ : 3 ∣ (A:ℤ)) (hl : 2*g.cap+2 ≤ l) {s : ℤ} (ho : Odd s)
    (hc : Pairwise (fun i j => IsCoprime (g.parent s i) (g.parent s j))) (j : β) :
    IsCoprime (g.modulus A s j) (g.gain A l s j) := by
  have h₂ : IsCoprime (g.modulus A s j) 2 :=
    (g.raw_unit ha₃ ho j).symm.of_isCoprime_of_dvd_right (by decide)
  have hb : IsCoprime (g.modulus A s j) (g.B A l s) :=
    IsCoprime.prod_right (fun i _ => g.N_unit ho hl j i)
  exact (h₂.pow_right.mul_right hb).mul_right (other_unit _ (g.separated ho A hc) j)

theorem residual_first (Q : ℤ) (l : ℕ) {V : ℤ → Fin n → ℤ}
    (hv : ∀ i, Reduced A (fun s => V s i)) :
    First A M (fun z => g.residual A Q l V z.s z.x z.l) := by
  have h (i : Fin n) : Reduced A (fun s => other (g.N A l s) i) :=
    Reduced.product (univ.erase i) (fun j s => g.N A l s j)
      (fun j _ => ((g.row l j).reduced A).1)
  have hc := Reduced.sum univ (fun i s => V s i*other (g.N A l s) i)
    (fun i _ => (hv i).mul (h i))
  exact (((PolyOn.const 1).add ((PolyOn.const Q).mul PolyOn.x)).mul
    (PolyOn.reduced hc)).sub ((PolyOn.reduced (g.B_reduced A l)).mul PolyOn.l)

theorem sign_first (l S : ℕ) {E : Input → ℤ} (he : First A M E) :
    First A M (fun z => g.testSign A l S z.t z.s (E z)) := by
  have ht : Reduced A (fun s => T A ((g.span l:ℤ)*s)) := by
    simpa only [add_zero] using (Reduced.affine A (g.span l) 0).1
  have hh : First A M (fun z => D A z.s-(T A S+z.t)) :=
    PolyOn.slow.sub ((PolyOn.const (T A S)).add PolyOn.input)
  exact (hh.mul ((PolyOn.reduced (g.B_reduced A l)).pow 2)).sub
    (((((PolyOn.const A).mul PolyOn.slow).mul (PolyOn.reduced ht)).mul he).pow 2)

theorem fast_first {f : Input → ℤ} (hf : First A M f) (Q : ℤ) :
    First A M (fun i => 1+delta (f i)*(1+Q*i.x)^2) :=
  (PolyOn.const 1).add (((hf.pow 2).sub (PolyOn.const 1)).mul
    (((PolyOn.const 1).add ((PolyOn.const Q).mul PolyOn.x)).pow 2))

/-- The four numerical inputs to a local test are s, E, X and W. -/
abbrev TestFn := ℤ → ℤ → ℤ → ℤ → ℤ

def Sample (A : ℤ) (l : ℕ) (w : ℤ → Fin n → β → ℤ) (s : ℤ) (r : Fin n → ℤ) (E : ℤ) :=
  ∀ j, E ≡ g.gain A l s j * ∑ i, w s i j*D A (r i) [ZMOD g.modulus A s j]

def Check (A : ℤ) (f : β → TestFn) (s E F m : ℤ) :=
  ∀ j, g.modulus A s j ∣ f j s E (D F m) (T F m)

structure Realizes (A : ℕ) (Q M : ℤ) (l S : ℕ)
    (w : ℤ → Fin n → β → ℤ) (pin : β → Bool) (f : β → TestFn) (p : Presentation Unit) : Prop where
  regular : ∀ t, p.Regular (fun _ => t)
  forward : ∀ t h s : ℤ, D A s = 1+M*h → (S:ℤ) ≤ s → T A S+t+1 ≤ D A s →
    ∀ r : Fin n → ℤ, (∀ i, |r i| ≤ s) →
      (∀ E F, g.Sample A l w s r E → g.Based A Q l pin t s E F →
        ∃ m : ℤ, m ≡ 1 [ZMOD Q] ∧ (∀ i, m ≡ r i [ZMOD 4*(g.row l i).index s]) ∧
          g.Check A f s E F m) → p.Accepts (fun _ => t)
  reverse : ∀ t : ℤ, 0 < t → p.Accepts (fun _ => t) →
    ∃ (s h E F m : ℤ) (r : Fin n → ℤ), D A s = 1+M*h ∧ (S:ℤ) < s ∧ T A S+t ≤ D A s ∧
      m ≡ 1 [ZMOD Q] ∧ (∀ i, Odd (r i) ∧ Fold m ((g.row l i).index s) (r i) ∧
        |r i| ≤ g.outer*s) ∧ g.Sample A l w s r E ∧ g.Based A Q l pin t s E F ∧
      g.Check A f s E F m

theorem fast_index {F W x Q : ℤ} (hF : 1 < F)
    (ha : F ≡ 1 [ZMOD Q]) (hf : F ≡ 1 [ZMOD 3])
    (hw : W ≡ 1 [ZMOD 3]) (he : W^2 = 1+delta F*(1+Q*x)^2) :
    ∃ m : ℤ, T F m = W ∧ D F m = 1+Q*x ∧ m ≡ 1 [ZMOD Q] := by
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ F)
  exact fast_spec (by omega : 1 < k) ha hf hw he

def Admissible (A Q M : ℤ) (f : β → TestFn) :=
  ∀ E : Input → ℤ, First A M E → ∀ j,
    Second A M (fun i => f j i.s (E i) (1+Q*i.x) i.w)

/-- The lock can be fixed before supplying the actual measurement
weights, lower cutoff and test numerators. -/
theorem compile (ha : 1 < A) (ha₆ : (A:ℤ) ≡ 3 [ZMOD 6]) (haq : (A:ℤ) ≡ 1 [ZMOD Q])
    (hq : ∃ k : ℕ, Q = 2^k) (hq₃ : Q ≡ 1 [ZMOD 3]) (h₄ : 4*2^l ∣ Q)
    (hl : 2*g.cap+2 ≤ l) (hw : g.outer+1 ≤ 2^l) (pin : β → Bool) :
    ∃ M : ℤ, g.Locked A Q M ∧
      ∀ w : ℤ → Fin n → β → ℤ, (∀ i j, Reduced A (fun s => w s i j)) →
        (∀ i j, Growth A g.bound (fun s => w s i j)) →
        ∀ f : β → TestFn, Admissible A Q M f → ∀ R : ℕ, ∃ S : ℕ, R ≤ S ∧
          ∃ p : Presentation Unit, g.Realizes A Q M l S w pin f p := by
  have ha₃ : 3 ∣ (A:ℤ) :=
    (ha₆.of_dvd (by decide : (3:ℤ) ∣ 6)).dvd_iff.mpr (dvd_refl _)
  have h₄' : 4 ∣ Q := (dvd_mul_right _ _).trans h₄
  have h₂ : 2 ∣ Q := (by decide : (2:ℤ) ∣ 4).trans h₄'
  have hd : (2:ℤ)^g.cap ∣ Q :=
    (pow_dvd_pow _ (by omega : g.cap ≤ l)).trans ((dvd_mul_left _ _).trans h₄)
  obtain ⟨C,hc,hC⟩ := g.program ha ha₃ hq hq₃ haq hl pin
  obtain ⟨M,hM,hm⟩ := g.lock ha haq hq h₂ hd hc
  obtain ⟨F,hF,hb⟩ := hC M hM
  refine ⟨M,hm,fun w h₁ h₂' f hf R => ?_⟩
  obtain ⟨V,hv,hg,hdy,hread⟩ := g.mask_family ha ha₃ hl w h₁ h₂'
  have hm' (s : ℤ) (r : Fin n → ℤ) :
      g.Sample A l w s r (g.measure A l V s r) := fun j => hread s (fun i => D A (r i)) j
  obtain ⟨S,hS,hmargin⟩ := g.margin ha hl hw hg R
  let E (i : Input) := g.residual A Q l V i.s i.x i.l
  have he : First A M E := g.residual_first Q l hv
  let G (i : Input) := F i.t i.h i.s (E i)
  let test (j : β) (i : Input) := f j i.s (E i) (1+Q*i.x) i.w
  let rad (i : Input) := 1+delta (G i)*(1+Q*i.x)^2
  let sign (i : Input) := g.testSign A l S i.t i.s (E i)
  obtain ⟨p,hp⟩ := express ha (haq.of_dvd h₄') ha₆ hm.six sign rad
    (g.sign_first l S he) (fast_first (hF E he) Q)
    (fun j s => g.modulus A s j) (g.reduced A) (g.raw_unit ha₃ (by exact odd_one))
    (fun h s hs => g.separated (hm.classes h s hs).2.1 A (hm.classes h s hs).2.2)
    test (hf E he)
  refine ⟨S,hS,p,fun t => (hp t).1,?_,?_⟩
  · intro t h s hs hs' hcut r hr htest
    let e := g.measure A l V s r
    let b := F t h s e
    have hbased : g.Based A Q l pin t s e b := hb t h s e hs (hm.classes h s hs).2.1
    obtain ⟨m,hq',hn,hcheck⟩ := htest e b (hm' s r) hbased
    obtain ⟨x,hx⟩ := ((index_mod hbased.dyadic m).2.trans hq').symm.dvd
    have hx' : D b m = 1+Q*x := by linarith
    obtain ⟨k,hk,hpass⟩ := g.small ha hmargin hs' hcut hr hbased.main hn hx'
    let i : Input := ⟨t,h,x,k,s,T b m⟩
    have hi : E i = e := hk
    have hi' : G i = b := by unfold G;rw [hi]
    refine (hp t).2.mpr ⟨i,rfl,hs,?_,?_,(index_mod hbased.three m).1,fun j => ?_⟩
    · unfold rad
      rw [hi']
      change T b m ^ 2 = 1+delta b*(1+Q*x)^2
      rw [← hx'];linarith [pell b m]
    · unfold sign
      rw [hi]; exact hpass
    · unfold test
      rw [hi]
      change g.modulus A s j ∣ f j s e (1+Q*x) (T b m)
      rw [← hx']; exact hcheck j
  · intro t ht hy
    obtain ⟨i,hT,hs,hg',hpass,hw',hcheck⟩ := (hp t).2.mp hy
    subst t
    have hs' := (hm.classes i.h i.s hs).2.1
    have hbase : g.Based A Q l pin i.t i.s (E i) (G i) := hb _ _ _ _ hs hs'
    obtain ⟨m,hW,hX,hQ⟩ := fast_index hbase.positive hbase.dyadic hbase.three hw' hg'
    obtain ⟨hc',hs₀,r,hr,hr'⟩ := g.large ha (haq.of_dvd h₂) hmargin hdy ht hs'
      hbase.main (odd_of_class h₂ hQ) hX (k := i.l) hpass
    refine ⟨i.s,i.h,E i,G i,m,r,hs,hs₀,hc',hQ,hr',?_,hbase,fun j => ?_⟩
    · change E i = g.measure A l V i.s r at hr
      rw [hr];exact hm' _ _
    · rw [hW,hX];exact hcheck j

end Hqq17.Window.Grid

end

-- Rational.Integer.Table
section

/-!
Numerical instruction table for the direct window. A measurement is a
linear form in the row ordinates plus one more such form times the raw
support. Its low and high parts therefore cover the squared winding
tests. All read operations use the same residual and fast Pell pair.
-/

namespace Hqq17.Window

open Finset Lucas

variable {n : ℕ}

namespace Coeff

def one (i : Fin n) (a : ℤ) : Fin n → ℤ := fun j => if i = j then a else 0

def dot (A : ℤ) (r w : Fin n → ℤ) := ∑ i, w i*D A (r i)

@[simp] theorem dot_one (A : ℤ) (r : Fin n → ℤ) (i : Fin n) (a : ℤ) :
    dot A r (one i a) = a*D A (r i) := by
  simp [dot,one,ite_mul]

@[simp] theorem dot_zero (A : ℤ) (r : Fin n → ℤ) : dot A r 0 = 0 := by simp [dot]

@[simp] theorem dot_add (A : ℤ) (r a b : Fin n → ℤ) :
    dot A r (a+b) = dot A r a+dot A r b := by simp [dot,add_mul,sum_add_distrib]

@[simp] theorem dot_sub (A : ℤ) (r a b : Fin n → ℤ) :
    dot A r (a-b) = dot A r a-dot A r b := by simp [dot,sub_mul,sum_sub_distrib]

/-- i carries 1+k(x-1) and j carries its reflection at 1. -/
def trace (A k b : ℤ) (i j : Fin n) :=
  let c := k+b-1
  one j (T A c) + one i (T A c*T A 2+delta A*D A c*D A 2)

def ordinate (A k b : ℤ) (i j : Fin n) :=
  let c := k+b-1
  one j (D A c) + one i (T A c*D A 2+D A c*T A 2)

theorem pair (A k b x : ℤ) {r : Fin n → ℤ} {i j : Fin n} (hi : r i = aux k x)
    (hj : r j = 2-aux k x) :
    dot A r (trace A k b i j) = D A 2*T A (k*x+b) ∧
    dot A r (ordinate A k b i j) = D A 2*D A (k*x+b) := by
  simp only [trace,ordinate,dot_add,dot_one,hi,hj]
  exact ⟨(affine_rows A k b x).1.symm,(affine_rows A k b x).2.symm⟩

end Coeff

structure Column (n : ℕ) where
  low : Fin n → ℤ
  high : Fin n → ℤ

namespace Column

def value (c : Column n) (A K : ℤ) (r : Fin n → ℤ) :=
  Coeff.dot A r c.low + K*Coeff.dot A r c.high

def row (i : Fin n) : Column n := ⟨Coeff.one i 1,0⟩

def diff (i j : Fin n) : Column n := ⟨Coeff.one i 1-Coeff.one j 1,0⟩

@[simp] theorem row_value (i : Fin n) (A K : ℤ) (r : Fin n → ℤ) :
    (row i).value A K r = D A (r i) := by simp [value,row]

@[simp] theorem diff_value (i j : Fin n) (A K : ℤ) (r : Fin n → ℤ) :
    (diff i j).value A K r = D A (r i)-D A (r j) := by simp [value,diff]

theorem sum_value (c : Column n) (A K : ℤ) (r : Fin n → ℤ) :
    (∑ i, (c.low i+K*c.high i)*D A (r i)) = c.value A K r := by
  simp only [add_mul,sum_add_distrib,mul_assoc,value,Coeff.dot,mul_sum]

end Column

inductive Action (n : ℕ) where
  | orient
  | copy
  | affine (k b : ℤ)
  | product (target : Fin n)
  | input
  | winding (depth : ℕ)

namespace Grid

variable {β : Type} (g : Grid n β)

theorem raw_reduced (A : ℤ) (j : β) : Reduced A (fun s => g.raw A s j) := by
  let a : ℤ := 2^(g.order (g.owner j))
  have he (s) : g.parent s (g.owner j) = a*s+(1-a) := by
    unfold parent Scale.parent a; ring
  simp only [raw,he]
  exact Depth.reduced _ _ _ _

theorem raw_growth {A : ℕ} (ha : 1 < A) (j : β) :
    Growth A g.bound (fun s => g.raw A s j) := by
  have hb : (2:ℕ)^(g.site j).level ≤ 2^g.cap := Nat.pow_le_pow_right (by decide) (g.bounded j)
  obtain ⟨ht,hd⟩ := (g.site j).growth ha
  apply Growth.weaken _ ha (hb.trans (Nat.le_add_right _ (2^g.cap)))
  simp only [raw,site,parent]
  simp only [site] at ht hd
  cases he : g.kind j with
  | ordinary =>
    rw [he] at hd
    simpa only [Depth.exponent,Depth.value,Label.index,pow_zero,one_mul] using hd
  | trace d => rw [he] at ht;exact ht

def weights (A : ℤ) (u : β → Column n) (s : ℤ) (i : Fin n) (j : β) :=
  (u j).low i+g.raw A s j*(u j).high i

theorem weight_reduced (A : ℤ) (u : β → Column n) (i : Fin n) (j : β) :
    Reduced A (fun s => g.weights A u s i j) :=
  (Reduced.const _).add ((g.raw_reduced A j).mul (Reduced.const _))

theorem weight_growth {A : ℕ} (ha : 1 < A) (u : β → Column n) (i : Fin n) (j : β) :
    Growth A g.bound (fun s => g.weights A u s i j) :=
  ((Growth.constant ha ((u j).low i)).weaken ha (Nat.zero_le g.bound)).add
    ((g.raw_growth ha j).right ha ((u j).high i)) ha

variable [Fintype β] [DecidableEq β]

def read (A : ℤ) (l : ℕ) (j : β) (op : Action n) : TestFn := fun s E X W =>
  let G := g.gain A l s j
  let K := g.raw A s j
  match op with
  | .orient => K*(G*X-E)
  | .copy => K*E
  | .affine k b => K*(G*translatedD A k b X W-E)
  | .product i => W-T A (2*g.parent s i)
  | .input => Binding.test A G E W
  | .winding d => G*D A 2*phi A X d-E

theorem read_poly (A l : ℕ) (Q M : ℤ) (op : β → Action n) :
    Admissible A Q M (fun j => g.read A l j (op j)) := by
  intro E he j
  have hG : Second A M (fun i => g.gain A l i.s j) := (PolyOn.reduced (g.gain_reduced A l j)).lift
  have hK : Second A M (fun i => g.raw A i.s j) := (PolyOn.reduced (g.raw_reduced A j)).lift
  have hX : Second A M (fun i => 1+Q*i.x) :=
    ((PolyOn.const 1).add ((PolyOn.const Q).mul PolyOn.x)).lift
  have hE := he.lift
  change Second A M (fun i => g.read A l j (op j) i.s (E i) (1+Q*i.x) i.w)
  cases op j with
  | orient => exact hK.mul ((hG.mul hX).sub hE)
  | copy => exact hK.mul hE
  | affine k b => exact hK.mul ((hG.mul (hX.translated (b := b) k)).sub hE)
  | product i =>
    have ht : Reduced A (fun s => T A (2*g.parent s i)) := (Label.reduced A ⟨g.order i,1⟩).1
    exact PolyOn.w.sub (PolyOn.reduced ht).lift
  | input =>
    exact ((hG.pow 2).mul (PolyOn.w.sub (PolyOn.const 1))).sub
      ((PolyOn.const (2*delta A)).mul (hE.pow 2))
  | winding d => exact (((hG.mul (PolyOn.const (D A 2))).mul (hX.doubled d)).sub hE)

theorem sample_iff {A s E : ℤ} {l : ℕ} {u : β → Column n} {r : Fin n → ℤ} :
    g.Sample A l (g.weights A u) s r E ↔
    ∀ j, E ≡ g.gain A l s j*(u j).value A (g.raw A s j) r [ZMOD g.modulus A s j] := by
  simp only [Sample,weights,Column.sum_value]

def Local (A : ℤ) (l : ℕ) (s E F m : ℤ) (j : β) (a : Action n) :=
  g.modulus A s j ∣ g.read A l j a s E (D F m) (T F m)

def Pass (j : β) := ¬g.mixed j ∧ 2 ≤ (g.kind j).exponent

section
omit [Fintype β] [DecidableEq β]

theorem cancel {A : ℕ} {s z : ℤ} {j : β} (hn : ¬g.mixed j) (ha : 1 < A)
    (ho : Odd s) :
    g.modulus A s j ∣ g.raw A s j*z ↔ g.raw A s j ∣ z := by
  have hne : g.raw A s j ≠ 0 := Depth.nonzero ha (g.parent_odd ho _) _
  rw [modulus,ite_eq_right hn,sq,mul_dvd_mul_iff_left hne]

theorem raw_dvd (A s : ℤ) (j : β) : g.raw A s j ∣ g.modulus A s j := by
  unfold modulus
  split
  · exact dvd_refl _
  · exact dvd_pow_self _ (by decide)

theorem raw_eq {j : β} (h : 2 ≤ (g.kind j).exponent) (A s : ℤ) :
    g.raw A s j = T A ((g.site j).index s) := by
  unfold raw site
  cases he : g.kind j with
  | ordinary => rw [he,Depth.exponent] at h;omega
  | trace d => rfl

theorem index_ne {s : ℤ} (ho : Odd s) (j : β) : (g.site j).index s ≠ 0 := by
  have hh : g.parent s (g.owner j) ≠ 0 := by
    obtain ⟨z,hz⟩ := g.parent_odd ho (g.owner j)
    omega
  exact mul_ne_zero (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0)) hh

theorem index_even {j : β} (h : 2 ≤ (g.kind j).exponent) (s : ℤ) :
    2 ∣ (g.site j).index s := dvd_mul_of_dvd_left (dvd_pow_self 2 (by
      change (g.kind j).exponent ≠ 0
      omega)) _

theorem nested {l : ℕ} (hl : 2*g.cap+2 ≤ l) (j : β) (s : ℤ) :
    2*(g.site j).index s ∣ (g.row l (g.owner j)).index s := by
  have hh := (g.high hl (g.owner j) j).2
  unfold Label.index
  rw [← mul_assoc,← pow_succ']
  exact mul_dvd_mul_right (pow_dvd_pow _ hh) _

end

theorem local_orient {A : ℕ} (ha : 1 < A) {l : ℕ} (hl : 2*g.cap+2 ≤ l)
    {s E F m r : ℤ} (ho : Odd s) {j : β} (hj : g.Pass j)
    (hu : IsCoprime (g.modulus A s j) (g.gain A l s j))
    (he : E ≡ g.gain A l s j*D A r [ZMOD g.modulus A s j])
    (hf : F ≡ A [ZMOD g.modulus A s j]) (hr : Odd r)
    (hm : Fold m ((g.row l (g.owner j)).index s) r) :
    g.Local A l s E F m j .orient ↔ m ≡ r [ZMOD 4*(g.row l (g.owner j)).index s] := by
  have hd := g.raw_dvd A s j
  change g.modulus A s j ∣ g.raw A s j*(g.gain A l s j*D F m-E) ↔ _
  rw [g.cancel hj.1 ha ho]
  have hp : g.raw A s j ∣ g.gain A l s j*D F m-E ↔
      D F m ≡ D A r [ZMOD g.raw A s j] := by
    rw [((he.of_dvd hd).sub_left _).dvd_iff,← mul_sub,
      (hu.of_isCoprime_of_dvd_left hd).dvd_mul_left_iff,Int.modEq_comm,Int.modEq_iff_dvd]
  have hf' := hf.of_dvd hd
  rw [hp,g.raw_eq hj.2]
  rw [g.raw_eq hj.2] at hf'
  have hn := g.nested hl j s
  constructor
  · exact Fold.orient ha hm (g.index_ne ho j) (g.index_even hj.2 s) hn hr hf'
  · intro h
    have h' := h.of_dvd (mul_dvd_mul_left 4 (dvd_of_mul_left_dvd hn))
    exact (base_congr hf' m).2.trans (at_period _ _ h').2

theorem local_copy {A : ℕ} (ha : 1 < A) {l : ℕ} {s E F m x y : ℤ}
    (ho : Odd s) {j : β} (hj : g.Pass j)
    (hu : IsCoprime (g.modulus A s j) (g.gain A l s j))
    (he : E ≡ g.gain A l s j*(D A x-D A y) [ZMOD g.modulus A s j]) :
    g.Local A l s E F m j .copy ↔
    D A x ≡ D A y [ZMOD T A ((g.site j).index s)] := by
  have hd := g.raw_dvd A s j
  change g.modulus A s j ∣ g.raw A s j*E ↔ _
  rw [g.cancel hj.1 ha ho,(he.of_dvd hd).dvd_iff,
    (hu.of_isCoprime_of_dvd_left hd).dvd_mul_left_iff,Int.modEq_comm,Int.modEq_iff_dvd,
    g.raw_eq hj.2]

theorem local_affine {A : ℕ} (ha : 1 < A) {l : ℕ} {s E F m x y : ℤ}
    (ho : Odd s) {j : β} (hj : g.Pass j)
    (hu : IsCoprime (g.modulus A s j) (g.gain A l s j))
    (he : E ≡ g.gain A l s j*D A y [ZMOD g.modulus A s j])
    (hf : F ≡ A [ZMOD g.modulus A s j]) (hm : m ≡ x [ZMOD 4*(g.site j).index s])
    (k b : ℤ) :
    g.Local A l s E F m j (.affine k b) ↔
    D A (k*x+b) ≡ D A y [ZMOD T A ((g.site j).index s)] := by
  have hd := g.raw_dvd A s j
  change g.modulus A s j ∣ g.raw A s j*(g.gain A l s j*translatedD A k b (D F m) (T F m)-E) ↔ _
  rw [g.cancel hj.1 ha ho,g.raw_eq hj.2]
  rw [g.raw_eq hj.2] at hd
  exact affine_measurement (hf.of_dvd hd) hm (hu.of_isCoprime_of_dvd_left hd) (he.of_dvd hd) k b

theorem local_winding {A s E F m v : ℤ} {l : ℕ} (ho : Odd s) {j : β} (hj : ¬g.mixed j)
    (hu : IsCoprime (g.modulus A s j) (g.gain A l s j))
    (he : E ≡ g.gain A l s j*(D A 2*v) [ZMOD g.modulus A s j]) (d : ℕ) :
    g.Local A l s E F m j (.winding d) ↔
      g.raw A s j^2 ∣ phi A (D F m) d-v := by
  have hc : IsCoprime (g.raw A s j) (D A 2) := by
    unfold raw
    cases g.kind j with
    | ordinary => exact D2_right (g.parent_odd ho _)
    | trace k => exact T_even_right (Depth.even_trace k _)
  have hm : g.modulus A s j = g.raw A s j^2 := by rw [modulus,ite_eq_right hj]
  rw [← hm]
  exact replace_measurement hu (by rw [hm];exact hc.pow_left) he _

theorem local_product {A : ℕ} (ha : 1 < A) {l : ℕ} {s E F m x y : ℤ}
    (ho : Odd s) {j : β} (hj : g.mixed j) (i : Fin n)
    (hf : F ≡ T A (2*y) [ZMOD g.modulus A s j])
    (hm : m ≡ x [ZMOD 4*(g.site j).index s])
    (hx : x ≡ 1 [ZMOD 4]) (hy : y ≡ 1 [ZMOD 4]) (ht : g.parent s i ≡ 1 [ZMOD 4]) :
    g.Local A l s E F m j (.product i) ↔ 2*(g.site j).index s ∣ x*y-g.parent s i := by
  change g.modulus A s j ∣ T F m-T A (2*g.parent s i) ↔ _
  rw [g.active hj] at hf ⊢
  rw [← Int.modEq_iff_dvd,Int.modEq_comm]
  exact product_read ha (g.index_ne ho j) (g.index_even (g.positive _ hj) s) hm hx hy ht hf

theorem local_input {A : ℕ} (ha : 1 < A) {l : ℕ} {s E F m x y c : ℤ}
    (ho : Odd s) {j : β} (hj : g.mixed j)
    (hu : IsCoprime (g.modulus A s j) (g.gain A l s j))
    (he : E ≡ g.gain A l s j*D A y [ZMOD g.modulus A s j])
    (hf : F ≡ T A (2*c) [ZMOD g.modulus A s j])
    (hm : m ≡ x [ZMOD 4*(g.site j).index s])
    (hx : x ≡ 1 [ZMOD 4]) (hc : c ≡ 1 [ZMOD 4]) (hy : y ≡ 1 [ZMOD 4]) :
    g.Local A l s E F m j .input ↔ 2*(g.site j).index s ∣ x*c-y := by
  change g.modulus A s j ∣ Binding.test A (g.gain A l s j) E (T F m) ↔ _
  rw [g.active hj] at hu he hf ⊢
  exact Binding.read ha (g.index_ne ho j) (g.index_even (g.positive _ hj) s)
    hm hx hc hy hf hu he

def Orients (u : β → Column n) (op : β → Action n) : Prop :=
  ∀ i, ∃ j, g.owner j = i ∧ g.Pass j ∧ u j = Column.row i ∧ op j = .orient

theorem orient_all {A : ℕ} (ha : 1 < A) {l : ℕ} (hl : 2*g.cap+2 ≤ l)
    {s E F m Q t : ℤ} (ho : Odd s) {u : β → Column n} {op : β → Action n}
    {pin : β → Bool} {r : Fin n → ℤ} (hor : g.Orients u op)
    (hu : ∀ j, IsCoprime (g.modulus A s j) (g.gain A l s j))
    (he : g.Sample A l (g.weights A u) s r E)
    (hf : g.Based A Q l pin t s E F)
    (hr : ∀ i, Odd (r i) ∧ Fold m ((g.row l i).index s) (r i))
    (hc : g.Check A (fun j => g.read A l j (op j)) s E F m) :
    ∀ i, m ≡ r i [ZMOD 4*(g.row l i).index s] := by
  intro i
  obtain ⟨j,hj,hp,hw,hop⟩ := hor i
  have hm := (g.sample_iff.mp he) j
  rw [hw,Column.row_value] at hm
  have hl' := g.local_orient ha hl (m := m) ho hp (hu j) hm (hf.inactive j hp.1) (hr i).1
  rw [hj] at hl'
  apply (hl' (hr i).2).mp
  rw [← hop]
  exact hc j

def dyadic (l : ℕ) (i : Fin n) : ℤ := 4*2^(l-g.order i)

omit [Fintype β] [DecidableEq β] in
theorem period_eq (l : ℕ) (s : ℤ) (i : Fin n) :
    4*(g.row l i).index s = g.dyadic l i*g.parent s i := by
  unfold dyadic parent row Label.index
  dsimp only
  ring

omit [Fintype β] [DecidableEq β] in
theorem dyadic_dvd {Q : ℤ} {l : ℕ} (hq : 4*2^l ∣ Q) (i : Fin n) : g.dyadic l i ∣ Q :=
  (mul_dvd_mul_left 4 (pow_dvd_pow (2:ℤ) (Nat.sub_le l (g.order i)))).trans hq

omit [Fintype β] [DecidableEq β] in
theorem classes {Q m s : ℤ} {l : ℕ} (hq : 4*2^l ∣ Q) (hm : m ≡ 1 [ZMOD Q])
    {r : Fin n → ℤ} (hr : ∀ i, m ≡ r i [ZMOD 4*(g.row l i).index s]) :
    ∀ i, r i ≡ 1 [ZMOD g.dyadic l i] := by
  intro i
  have hh := hr i
  rw [g.period_eq] at hh
  exact (hh.symm.of_dvd (dvd_mul_right _ _)).trans (hm.of_dvd (g.dyadic_dvd hq i))

omit [Fintype β] [DecidableEq β] in
theorem short_period {m s : ℤ} {l : ℕ} (hl : 2*g.cap+2 ≤ l)
    {r : Fin n → ℤ} (hr : ∀ i, m ≡ r i [ZMOD 4*(g.row l i).index s]) (j : β) :
    m ≡ r (g.owner j) [ZMOD 4*(g.site j).index s] :=
  (hr _).of_dvd (mul_dvd_mul_left 4 (dvd_of_mul_left_dvd (g.nested hl j s)))

def depthStep : ℤ := 2^(g.cap+1)

omit [Fintype β] [DecidableEq β] in
theorem depth_dvd (j : β) : 2*(g.kind j).power ∣ g.depthStep := by
  have h := g.bounded j
  rw [Depth.power_eq,← pow_succ']
  exact pow_dvd_pow _ (by omega : (g.kind j).exponent+1 ≤ g.cap+1)

structure Setup (o : Fin n) (A l : ℕ) (Q M L d : ℤ) : Prop where
  base : 1 < A
  three : 3 ∣ (A:ℤ)
  large : 2*g.cap+2 ≤ l
  power : ∃ k : ℕ, Q = 2^k
  rows : 4*2^l ∣ Q
  lock : g.Locked A Q M
  forward : Scale.Lock o (fun i => (2:ℤ)^g.order i) L Q g.depthStep
  delta_dvd : delta A ∣ L
  progression : ∀ s, s ≡ 1 [ZMOD L] → ∃ h : ℤ, D A s = 1+M*h
  promote : 1 < d
  multiple : L ∣ d
  period : D A g.depthStep ∣ d

theorem setup (o : Fin n) (ho : g.order o = 0) (pin : β → Bool) :
    ∃ (A l : ℕ) (Q M L d : ℤ), g.Setup o A l Q M L d ∧
    ∀ (u : β → Column n) (op : β → Action n) (R : ℕ), ∃ S : ℕ, R ≤ S ∧
      ∃ p : Presentation Unit,
        g.Realizes A Q M l S (g.weights A u) pin (fun j => g.read A l j (op j)) p := by
  obtain ⟨l,hl,hw⟩ := g.exists_level
  obtain ⟨A,Q,ha,hQ,hq,hq₃,haq,ha₆⟩ := parameters l
  obtain ⟨M,hm,h⟩ := g.compile ha ha₆ haq hQ hq₃ hq hl hw pin
  have hd : (2:ℤ)^g.cap ∣ Q :=
    (pow_dvd_pow _ (by omega : g.cap ≤ l)).trans ((dvd_mul_left _ _).trans hq)
  have hq' : 1 < Q := by
    have hn : 0 < Q := by obtain ⟨k,rfl⟩ := hQ;positivity
    exact lt_of_lt_of_le (by decide : (1:ℤ) < 4) (Int.le_of_dvd hn ((dvd_mul_right _ _).trans hq))
  have hmp : 0 < g.depthStep := by unfold depthStep;positivity
  obtain ⟨L,hL,hδ,hp⟩ := g.progression ha hm hq' hd o ho hmp
  have hA : 3 ∣ (A:ℤ) := (ha₆.of_dvd (by decide : (3:ℤ) ∣ 6)).dvd_iff.mpr (dvd_refl _)
  let d := L*|D A g.depthStep|
  have hn : 0 < d := mul_pos (zero_lt_one.trans hL.large) (abs_pos.mpr (D_ne_zero ha hmp.ne'))
  have hD : 1 < d := hL.large.trans_le (Int.le_of_dvd hn (dvd_mul_right _ _))
  refine ⟨A,l,Q,M,L,d,⟨ha,hA,hl,hQ,hq,hm,hL,hδ,hp,hD,dvd_mul_right _ _,
    dvd_mul_of_dvd_right (self_dvd_abs _) _⟩,fun u op R => ?_⟩
  exact h _ (g.weight_reduced A u) (g.weight_growth ha u) _ (g.read_poly A l Q M op) R

structure Frame (A l : ℕ) (Q t s E F : ℤ) (u : β → Column n) (pin : β → Bool)
    (r : Fin n → ℤ) : Prop where
  base : 1 < A
  large : 2*g.cap+2 ≤ l
  odd : Odd s
  good : s ≡ 1 [ZMOD Q]
  row : 4*2^l ∣ Q
  parents : Pairwise (fun i j => IsCoprime (g.parent s i) (g.parent s j))
  units : ∀ j, IsCoprime (g.modulus A s j) (g.gain A l s j)
  samples : ∀ j, E ≡ g.gain A l s j*(u j).value A (g.raw A s j) r [ZMOD g.modulus A s j]
  based : g.Based A Q l pin t s E F

variable {o : Fin n} {A l S : ℕ} {Q M L d t s E F m : ℤ}
variable {u : β → Column n} {op : β → Action n} {pin : β → Bool} {r : Fin n → ℤ}
variable {p : Presentation Unit}

theorem frame (h : g.Setup o A l Q M L d) {z : ℤ} (hz : D A s = 1+M*z)
    (he : g.Sample A l (g.weights A u) s r E) (hf : g.Based A Q l pin t s E F) :
    g.Frame A l Q t s E F u pin r := by
  obtain ⟨hs,ho,hc⟩ := h.lock.classes z s hz
  exact ⟨h.base,h.large,ho,hs,h.rows,hc,g.gain_unit h.three h.large ho hc,
    g.sample_iff.mp he,hf⟩

theorem decode (h : g.Setup o A l Q M L d) (ho : g.Orients u op)
    (hp : g.Realizes A Q M l S (g.weights A u) pin (fun j => g.read A l j (op j)) p)
    (ht : 0 < t) (hy : p.Accepts (fun _ => t)) :
    ∃ (s E F m : ℤ) (r : Fin n → ℤ), (S:ℤ) < s ∧ t ≤ D A s ∧
      g.Frame A l Q t s E F u pin r ∧
      (∀ i, m ≡ r i [ZMOD 4*(g.row l i).index s]) ∧
      (∀ i, r i ≡ 1 [ZMOD g.dyadic l i]) ∧ (∀ i, |r i| ≤ g.outer*s) ∧
      ∀ j, g.Local A l s E F m j (op j) := by
  obtain ⟨s,z,E,F,m,r,hz,hs,hcut,hm,hr,he,hf,hc⟩ := hp.reverse t ht hy
  have v := g.frame h hz he hf
  have hrow := g.orient_all h.base h.large v.odd ho v.units he hf
    (fun i => ⟨(hr i).1,(hr i).2.1⟩) hc
  exact ⟨s,E,F,m,r,hs,(le_add_of_nonneg_left (T_pos h.base S).le).trans hcut,
    v,hrow,g.classes h.rows hm hrow,fun i => (hr i).2.2,hc⟩

/-- Under the sieve's forward hypotheses every shallow support is a
unit on the requisite quotient period. This handles ordinary and pure
ports uniformly, even when several ports use one parent. -/
theorem encode (h : g.Setup o A l Q M L d)
    (hp : g.Realizes A Q M l S (g.weights A u) pin (fun j => g.read A l j (op j)) p)
    (hs : s ≡ 1 [ZMOD L]) (hs' : (S:ℤ) ≤ s) (ht : T A S+t+1 ≤ D A s)
    (hcross : ∀ i j, i ≠ j → IsCoprime (g.parent s i) (D A (g.depthStep*g.parent s j)))
    (hr : ∀ i, r i ≡ 1 [ZMOD g.dyadic l i]) (hr' : ∀ i, |r i| ≤ s)
    {γ : Type} [Fintype γ] (a : γ → β) (ha : Function.Injective a)
    (make : ∀ E F, g.Frame A l Q t s E F u pin r →
      ∃ ps : γ → Port,
        (∀ i, (ps i).localClass) ∧ (∀ i, (ps i).cond) ∧
        (∀ i, (ps i).support = g.raw A s (a i)) ∧
        (∀ i, (ps i).source = r (g.owner (a i))) ∧
        (∀ i, ∃ k, k ∣ g.dyadic l (g.owner (a i)) ∧
          (ps i).step = k*g.parent s (g.owner (a i))) ∧
        ∀ m, (∀ i, m ≡ r i [ZMOD 4*(g.row l i).index s]) →
          (∀ i, (ps i).test m) → ∀ j, g.Local A l s E F m j (op j)) :
    p.Accepts (fun _ => t) := by
  obtain ⟨z,hz⟩ := h.progression s hs
  apply hp.forward t z s hz hs' ht r hr'
  intro E F he hf
  have v := g.frame h hz he hf
  obtain ⟨ps,hp',hc,hsup,hsrc,hst,hread⟩ := make E F v
  have hq (i) : IsCoprime (g.parent s i) Q :=
    (Scale.unit_of_lock (Scale.parent_lock hs _)).of_isCoprime_of_dvd_right h.forward.dyadic
  have hattach (i) : Attached (ps i) (g.owner (a i)) Q (g.parent s) (g.dyadic l) r := by
    refine ⟨hsrc i,hst i,?_,fun j hj => ?_⟩
    · rw [hsup]
      have h₂ : IsCoprime (g.raw A s (a i)) 2 :=
        ((g.raw_unit h.three v.odd _).symm.of_isCoprime_of_dvd_left
          (g.raw_dvd A s (a i))).of_isCoprime_of_dvd_right (by decide)
      obtain ⟨k,hk⟩ := h.power
      rw [hk]
      exact h₂.pow_right
    · rw [hsup]
      exact (Depth.winding_unit A _ _ _ (g.depth_dvd _) (hcross _ _ hj.symm)).symm
  have hunit : Pairwise (fun i j => IsCoprime (ps i).support (ps j).support) := by
    intro i j hij
    rw [hsup,hsup]
    exact ((g.separated v.odd A v.parents (ha.ne hij)).of_isCoprime_of_dvd_left
      (g.raw_dvd A s _)).of_isCoprime_of_dvd_right (g.raw_dvd A s _)
  obtain ⟨m,hm,hrow,hport⟩ :=
    (synchronize _ _ r Q ps (fun i => g.owner (a i)) v.parents hq
      (g.dyadic_dvd h.rows) hr hp' hattach hunit).mpr hc
  have hrow' (i) : m ≡ r i [ZMOD 4*(g.row l i).index s] := by rw [g.period_eq];exact hrow i
  exact ⟨m,hm,hrow',hread m hrow' hport⟩

end Grid
end Hqq17.Window

/-!
A uniform allocation of all row and support labels. The first parent
is the index s. Active sites have distinct positive dyadic depths and
equal total slope. Ordinary parents are primary rows. A last block of
rows is available for reflected and translated ordinates, whose low
bit requirements must be weaker than those of their sources.
-/

namespace Hqq17.Window.Incidence

noncomputable section

variable {μ α η κ ν : Type}

abbrev Index (μ α η : Type) := Unit ⊕ μ ⊕ α ⊕ η
abbrev Site (μ κ ν : Type) := μ ⊕ κ ⊕ ν

def origin : Index μ α η := .inl ()
def active (i : μ) : Index μ α η := .inr (.inl i)
def primary (i : α) : Index μ α η := .inr (.inr (.inl i))
def late (i : η) : Index μ α η := .inr (.inr (.inr i))

def mix (j : μ) : Site μ κ ν := .inl j
def ordinary (j : κ) : Site μ κ ν := .inr (.inl j)
def auxiliary (j : ν) : Site μ κ ν := .inr (.inr j)

def marked : Site μ κ ν → Bool := Sum.elim (fun _ => true) (fun _ => false)

def parent (h : κ → α) (f : ν → Index μ α η) : Site μ κ ν → Index μ α η :=
  Sum.elim active (Sum.elim (primary ∘ h) f)

def rank {ι : Type} [Fintype ι] (i : ι) := (Fintype.equivFin ι i).val

theorem rank_lt {ι : Type} [Fintype ι] (i : ι) : rank i < Fintype.card ι :=
  (Fintype.equivFin ι i).isLt

theorem rank_inj {ι : Type} [Fintype ι] : Function.Injective (rank (ι := ι)) :=
  fun _ _ h => (Fintype.equivFin ι).injective (Fin.ext h)

variable [Fintype μ] [Fintype α] [Fintype η] [Fintype ν]

def order : Index μ α η → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun i => rank i+1)
    (Sum.elim (fun i => Fintype.card μ+4+rank i)
      (fun i => Fintype.card μ+4+Fintype.card α+rank i)))

def kind : Site μ κ ν → Depth :=
  Sum.elim (fun j => .trace (Fintype.card μ-1-rank j))
    (Sum.elim (fun _ => .ordinary) (fun j => .trace (Fintype.card μ+2+rank j)))

theorem order_inj : Function.Injective (order (μ := μ) (α := α) (η := η)) := by
  rintro (⟨⟩ | i | i | i) (⟨⟩ | j | j | j) he
  all_goals simp only [order,Sum.elim_inl,Sum.elim_inr] at he
  all_goals first
    | rfl
    | (have hi := rank_lt i;omega)
    | (have hj := rank_lt j;omega)
    | omega
    | (have hh : i = j := rank_inj (by omega);rw [hh])

theorem order_bound (i : Index μ α η) :
    order i ≤ Fintype.card μ+4+Fintype.card α+Fintype.card η := by
  rcases i with ⟨⟩ | i | i | i
  all_goals simp only [order,Sum.elim_inl,Sum.elim_inr]
  all_goals first | omega | (have := rank_lt i;omega)

theorem depth_bound (j : Site μ κ ν) :
    (kind j).exponent ≤ Fintype.card μ+4+Fintype.card ν := by
  rcases j with j | j | j
  all_goals simp only [kind,Sum.elim_inl,Sum.elim_inr,Depth.exponent]
  all_goals first | omega | (have := rank_lt j;omega)

theorem active_level (h : κ → α) (f : ν → Index μ α η)
    {j : Site μ κ ν} (hj : marked j) :
    2 ≤ (kind j).exponent ∧ (kind j).exponent+order (parent h f j) = Fintype.card μ+2 := by
  rcases j with j | j
  · have := rank_lt j
    change 2 ≤ Fintype.card μ-1-rank j+2 ∧
      Fintype.card μ-1-rank j+2+(rank j+1) = Fintype.card μ+2
    omega
  · cases hj

theorem level (h : κ → α) (f : ν → Index μ α η) (j : Site μ κ ν) :
    (kind j).exponent+order (parent h f j) = Fintype.card μ+2 ∨
      Fintype.card μ+2+2 ≤ (kind j).exponent+order (parent h f j) := by
  rcases j with j | j | j
  · exact .inl (active_level h f (j := mix j) rfl).2
  · right
    change _ ≤ 0+(Fintype.card μ+4+rank (h j))
    omega
  · right
    change _ ≤ Fintype.card μ+2+rank j+2+order (f j)
    omega

theorem different (h : κ → α) (hh : Function.Injective h) (f : ν → Index μ α η)
    (j k : Site μ κ ν) (hne : j ≠ k) (he : (kind j).exponent = (kind k).exponent) :
    kind j = .ordinary ∧ kind k = .ordinary ∧ parent h f j ≠ parent h f k := by
  rcases j with j | j | j <;> rcases k with k | k | k
  all_goals simp only [kind,Sum.elim_inl,Sum.elim_inr,Depth.exponent] at he
  all_goals try omega
  · have hj := rank_lt j
    have hk := rank_lt k
    have eq : j = k := rank_inj (by omega)
    exact (hne (by rw [eq])).elim
  · refine ⟨rfl,rfl,fun e => hne ?_⟩
    have eq : j = k := hh (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj e)))
    rw [eq]
  · have eq : j = k := rank_inj (by omega)
    exact (hne (by rw [eq])).elim

/-- This structure records all properties used after the abstract
labels have been transported to the finite ordinal used by the ledger. -/
structure Allocated (h : κ → α) (f : ν → Index μ α η) (n : ℕ)
    (e : Index μ α η ≃ Fin n) (g : Grid n (Site μ κ ν)) : Prop where
  ranks : ∀ i, g.order (e i) = order i
  owners : ∀ j, g.owner j = e (parent h f j)
  depths : ∀ j, g.kind j = kind j
  programmed : ∀ j, g.mixed j = marked j

theorem allocate (h : κ → α) (hh : Function.Injective h) (f : ν → Index μ α η) :
    ∃ (n : ℕ) (e : Index μ α η ≃ Fin n) (g : Grid n (Site μ κ ν)), Allocated h f n e g := by
  let e := Fintype.equivFin (Index μ α η)
  let q := Fintype.card μ+4
  let cap := (q+Fintype.card ν)+(q+Fintype.card α+Fintype.card η)
  let g : Grid _ (Site μ κ ν) := {
    order := order ∘ e.symm
    owner := e ∘ parent h f
    kind := kind
    mixed := marked
    cap := cap
    injective := order_inj.comp e.symm.injective
    shallow := fun i => (order_bound (e.symm i)).trans (Nat.le_add_left _ _)
    bounded := by
      intro j
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
      exact Nat.add_le_add (depth_bound j) (order_bound _)
    different := by
      intro j k hjk he
      obtain ⟨a,b,c⟩ := different h hh f j k hjk he
      exact ⟨a,b,e.injective.ne c⟩
    positive := fun _ hj => (active_level h f hj).1
    levels := by
      intro j k hj
      simp only [Function.comp_apply,Equiv.symm_apply_apply,(active_level h f hj).2]
      exact (level h f k).imp Eq.symm id
    ordinary := by
      intro j k hj hk
      simp only [Function.comp_apply,Equiv.symm_apply_apply,(active_level h f hj).2]
      rcases k with k | k | k
      · cases hk
      · change _ ≤ Fintype.card μ+4+rank (h k)
        omega
      · cases hk }
  exact ⟨_,e,g,fun i => by change order (e.symm (e i)) = _;rw [e.symm_apply_apply],
    fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end
/-! The two comparison parents for exact copies can be shared by all
copies. All affine tests are present at all sources. The unused ones
read the zero linear form. This keeps source selection free until
after the lock constants have been determined. -/

namespace Plan

open Incidence

abbrev Mixed (ρ : Type) := ρ × Fin 3
abbrev Node (ρ α δ : Type) := Index (Mixed ρ) α (α ⊕ δ)
abbrev Copies (ρ α : Type) := Unit ⊕ Mixed ρ ⊕ α
abbrev Extra (ρ α δ κ π' : Type) :=
  Node ρ α δ ⊕ (Copies ρ α × Bool) ⊕ (α × (κ ⊕ δ) × Bool) ⊕ π'
abbrev Place (ρ α δ κ π' : Type) := Site (Mixed ρ) κ (Extra ρ α δ κ π')

variable {ρ α δ κ π' : Type}

def twin (i : α) : Node ρ α δ := late (.inl i)
def shifted (i : δ) : Node ρ α δ := late (.inr i)

def left : Copies ρ α → Node ρ α δ :=
  Sum.elim (fun _ => origin) (Sum.elim active twin)

def right (b : α) (source : ρ → α) : Copies ρ α → Node ρ α δ :=
  Sum.elim (fun _ => primary b) (Sum.elim (fun i => primary (source i.1)) primary)

def parents (b : α) : Extra ρ α δ κ π' → Node ρ α δ :=
  Sum.elim id (Sum.elim (fun x => if x.2 then primary b else origin)
    (Sum.elim (fun x => if x.2.2 then twin x.1 else primary x.1) (fun _ => origin)))

def orient (i : Node ρ α δ) : Place ρ α δ κ π' := auxiliary (.inl i)
def copy (i : Copies ρ α) (j : Bool) : Place ρ α δ κ π' := auxiliary (.inr (.inl (i,j)))
def affine (a : α) (i : κ ⊕ δ) (j : Bool) : Place ρ α δ κ π' :=
  auxiliary (.inr (.inr (.inl (a,i,j))))
def pure (i : π') : Place ρ α δ κ π' := auxiliary (.inr (.inr (.inr i)))

def winding : κ ⊕ π' → Place ρ α δ κ π' := Sum.elim ordinary pure

theorem winding_inj :
    Function.Injective (winding (ρ := ρ) (α := α) (δ := δ) (κ := κ) (π' := π')) := by
  rintro (i | i) (j | j) h <;> simp [winding,pure,ordinary,auxiliary] at h ⊢ <;> assumption

def assign (v : α → ℤ) (b : α) (source : ρ → α) (y : δ → ℤ) : Node ρ α δ → ℤ :=
  Sum.elim (fun _ => v b)
    (Sum.elim (fun i => v (source i.1)) (Sum.elim v (Sum.elim v y)))

theorem assign_copy (v : α → ℤ) (b : α) (source : ρ → α) (y : δ → ℤ) (i : Copies ρ α) :
    assign v b source y (left i) = assign v b source y (right b source i) := by
  rcases i with i | i | i <;> rfl

end Plan

open Lucas

/-- The reverse use of an ordinary site only needs cancellation in
the square-modulus expansion. The sieve's extra unit condition on the
discriminant is used exclusively when choosing a forward winding. -/
theorem ordinary_sound {A : ℕ} (ha : 1 < A) {F τ e m u v : ℤ}
    (ht : Odd τ) (he : Odd e) (hd : e ∣ τ)
    (hf : F ≡ A [ZMOD D A τ^2]) (hm : m ≡ e [ZMOD 2*τ])
    (h : (ordinaryPort F A τ e u v).test m) : e ∣ v := by
  obtain ⟨z,hz⟩ := hm.symm.dvd
  have hm' : m = e+2*τ*z := by linarith
  have hn : D A τ ≠ 0 := D_ne_zero ha (by obtain ⟨a,ha⟩ := ht;omega)
  have hp := phi_congr hf m 0
  rw [pow_zero,mul_one,hm'] at hp
  let U := 4*delta A*T A τ*D A (2*e)*z
  let V := D A (u+v)-D A (u-v)
  have hx : phi A (D F (e+2*τ*z)) 0 ≡ T A (2*e)+D A τ*U [ZMOD D A τ^2] :=
    hp.trans (ordinary_expansion A τ e z)
  change D A τ^2 ∣ phi A (D F m) 0-T A (2*e)-D A τ*V at h
  rw [hm',((hx.sub_right _).sub_right _).dvd_iff,
    show T A (2*e)+D A τ*U-T A (2*e)-D A τ*V = D A τ*(U-V) by ring,
    sq,mul_dvd_mul_iff_left hn] at h
  have hu : D A e ∣ U := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    ((D_dvd ha _ _).mpr (dvd_mul_left _ _)) _) _
  have hv := (dvd_sub_right hu).mp (((D_dvd ha _ _).mpr hd).trans h)
  unfold V at hv
  rw [D_difference,((D_odd_two A he).mul_right (D_odd_T A u he)).dvd_mul_left_iff,
    D_dvd ha] at hv
  exact hv

theorem parent_bounds {n : ℕ} {β : Type} (g : Grid n β) {s : ℤ} (hs : 1 ≤ s) (i : Fin n) :
    s ≤ g.parent s i ∧ |g.parent s i| ≤ 2^g.cap*s := by
  have h₁ : 1 ≤ (2:ℤ)^g.order i := one_le_pow₀ (by decide)
  have h₂ : (2:ℤ)^g.order i ≤ 2^g.cap := pow_le_pow_right₀ (by decide) (g.shallow i)
  have hp : s ≤ g.parent s i := by
    unfold Grid.parent Scale.parent
    linarith [le_mul_of_one_le_left (by omega : 0 ≤ s-1) h₁]
  refine ⟨hp,?_⟩
  rw [abs_of_nonneg (by omega)]
  unfold Grid.parent Scale.parent
  linarith [mul_le_mul_of_nonneg_right h₂ (by omega : 0 ≤ s)]

/-- Both readings can be compared on enlarged outer boxes. No
uniqueness hypothesis about the nearest lift of an affine expression
is needed. -/
theorem compare_pair {s C K x y k b a d : ℤ} (hc : 1 ≤ C) (hK : 1 ≤ K)
    (hs : K*C+K+C < s) (hx : |x| ≤ C*s) (hy : |y| ≤ C*s)
    (hk : |k| ≤ K) (hb : |b| ≤ K) (ha : s ≤ a) (hd : s ≤ d) :
    |k*x+b|+|y| < |a*d| := by
  have hs₀ : 1 ≤ s := by nlinarith
  have hs' : 0 < s := by omega
  have ht : |k*x+b| ≤ K*(C*s)+K := by
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    exact add_le_add (mul_le_mul hk hx (abs_nonneg _) (by omega)) hb
  have hp := mul_le_mul ha hd hs'.le (hs'.le.trans ha)
  linarith [mul_lt_mul_of_pos_right hs hs',le_mul_of_one_le_right (by omega : 0 ≤ K) hs₀,
    le_abs_self (a*d)]

theorem compare_triple {s C P x y z a b d : ℤ} (hc : 1 ≤ C) (hp : 1 ≤ P)
    (hs : C*C+P < s) (hx : |x| ≤ C*s) (hy : |y| ≤ C*s) (hz : |z| ≤ P*s)
    (ha : s ≤ a) (hb : s ≤ b) (hd : s ≤ d) : |x| * |y|+|z| < |a*b*d| := by
  have hs₀ : 1 ≤ s := by nlinarith
  have hs' : 0 < s := by omega
  have hu := mul_le_mul ha hb hs'.le (hs'.le.trans ha)
  have hv := mul_le_mul hu hd hs'.le ((mul_pos hs' hs').le.trans hu)
  have hw := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hs hs') hs'
  have hxy := mul_le_mul hx hy (abs_nonneg _) (mul_nonneg (by omega) hs'.le)
  have hh := le_mul_of_one_le_right (mul_nonneg (by omega : 0 ≤ P) hs'.le) hs₀
  linarith [le_abs_self (a*b*d)]

end Hqq17.Window.Incidence

end
