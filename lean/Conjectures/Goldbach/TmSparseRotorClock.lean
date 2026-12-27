import Mathlib

/- Segment and walk proofs adapted from CGandGameEngineLearner/goldbach-proofs,
   TmRollingResidueRound.lean, revision 35ffda5890d27afc5b7be23e9bc7b3e7fda333c2,
   Apache-2.0. New gate conventions and transition table for the sparse rotor below. -/
namespace Rotor
abbrev Tape := ℤ → Bool
abbrev Z := Fin 18 × ℤ × Tape
abbrev Table := Fin 18 → Bool → Option (Bool × Bool × Fin 18)
def a (b r : Bool) (s : Fin 18) := some (b,r,s)
def tick (T : Table) (z : Z) :=
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)

def seg (T : Table) (l h : ℤ) (c z : Z) (k : ℕ) :=
      ∃ w : ℕ → Z, w 0 = c ∧ w k = z ∧ ∀ j : ℕ, j < k →
        let u := w j
        tick T u = some (w (j+1)) ∧ l ≤ u.2.1 ∧ u.2.1 ≤ h

structure Rules (T : Table) (r b : Bool) (h h' c z v w : Fin 18) : Prop where
  t0 : T 0 r = a true true 0
  t0n : T 0 (!r) = a (!r) false 8
  t1f : T 1 false = a false false 12
  t1 : T 1 true = a true true 1
  t5f : T 5 false = a true false 12
  t5 : T 5 true = a true true 5
  t6f : T 6 false = a (!r) false 7
  t6 : T 6 true = a true false 6
  t7f : T 7 false = a r false 8
  t7 : T 7 true = a r false 7
  t8 : T 8 true = a false true 11
  t8f : T 8 false = a false true h
  th : T h r = a true true h'
  thp : T h' r = a true true 0
  t11 : T 11 r = a true true 11
  t11n : T 11 (!r) = a false true 5
  t12 : T 12 true = a false false 6
  t12f : T 12 false = a true false c
  tcf : T c false = a false true 9
  tc : T c true = a b false z
  tz : T z true = a true true 9
  t9b : T 9 b = a true true 4
  t9 : T 9 true = a true true 4
  t4 : T 4 true = a false true 1
  tzf : T z false = a true true v
  tv : T v b = a true true w
  tw : T w true = a true true 3

def band (x : ℤ) (f : Tape) (m i : ℕ) : Tape :=
  fun t => if t = x+m ∨ t = x+m-1-i then false else f t
def start (x : ℤ) (f : Tape) (m i : ℕ) : Z := (1,x+m+1,band x f m i)
def turn (x : ℤ) (f : Tape) (m i : ℕ) : Z := (12,x+m,band x f m i)
def finish (x : ℤ) (f : Tape) (m : ℕ) : Z := (3,x+m+1,f)
def mid (x : ℤ) (f : Tape) (m i j : ℕ) : Z := (12,x+m+j,band x f m i)
def fee (m d i : ℕ) := d^2+7*d+1+2*(∑ j ∈ Finset.range d,(i+j) % m)+2*((i+d)/m)
def phase (m d j : ℕ) := (1+j*d) % m
def amount (m d k : ℕ) := k*(d^2+7*d+6)+((1+k*d)/m)*(m*(m-1)+2)
def inside (T : Table) (x : ℤ) (n : ℕ) := seg T (x-1) (x+n+1)

namespace seg
variable {T : Table} {l h : ℤ} {a b c : Z} {p q : ℕ}
theorem zero (a : Z) : seg T l h a a 0 := ⟨fun _ => a,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
theorem one (ha : tick T a = some b) (hl : l ≤ a.2.1) (hu : a.2.1 ≤ h) :
    seg T l h a b 1 := by
  refine ⟨fun i => if i=0 then a else b,rfl,rfl,?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact ⟨ha,hl,hu⟩
theorem join (u : seg T l h a b p) (v : seg T l h b c q) : seg T l h a c (p+q) := by
  obtain ⟨x,x0,xp,hx⟩ := u
  obtain ⟨y,y0,yq,hy⟩ := v
  let z := fun i => if i ≤ p then x i else y (i-p)
  have he (i : ℕ) (hi : p ≤ i) : z i = y (i-p) := by
    by_cases e : i = p
    · subst i; simp [z,xp,y0]
    simp [z,show ¬i ≤ p by omega]
  refine ⟨z,by simp [z,x0],by rw [he _ (by omega),Nat.add_sub_cancel_left,yq],?_⟩
  intro i hi
  dsimp only
  by_cases a : i < p
  · simp only [z,ite_eq_left a.le,ite_eq_left (show i+1 ≤ p by omega)]
    exact hx i a
  rw [he i (by omega),he (i+1) (by omega),show i+1-p=i-p+1 by omega]
  exact hy _ (by omega)
end seg

variable {T : Table} {s : Fin 18} {d w : Bool} {l h : ℤ}
theorem walkR (ht : T s d = a w true s) (f : Tape) (p q : ℤ)
    (hp : l ≤ p) (he : p ≤ q) (hq : q ≤ h+1) (hf : ∀ i, p ≤ i → i < q → f i = d) :
    seg T l h (s,p,f) (s,q,fun i => if p ≤ i ∧ i < q then w else f i) (q-p).toNat := by
  let F := fun (x : ℤ) (i : ℤ) => if p ≤ i ∧ i < x then w else f i
  refine ⟨fun j => (s,p+(j:ℤ),F (p+j)),?_,?_,?_⟩
  · have ee : F p = f := by funext i;simp [F,show ¬(p ≤ i ∧ i < p) by omega]
    simp [ee]
  · dsimp only;rw [show p+((q-p).toNat:ℤ)=q by omega]
  intro i hi
  have e : F (p+i) (p+i) = d := by simp [F,hf (p+i) (by omega) (by omega)]
  refine ⟨?_,by dsimp;omega,by dsimp;omega⟩
  have hw : (fun j => if j=p+(i:ℤ) then w else F (p+i) j) = F (p+(↑(i+1:ℕ):ℤ)) := by
    funext j
    unfold F
    split_ifs <;> first | rfl | omega
  simp only [tick,e,ht,a,Option.map_some,ite_true,hw,show p+i+1=p+(↑(i+1:ℕ):ℤ) by omega]
theorem walkL (ht : T s d = a w false s) (f : Tape) (p q : ℤ)
    (hp : p ≤ h) (he : q ≤ p) (hq : l-1 ≤ q) (hf : ∀ i, q < i → i ≤ p → f i = d) :
    seg T l h (s,p,f) (s,q,fun i => if q < i ∧ i ≤ p then w else f i) (p-q).toNat := by
  let F := fun (x : ℤ) (i : ℤ) => if x < i ∧ i ≤ p then w else f i
  refine ⟨fun j => (s,p-(j:ℤ),F (p-j)),?_,?_,?_⟩
  · have ee : F p = f := by funext i;simp [F,show ¬(p < i ∧ i ≤ p) by omega]
    simp [ee]
  · dsimp only;rw [show p-((p-q).toNat:ℤ)=q by omega]
  intro i hi
  have e : F (p-i) (p-i) = d := by simp [F,hf (p-i) (by omega) (by omega)]
  refine ⟨?_,by dsimp;omega,by dsimp;omega⟩
  have hw : (fun j => if j=p-(i:ℤ) then w else F (p-i) j) = F (p-(↑(i+1:ℕ):ℤ)) := by
    funext j
    unfold F
    split_ifs <;> first | rfl | omega
  simp only [tick,e,ht,a,Option.map_some,Bool.false_eq_true,ite_false,hw,show p-i+ -1=p-(↑(i+1:ℕ):ℤ) by omega]

end Rotor

namespace Rotor
def swept (x : ℤ) (f : Tape) (r : Bool) (m i j : ℕ) : Tape :=
  fun t => if t = x+m+j then false else if t = x+m then !r else if x+m-1-i ≤ t ∧ t < x+m then r else f t
def pivot (x : ℤ) (f : Tape) (r : Bool) (m i j : ℕ) : Z := (8,x+m-2-i,swept x f r m i j)
def returning (x : ℤ) (f : Tape) (r : Bool) (m i j : ℕ) : Z :=
  (11,x+m-1-i,fun t => if t=x+m-2-i then false else swept x f r m i j t)
end Rotor

namespace RotorNumber

/-- Below the first divisor, translation by n-m visits every phase exactly once. -/
theorem choose_k (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (hu : m ≤ n.minFac) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m=n.minFac → k=1) ∧
      (1+k*(n-m)) % m = (if m<n.minFac then 0 else 1) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → 1 < (1+j*(n-m)) % m := by
  have hm₀ : 0 < m := by omega
  have h₀ : (1+0*(n-m)) % m = 1 := by
    rw [zero_mul,add_zero,Nat.mod_eq_of_lt (by omega)]
  rcases lt_or_eq_of_le hu with hlt | he
  · have hmn := hu.trans (Nat.minFac_le (show 0 < n by omega))
    have hcop := (Nat.coprime_sub_self_right hmn).mpr
      (Nat.coprime_of_lt_minFac hm₀.ne' hlt).symm
    have hi (x y : ℕ) (hx : x < m) (hy : y < m)
        (hxy : (1+x*(n-m)) % m = (1+y*(n-m)) % m) : x = y := by
      have heq : 1+x*(n-m) ≡ 1+y*(n-m) [MOD m] := hxy
      exact (Nat.ModEq.cancel_right_of_coprime hcop
        (Nat.ModEq.add_left_cancel' 1 heq)).eq_of_lt_of_lt hx hy
    let F : Fin m → Fin m := fun i => ⟨(1+i.val*(n-m)) % m,Nat.mod_lt _ hm₀⟩
    have hinj : Function.Injective F := by
      intro x y h
      exact Fin.ext (hi x.val y.val x.isLt y.isLt (congrArg Fin.val h))
    obtain ⟨k,hk⟩ := Finite.surjective_of_injective hinj ⟨0,hm₀⟩
    have hk₀ : (1+k.val*(n-m)) % m = 0 := congrArg Fin.val hk
    have hkpos : 1 ≤ k.val := by
      by_contra! hh
      rw [show k.val = 0 by omega,h₀] at hk₀
      contradiction
    refine ⟨k.val,hkpos,k.isLt.le,fun heq => (hlt.ne heq).elim,?_,?_⟩
    · rw [ite_eq_left hlt,hk₀]
    · intro j hj hjk
      have hjm := hjk.trans k.isLt
      by_contra! h
      have hv : (1+j*(n-m)) % m = 0 ∨ (1+j*(n-m)) % m = 1 := by omega
      rcases hv with hzero | hone
      · exact hjk.ne (hi j _ hjm k.isLt (hzero.trans hk₀.symm))
      · have := hi j 0 hjm hm₀ (hone.trans h₀.symm)
        omega
  · refine ⟨1,le_rfl,by omega,fun _ => rfl,?_,fun _ hj hj' => by omega⟩
    have hd : m ∣ n := he.symm ▸ Nat.minFac_dvd n
    have hm' := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_sub hd (Nat.dvd_refl m))
    rw [ite_eq_right (not_lt.mpr he.ge),one_mul,Nat.add_mod,hm',add_zero,
      Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]


end RotorNumber

namespace Rotor

theorem left_step {T : Table} {r b : Bool} {h h' c z v w : Fin 18}
    {x : ℤ} {f : Tape} {n m i j : ℕ} (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true)
    (hm : 2 ≤ m) (hi : i < m) (hj : 1 ≤ j) (hn : m+j ≤ n) :
    inside T x n (mid x f m i j) (pivot x f r m i j) (j+i+2) := by
  let g : Tape := fun t => if t = x+m+j then false else band x f m i t
  let g' : Tape := fun t => if t = x+m then !r else g t
  let g'' : Tape := fun t => if x+m-1-i < t ∧ t ≤ x+m-1 then r else g' t
  have hd : band x f m i (x+m+j) = true := by
    unfold band
    rw [ite_eq_right (by omega)]
    exact F _ (by omega) (by omega)
  have first : inside T x n (mid x f m i j) (6,x+m+j-1,g) 1 := by
    apply seg.one
    · simp only [mid, tick, hd, R.t12, a, Option.map_some, Bool.false_eq_true, ite_false]
      rfl
    · dsimp [mid]
      exact (show x-1 ≤ x+(2 : ℤ) by omega).trans ((add_le_add_right (Int.ofNat_le.mpr hm) x).trans (by omega))
    · dsimp [mid]; omega
  have ones (t : ℤ) (lo : x+m < t) (up : t ≤ x+m+j-1) : g t = true := by
    unfold g band
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact F _ (by omega) (by omega)
  have same : (fun t => if x+m < t ∧ t ≤ x+m+j-1 then true else g t) = g := by
    funext t
    split
    · rename_i e
      exact (ones t e.1 e.2).symm
    · rfl
  have scan := walkL (l:=x-1) (h:=x+n+1) R.t6 g (x+m+j-1) (x+m)
    (by omega) (by omega) (by omega) ones
  rw [same, show (x+m+j-1-(x+m)).toNat = j-1 by omega] at scan
  have center : g (x+m) = false := by
    simp [g, band]
  have turnLeft : inside T x n (6,x+m,g) (7,x+m-1,g') 1 := by
    apply seg.one
    · simp only [tick, center, R.t6f, a, Option.map_some, Bool.false_eq_true, ite_false]
      rfl
    · dsimp; omega
    · dsimp; omega
  have run7 : inside T x n (7,x+m-1,g') (7,x+m-1-i,g'') i := by
    have mark (t : ℤ) (lo : x+m-1-i < t) (up : t ≤ x+m-1) : g' t = true := by
      unfold g' g band
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact F _ (by omega) (by omega)
    have p := walkL (l:=x-1) (h:=x+n+1) R.t7 g' (x+m-1) (x+m-1-i)
      (by omega) (by omega) (by omega) mark
    rw [show (x+m-1-(x+m-1-i)).toNat = i by omega] at p
    exact p
  have leftMark : g'' (x+m-1-i) = false := by
    unfold g'' g' g band
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have last : inside T x n (7,x+m-1-i,g'') (pivot x f r m i j) 1 := by
    apply seg.one
    · simp only [tick, leftMark, R.t7f, a, Option.map_some, Bool.false_eq_true, ite_false,
        pivot, show x+m-1-i+ -1 = x+m-2-i by omega]
      apply congrArg some
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext t
      dsimp only [swept, g'', g', g, band]
      split_ifs <;> first | rfl | omega
    · dsimp; omega
    · dsimp; omega
  have all := (((first.join scan).join turnLeft).join run7).join last
  rw [show 1 + (j-1) + 1 + i + 1 = j + i + 2 by omega] at all
  exact all


end Rotor

namespace Rotor

/-- Without wraparound, state 11 restores the marked interval and state 5
moves the right-hand marker back one position. -/
theorem right_plain {T : Table} {r b : Bool} {h h' c z v w : Fin 18}
    {x : ℤ} {f : Tape} {n m i j : ℕ} (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true)
    (hm : 2 ≤ m) (hi : i+1 < m) (hj : 1 ≤ j) (hn : m+j ≤ n) :
    inside T x n (pivot x f r m i j) (mid x f m (i+1) (j-1)) (j+i+3) := by
  let A : Tape := fun t => if t = x+m-2-i then false else swept x f r m i j t
  let B : Tape := fun t => if x+m-1-i ≤ t ∧ t < x+m then true else A t
  let C : Tape := fun t => if t = x+m+j then false else band x f m (i+1) t
  have e8 : swept x f r m i j (x+m-2-i) = true := by
    unfold swept
    split_ifs <;> first | omega | exact F _ (by omega) (by omega)
  have s8 : inside T x n (pivot x f r m i j) (11,x+m-1-i,A) 1 := by
    apply seg.one
    · simp only [tick,pivot,e8,R.t8,a,Option.map_some,ite_true,
        show x+(m:ℤ)-2-i+1=x+m-1-i by omega,A]
      rfl
    · change x-1 ≤ x+m-2-i
      omega
    · change x+m-2-i ≤ x+n+1
      omega
  have s11 : inside T x n (11,x+m-1-i,A) (11,x+m,B) (i+1) := by
    have hscan := walkR (l := x-1) (h := x+n+1) R.t11 A (x+m-1-i) (x+m)
      (by omega) (by omega) (by omega) (by
        intro t ht hu
        simp only [A,swept,ite_eq_right (show t ≠ x+m-2-i by omega),
          ite_eq_right (show t ≠ x+m+j by omega),ite_eq_right (show t ≠ x+m by omega),
          ite_eq_left (And.intro ht hu)])
    rw [show (x+(m:ℤ)-(x+m-1-i)).toNat = i+1 by omega] at hscan
    exact hscan
  have e11 : B (x+m) = !r := by
    simp [B,A,swept,show x+(m:ℤ) ≠ x+m-2-i by omega,show x+(m:ℤ) ≠ x+m+j by omega]
  have tape11 : (fun t => if t = x+(m:ℤ) then false else B t) = C := by
    funext t
    unfold B A C swept band
    split_ifs <;> first | rfl | omega | exact (F _ (by omega) (by omega)).symm
  have s11n : inside T x n (11,x+m,B) (5,x+m+1,C) 1 := by
    apply seg.one
    · simp only [tick,e11,R.t11n,a,Option.map_some,ite_true,tape11]
    · change x-1 ≤ x+m
      omega
    · change x+m ≤ x+n+1
      omega
  have scan5 : ∀ t : ℤ, x+m+1 ≤ t → t < x+m+j → C t = true := by
    intro t ht hu
    simp only [C,band,ite_eq_right (show t ≠ x+m+j by omega),
      ite_eq_right (show ¬(t = x+m ∨ t = x+m-1-↑(i+1:ℕ)) by omega)]
    exact F _ (by omega) (by omega)
  have s5 : inside T x n (5,x+m+1,C) (5,x+m+j,C) (j-1) := by
    have hscan := walkR (l := x-1) (h := x+n+1) R.t5 C (x+m+1) (x+m+j)
      (by omega) (by omega) (by omega) scan5
    have hsame : (fun t => if x+(m:ℤ)+1 ≤ t ∧ t < x+m+j then true else C t) = C := by
      funext t
      split
      · next h => exact (scan5 t h.1 h.2).symm
      · rfl
    rw [hsame,show (x+(m:ℤ)+j-(x+m+1)).toNat = j-1 by omega] at hscan
    exact hscan
  have e5 : C (x+m+j) = false := by simp [C]
  have tape5 : (fun t => if t = x+(m:ℤ)+j then true else C t) = band x f m (i+1) := by
    funext t
    unfold C band
    split_ifs <;> first | rfl | omega | exact (F _ (by omega) (by omega)).symm
  have s5f : inside T x n (5,x+m+j,C) (mid x f m (i+1) (j-1)) 1 := by
    apply seg.one
    · simp only [tick,mid,e5,R.t5f,a,Option.map_some,Bool.false_eq_true,ite_false,tape5,
        show x+(m:ℤ)+j+ -1=x+m+↑(j-1:ℕ) by omega]
    · change x-1 ≤ x+m+j
      omega
    · change x+m+j ≤ x+n+1
      omega
  rw [show j+i+3=1+(i+1)+1+(j-1)+1 by omega]
  exact seg.join (seg.join (seg.join (seg.join s8 s11) s11n) s5) s5f


end Rotor

namespace Rotor
private theorem hop {T : Table} {s u : Fin 18} {d v dir : Bool} {x p q : ℤ}
    {n : ℕ} {f g : Tape} (ht : T s d = a v dir u) (hr : f p = d)
    (hp : x-1 ≤ p) (hq : p ≤ x+n+1) (he : p + (if dir then 1 else -1 : ℤ) = q)
    (hw : ∀ t, (if t=p then v else f t) = g t) :
    inside T x n (s,p,f) (u,q,g) 1 := by
  apply seg.one _ hp hq
  have hw' : (fun t => if t=p then v else f t) = g := funext hw
  simp only [tick,hr,ht,a,Option.map_some,he,hw']

theorem right_wrap {T : Table} {r b : Bool} {h h' c z v w : Fin 18} {x : ℤ}
    {f : Tape} {n m j : ℕ} (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true) (FL : f (x-1) = false)
    (hm : 2 ≤ m) (hj : 1 ≤ j) (hn : m+j ≤ n) :
    inside T x n (pivot x f r m (m-1) j) (mid x f m 0 (j-1)) (j+(m-1)+5) := by
  let A := swept x f r m (m-1) j
  let B : Tape := fun t => if t=x then true else A t
  let D : Tape := fun t => if t=x+1 then true else B t
  let E : Tape := fun t => if t=x+m+j then false else if t=x+m then !r else f t
  let G : Tape := fun t => if t=x+m-1 then false else E t
  let H : Tape := fun t => if t=x+m then false else G t
  have hA : A (x-1) = false := by
    unfold A swept
    split_ifs <;> first | exact FL | rfl | omega
  have hB : A x = r := by
    unfold A swept
    split_ifs <;> first | rfl | omega
  have hD : B (x+1) = r := by
    unfold B A swept
    split_ifs <;> first | rfl | omega
  have s₁ : inside T x n (8,x-1,A) (h,x,A) 1 := by
    refine hop R.t8f hA (by omega) (by omega) (by simp) ?_
    intro t; split <;> first | rfl | subst t; exact hA.symm
  have s₂ : inside T x n (h,x,A) (h',x+1,B) 1 :=
    hop R.th hB (by omega) (by omega) (by rfl) (fun _ => rfl)
  have s₃ : inside T x n (h',x+1,B) (0,x+2,D) 1 :=
    hop R.thp hD (by omega) (by omega) (by simp; omega) (fun _ => rfl)
  have s₄ : inside T x n (0,x+2,D) (0,x+m,E) (m-2) := by
    have he : (fun t => if x+2 ≤ t ∧ t < x+m then true else D t) = E := by
      funext t
      unfold D B A swept E
      split_ifs <;> first | rfl | omega | exact (F t (by omega) (by omega)).symm
    have hr : ∀ t, x+2 ≤ t → t < x+m → D t = r := by
      intro t ht hu
      unfold D B A swept
      split_ifs <;> first | rfl | omega
    have a₄ := walkR (l:=x-1) (h:=x+n+1) R.t0 D (x+2) (x+m)
      (by omega) (by omega) (by omega) hr
    rw [he, show (x+(m:ℤ)-(x+2)).toNat = m-2 by omega] at a₄
    exact a₄
  have hE : E (x+m) = !r := by
    unfold E
    split_ifs <;> first | rfl | omega
  have s₅ : inside T x n (0,x+m,E) (8,x+m-1,E) 1 := by
    refine hop R.t0n hE (by omega) (by omega) (by simp; omega) ?_
    intro t; split <;> first | rfl | subst t; exact hE.symm
  have s₆ : inside T x n (8,x+m-1,E) (11,x+m,G) 1 := by
    refine hop R.t8 ?_ (by omega) (by omega) (by simp) (fun _ => rfl)
    unfold E
    split_ifs <;> first | omega | exact F _ (by omega) (by omega)
  have s₇ : inside T x n (11,x+m,G) (5,x+m+1,H) 1 := by
    refine hop R.t11n ?_ (by omega) (by omega) (by rfl) (fun _ => rfl)
    unfold G
    rw [ite_eq_right (by omega), hE]
  have s₈ : inside T x n (5,x+m+1,H) (5,x+m+j,H) (j-1) := by
    have hr : ∀ t, x+m+1 ≤ t → t < x+m+j → H t = true := by
      intro t ht hu
      unfold H G E
      split_ifs <;> first | omega | exact F t (by omega) (by omega)
    have eq : (fun t => if x+m+1 ≤ t ∧ t < x+m+j then true else H t) = H := by
      funext t
      split
      · rename_i e; exact (hr _ e.1 e.2).symm
      · rfl
    have a₈ := walkR (l:=x-1) (h:=x+n+1) R.t5 H (x+m+1) (x+m+j)
      (by omega) (by omega) (by omega) hr
    rw [eq,show (x+(m:ℤ)+j-(x+m+1)).toNat = j-1 by omega] at a₈
    exact a₈
  have s₉ : inside T x n (5,x+m+j,H) (mid x f m 0 (j-1)) 1 := by
    unfold mid
    refine hop R.t5f ?_ (by omega) (by omega) (by simp; omega) ?_
    · unfold H G E
      split_ifs <;> first | rfl | omega
    · intro t
      unfold H G E band
      split_ifs <;> first | rfl | omega | exact (F t (by omega) (by omega)).symm
  have result := seg.join s₁ (seg.join s₂ (seg.join s₃ (seg.join s₄ (seg.join s₅
    (seg.join s₆ (seg.join s₇ (seg.join s₈ s₉)))))))
  unfold pivot
  rw [show x+(m:ℤ)-2-↑(m-1:ℕ)=x-1 by omega,
    show j+(m-1)+5 = 1+(1+(1+(m-2+(1+(1+(1+(j-1+1))))))) by omega]
  exact result

end Rotor

namespace Rotor
variable {T : Table} {r b : Bool} {h h' c z v w : Fin 18}
  {x : ℤ} {f : Tape} {n m i : ℕ}

private theorem gateStep {s t : Fin 18} {d e dir : Bool} {p q : ℤ} {g : Tape}
    (ht : T s d = a e dir t) (hd : f p = d) (hl : x-1 ≤ p) (hu : p ≤ x+n+1)
    (hq : p + (if dir then 1 else -1 : ℤ) = q)
    (hg : (fun j => if j = p then e else f j) = g) :
    inside T x n (s,p,f) (t,q,g) 1 := by
  refine seg.one ?_ hl hu
  simp only [tick,hd,ht,a,Option.map_some,hq,hg]

private theorem gateSame {s t : Fin 18} {d dir : Bool} {p q : ℤ}
    (ht : T s d = a d dir t) (hd : f p = d) (hl : x-1 ≤ p) (hu : p ≤ x+n+1)
    (hq : p + (if dir then 1 else -1 : ℤ) = q) :
    inside T x n (s,p,f) (t,q,f) 1 := by
  refine gateStep ht hd hl hu hq ?_
  funext j
  split_ifs with h
  · rw [h,hd]
  · rfl

private def hole (x : ℤ) (f : Tape) (m i : ℕ) : Tape :=
  fun j => if j = x+m-1-i then false else f j

private def tag (x : ℤ) (f : Tape) (m i : ℕ) (b : Bool) : Tape :=
  fun j => if j = x+m-1 then b else hole x f m i j

private theorem enter (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true) (hn : m ≤ n) (_hi : i < m) :
    inside T x n (turn x f m i) (c,x+m-1,hole x f m i) 1 := by
  unfold turn
  refine gateStep R.t12f (by simp [band]) (by omega) (by omega) (by simp; omega) ?_
  funext j
  unfold band hole
  split_ifs <;> first | rfl | omega | exact (F j (by omega) (by omega)).symm

private theorem mark (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true) (hm : 2 ≤ m) (hn : m ≤ n)
    (hi : 0 < i) :
    inside T x n (c,x+m-1,hole x f m i) (z,x+m-2,tag x f m i b) 1 := by
  refine gateStep R.tc ?_ (by omega) (by omega) (by simp; omega) rfl
  unfold hole
  rw [ite_eq_right (by omega)]
  exact F _ (by omega) (by omega)

theorem advance (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true) (hm : 2 ≤ m) (hn : m ≤ n)
    (hlt : m < n) :
    inside T x n (turn x f m 0) (start x f (m+1) 1) 4 := by
  have e₁ := enter R F hn (by omega : 0 < m)
  have e₂ : inside T x n (c,x+m-1,hole x f m 0) (9,x+m,hole x f m 0) 1 := by
    refine gateSame R.tcf (by simp [hole]) (by omega) (by omega) (by simp)
  have e₃ : inside T x n (9,x+m,hole x f m 0) (4,x+m+1,hole x f m 0) 1 := by
    refine gateSame R.t9 ?_ (by omega) (by omega) (by simp)
    unfold hole
    rw [ite_eq_right (by omega)]
    exact F _ (by omega) (by omega)
  have e₄ : inside T x n (4,x+m+1,hole x f m 0) (start x f (m+1) 1) 1 := by
    unfold start
    refine gateStep R.t4 ?_ (by omega) (by omega) (by simp; omega) ?_
    · unfold hole
      rw [ite_eq_right (by omega)]
      exact F _ (by omega) (by omega)
    funext j
    unfold hole band
    split_ifs <;> first | rfl | omega
  exact seg.join (seg.join (seg.join e₁ e₂) e₃) e₄

theorem done_step (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true) (hm : 2 ≤ m) (hn : m ≤ n) :
    inside T x n (turn x f m 1) (finish x f m) 5 := by
  have e₁ := enter R F hn (by omega : 1 < m)
  have e₂ := mark R F hm hn (by decide : 0 < 1)
  let g := fun j : ℤ => if j = x+m-1 then b else f j
  have e₃ : inside T x n (z,x+m-2,tag x f m 1 b) (v,x+m-1,g) 1 := by
    refine gateStep R.tzf ?_ (by omega) (by omega) (by simp; omega) ?_
    · unfold tag hole
      split_ifs <;> first | rfl | omega
    funext j
    unfold tag hole g
    split_ifs <;> first | rfl | omega | exact (F j (by omega) (by omega)).symm
  have e₄ : inside T x n (v,x+m-1,g) (w,x+m,f) 1 := by
    refine gateStep R.tv (by simp [g]) (by omega) (by omega) (by simp) ?_
    funext j
    unfold g
    split_ifs <;> first | rfl | omega | exact (F j (by omega) (by omega)).symm
  have e₅ : inside T x n (w,x+m,f) (finish x f m) 1 := by
    unfold finish
    exact gateSame R.tw (F _ (by omega) (by omega)) (by omega) (by omega) (by simp)
  exact seg.join (seg.join (seg.join (seg.join e₁ e₂) e₃) e₄) e₅

theorem again (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true) (hm : 2 ≤ m) (hn : m ≤ n)
    (hi : 2 ≤ i) (hi' : i < m) :
    inside T x n (turn x f m i) (start x f m i) 5 := by
  have e₁ := enter R F hn hi'
  have e₂ := mark R F hm hn (by omega : 0 < i)
  have e₃ : inside T x n (z,x+m-2,tag x f m i b) (9,x+m-1,tag x f m i b) 1 := by
    refine gateSame R.tz ?_ (by omega) (by omega) (by simp; omega)
    unfold tag hole
    split_ifs <;> first | omega | exact F _ (by omega) (by omega)
  have e₄ : inside T x n (9,x+m-1,tag x f m i b) (4,x+m,hole x f m i) 1 := by
    refine gateStep R.t9b (by simp [tag]) (by omega) (by omega) (by simp) ?_
    funext j
    unfold tag hole
    split_ifs <;> first | rfl | omega | exact (F j (by omega) (by omega)).symm
  have e₅ : inside T x n (4,x+m,hole x f m i) (start x f m i) 1 := by
    unfold start
    refine gateStep R.t4 ?_ (by omega) (by omega) (by simp) ?_
    · unfold hole
      rw [ite_eq_right (by omega)]
      exact F _ (by omega) (by omega)
    funext j
    unfold band hole
    split_ifs <;> first | rfl | omega
  exact seg.join (seg.join (seg.join (seg.join e₁ e₂) e₃) e₄) e₅




end Rotor

/-!
# A telescoping clock for sparse rotors

The doubled sum of a complete cycle is m(m-1). The incomplete cycle
contributes r(r-1), which vanishes at both possible terminal phases.
-/
namespace Rotor
open Finset

private def triangle (r : ℕ) := r*(r-1)
private def integral (m x : ℕ) := x/m * triangle m + triangle (x % m)
private def clock (m x : ℕ) := integral m x + 2*(x/m)

private lemma triangle_step (r : ℕ) : triangle (r+1) = triangle r + 2*r := by
  cases r with
  | zero => rfl
  | succ r =>
    unfold triangle
    rw [Nat.add_sub_cancel,Nat.succ_sub_one]
    ring

private lemma div_append (m x d : ℕ) (hm : 0 < m) :
    (x+d)/m = (x % m+d)/m + x/m := by
  have he : x+d = (x % m+d)+m*(x/m) := by rw [Nat.add_right_comm,Nat.mod_add_div]
  exact (congrArg (fun y => y/m) he).trans (Nat.add_mul_div_left _ _ hm)

private lemma integral_step (m x : ℕ) (hm : 0 < m) :
    integral m (x+1) = integral m x + 2*(x % m) := by
  unfold integral
  rw [div_append _ _ _ hm,← Nat.mod_add_mod]
  have hr : x % m+1 ≤ m := Nat.mod_lt _ hm
  rcases lt_or_eq_of_le hr with hlt|he
  · rw [Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt,zero_add,triangle_step,add_assoc]
  · have ht := triangle_step (x % m)
    rw [he] at ht
    rw [he,Nat.div_self hm,Nat.mod_self,add_mul,one_mul,show triangle 0 = 0 by rfl]
    omega

private lemma integral_append (m x d : ℕ) (hm : 0 < m) :
    integral m (x+d) = integral m x + 2*(∑ j ∈ range d, (x % m+j) % m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,integral_step _ _ hm,ih,sum_range_succ,Nat.mod_add_mod]
    ring

private lemma clock_append (m x d : ℕ) (hm : 0 < m) :
    clock m (x+d) = clock m x + 2*(∑ j ∈ range d, (x % m+j) % m) +
      2*((x % m+d)/m) := by
  unfold clock
  rw [integral_append _ _ _ hm,div_append _ _ _ hm]
  omega

private lemma accumulate (m d k : ℕ) (hm : 2 ≤ m) :
    (∑ j ∈ range k, (fee m d (phase m d j) + 5)) =
      k*(d^2+7*d+6) + clock m (1+k*d) := by
  induction k with
  | zero =>
    simp [clock,integral,triangle,Nat.div_eq_of_lt (show 1 < m by omega),
      Nat.mod_eq_of_lt (show 1 < m by omega)]
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.succ_mul k d,← Nat.add_assoc 1 (k*d) d,
      clock_append m (1+k*d) d (by omega),Nat.succ_mul k (d^2+7*d+6)]
    unfold fee phase
    omega

theorem fees (m d k : ℕ) (hm : 2 ≤ m) (hk : phase m d k ≤ 1) :
    (∑ j ∈ Finset.range k, (fee m d (phase m d j) + 5)) = amount m d k := by
  have hlast : triangle ((1+k*d) % m) = 0 := by
    unfold phase at hk
    unfold triangle
    rw [Nat.sub_eq_zero_of_le hk,mul_zero]
  rw [accumulate _ _ _ hm,clock,integral,hlast,amount,triangle]
  ring


end Rotor

/-! A complete pass of the sparse rotor. The carry in the phase counter
pays exactly two ticks each time the last residue returns to zero. -/
namespace Rotor

private def rotCost (m j i : ℕ) :=
  j^2 + 6*j + 2*(∑ t ∈ Finset.range j, (i+t) % m) + 2*((i+j)/m)

private theorem rotCost_step (m j i : ℕ) (hi : i < m) :
    rotCost m (j+1) i = (2*(j+1)+2*i+5+(if i+1=m then 2 else 0)) +
      rotCost m j ((i+1) % m) := by
  have hsum : (∑ t ∈ Finset.range (j+1), (i+t) % m) =
      (∑ t ∈ Finset.range j, ((i+1) % m+t) % m) + i := by
    rw [Finset.sum_range_succ',Nat.add_zero,Nat.mod_eq_of_lt hi]
    refine congrArg (· + i) (Finset.sum_congr rfl ?_)
    intro t _
    rw [Nat.mod_add_mod,show i+(t+1) = i+1+t by omega]
  unfold rotCost
  rw [hsum,show i+(j+1) = i+1+j by omega]
  by_cases h : i+1 = m
  · rw [ite_eq_left h,h,Nat.mod_self,zero_add,Nat.add_div_left _ (by omega : 0 < m)]
    ring
  · rw [ite_eq_right h,Nat.mod_eq_of_lt (by omega : i+1 < m)]
    ring

private theorem pass_initial {T : Table} {r b : Bool} {h h' c z v w : Fin 18}
    {x : ℤ} {f : Tape} {n m i : ℕ} (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true) (FR : f (x+n+1)=false)
    (hn : m ≤ n) :
    inside T x n (start x f m i) (mid x f m i (n-m)) (n-m+1) := by
  let g := band x f m i
  have hg : ∀ t : ℤ, x+m+1 ≤ t → t < x+n+1 → g t = true := by
    intro t hlo hhi
    unfold g band
    rw [ite_eq_right (by omega)]
    exact F t (by omega) (by omega)
  have hend : g (x+n+1) = false := by
    unfold g band
    rw [ite_eq_right (by omega),FR]
  have hw := walkR (l := x-1) (h := x+n+1) R.t1 g (x+m+1) (x+n+1)
    (by omega) (by omega) (by omega) hg
  have ht : (fun t => if x+m+1 ≤ t ∧ t < x+n+1 then true else g t) = g := by
    funext t
    split
    next h => exact (hg t h.1 h.2).symm
    next => rfl
  rw [ht,show (x+n+1-(x+m+1)).toNat = n-m by omega] at hw
  refine seg.join hw (seg.one ?_ (by dsimp;omega) (by dsimp;omega))
  have hident : (fun t => if t = x+n+1 then false else g t) = g := by
    funext t
    split
    next h => rw [h,hend]
    next => rfl
  change tick T (1,x+n+1,g) = some (12,x+m+((n-m:ℕ):ℤ),g)
  simp only [tick,hend,R.t1f,a,Option.map_some,Bool.false_eq_true,ite_false,hident,
    show x+n+1+ -1 = x+m+((n-m:ℕ):ℤ) by omega]

theorem pass {T : Table} {r b : Bool} {h h' c z v w : Fin 18} {x : ℤ} {f : Tape}
    {n m i : ℕ} (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true) (FR : f (x+n+1)=false)
    (hm : 2 ≤ m) (hn : m ≤ n) (hi : i < m)
    (rot : ∀ i j : ℕ, i < m → 1 ≤ j → m+j ≤ n →
      inside T x n (mid x f m i j) (mid x f m ((i+1) % m) (j-1))
        (2*j+2*i+5+(if i+1=m then 2 else 0))) :
    inside T x n (start x f m i) (turn x f m ((i+(n-m)) % m)) (fee m (n-m) i) := by
  have tail (j : ℕ) (hj : m+j ≤ n) (u : ℕ) (hu : u < m) :
      inside T x n (mid x f m u j) (turn x f m ((u+j) % m)) (rotCost m j u) := by
    induction j generalizing u with
    | zero =>
      simp only [rotCost,Finset.range_zero,Finset.sum_empty,
        Nat.mul_zero,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,mid,turn,Nat.cast_zero,add_zero]
      exact seg.zero _
    | succ j ih =>
      have hstep := rot u (j+1) hu (by omega) hj
      have hrest := ih (by omega) ((u+1) % m) (Nat.mod_lt _ (by omega))
      rw [Nat.mod_add_mod,show u+1+j = u+(j+1) by omega] at hrest
      rw [rotCost_step m j u hu]
      exact seg.join hstep hrest
  have hfee : fee m (n-m) i = (n-m+1) + rotCost m (n-m) i := by
    unfold fee rotCost
    ring
  rw [hfee]
  exact seg.join (pass_initial R F FR hn) (tail (n-m) (by omega) i hi)


end Rotor

namespace Rotor
theorem rotate {T : Table} {r b : Bool} {h h' c z v w : Fin 18} {x : ℤ} {f : Tape} {n m : ℕ}
    (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true)
    (FL : f (x-1)=false) (hm : 2 ≤ m)
    (i j : ℕ) (hi : i < m) (hj : 1≤j) (hn : m+j≤n) :
    inside T x n (mid x f m i j) (mid x f m ((i+1) % m) (j-1))
      (2*j+2*i+5+(if i+1=m then 2 else 0)) := by
  have hl := left_step R F hm hi hj hn
  by_cases he : i+1=m
  · have hh := right_wrap R F FL hm hj hn
    rw [show m-1=i by omega] at hh
    rw [ite_eq_left he,he,Nat.mod_self,show 2*j+2*i+5+2=(j+i+2)+(j+i+5) by omega]
    exact seg.join hl hh
  · have hh : i+1 < m := by omega
    have hs := right_plain R F hm hh hj hn
    rw [ite_eq_right he,Nat.mod_eq_of_lt hh,show 2*j+2*i+5+0=(j+i+2)+(j+i+3) by omega]
    exact seg.join hl hs

end Rotor

namespace Rotor
open Finset
variable {T : Table} {r b : Bool} {h h' c z v w : Fin 18}
    {x : ℤ} {f : Tape} {n m : ℕ}

def paid (m d k : ℕ) := ∑ j ∈ range k, (fee m d (phase m d j)+5)

theorem to_turn (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true) (hm : 2 ≤ m) (hn : m ≤ n)
    (run : ∀ i : ℕ, i < m → inside T x n (start x f m i)
      (turn x f m ((i+(n-m)) % m)) (fee m (n-m) i))
    (k : ℕ) (hk : 1≤k) (hpre : ∀ j : ℕ, 1≤j → j < k → 1 < phase m (n-m) j) :
    ∃ t : ℕ, paid m (n-m) k = t+5 ∧
      inside T x n (start x f m 1) (turn x f m (phase m (n-m) k)) t := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hphase : phase m (n-m) k < m := Nat.mod_lt _ (by omega)
    have first : inside T x n (start x f m 1) (start x f m (phase m (n-m) k))
        (paid m (n-m) k) := by
      by_cases hz : k=0
      · subst k
        have h0 : phase m (n-m) 0 = 1 := by
          rw [phase,zero_mul,add_zero,Nat.mod_eq_of_lt (by omega)]
        rw [h0,paid,sum_range_zero]
        exact seg.zero _
      obtain ⟨t,ht,hs⟩ := ih (by omega) (fun j hj hu => hpre j hj (by omega))
      rw [ht]
      exact seg.join hs (again R F hm hn (hpre k (by omega) (by omega)) hphase)
    have hq : (phase m (n-m) k+(n-m)) % m = phase m (n-m) (k+1) := by
      rw [phase,phase,Nat.mod_add_mod,Nat.succ_mul,add_assoc]
    have last := run _ hphase
    rw [hq] at last
    refine ⟨_,?_,seg.join first last⟩
    rw [paid,paid,sum_range_succ,add_assoc]

theorem stage (R : Rules T r b h h' c z v w)
    (F : ∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true) (hm : 2 ≤ m) (_hu : m ≤ n.minFac)
    (hn : m ≤ n)
    (run : ∀ i : ℕ, i < m → inside T x n (start x f m i)
      (turn x f m ((i+(n-m)) % m)) (fee m (n-m) i))
    (k : ℕ) (hk : 1≤k) (hpre : ∀ j : ℕ, 1≤j → j < k → 1 < phase m (n-m) j)
    (he : phase m (n-m) k = if m < n.minFac then 0 else 1)
    (hcost : paid m (n-m) k = amount m (n-m) k) :
    0 < amount m (n-m) k - (if m < n.minFac then 1 else 0) ∧
      inside T x n (start x f m 1) (if m < n.minFac then start x f (m+1) 1 else finish x f m)
        (amount m (n-m) k - (if m < n.minFac then 1 else 0)) := by
  obtain ⟨t,ht,hs⟩ := to_turn R F hm hn run k hk hpre
  rw [he] at hs
  rw [←hcost,ht]
  by_cases hlt : m < n.minFac
  · have hl : m < n := hlt.trans_le (Nat.minFac_le (by omega))
    rw [ite_eq_left hlt] at hs
    rw [ite_eq_left hlt,ite_eq_left hlt,show t+5-1=t+4 by omega]
    exact ⟨by omega,seg.join hs (advance R F hm hn hl)⟩
  · rw [ite_eq_right hlt] at hs
    rw [ite_eq_right hlt,ite_eq_right hlt,Nat.sub_zero]
    exact ⟨by omega,seg.join hs (done_step R F hm hn)⟩



end Rotor

namespace Rotor

theorem chain {T : Table} {x : ℤ} {f : Tape} {n u : ℕ} (hu : 2 ≤ u) (g : ℕ → ℕ)
    (h : ∀ m : ℕ, 2 ≤ m → m ≤ u → inside T x n (start x f m 1)
      (if m < u then start x f (m+1) 1 else finish x f m) (g m)) :
    inside T x n (start x f 2 1) (finish x f u) (∑ m ∈ Finset.Icc 2 u, g m) := by
  have pre (t : ℕ) (ht : 2 ≤ t) (htu : t ≤ u) :
      inside T x n (start x f 2 1) (start x f t 1) (∑ m ∈ Finset.Ico 2 t, g m) := by
    induction t, ht using Nat.le_induction with
    | base =>
      rw [Finset.Ico_self, Finset.sum_empty]
      exact seg.zero _
    | succ t ht ih =>
      have step := h t ht (by omega)
      rw [ite_eq_left (show t < u by omega)] at step
      rw [Finset.sum_Ico_succ_top ht]
      exact seg.join (ih (by omega)) step
  have last := h u hu le_rfl
  rw [ite_eq_right (lt_irrefl _)] at last
  have eq : Finset.Icc 2 u = Finset.Ico 2 (u+1) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
  rw [eq,Finset.sum_Ico_succ_top hu]
  exact seg.join (pre u hu le_rfl) last


end Rotor

open Rotor in
set_option maxHeartbeats 900000 in
theorem Conjectures.Goldbach.TmSparseRotorClock : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)) (r b : Bool)
      (h h' c z v w : Fin 18),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (s d : Bool) (q : Fin 18) => some (s,d,q)
    let step := fun y : Z =>
      (T y.1 (y.2.2 y.2.1)).map fun (s,d,q) =>
        (q,y.2.1 + (if d then 1 else -1 : ℤ),fun i => if i = y.2.1 then s else y.2.2 i)
    T 0 r = a true true 0 → T 0 (!r) = a (!r) false 8 →
    T 1 false = a false false 12 → T 1 true = a true true 1 →
    T 5 false = a true false 12 → T 5 true = a true true 5 →
    T 6 false = a (!r) false 7 → T 6 true = a true false 6 →
    T 7 false = a r false 8 → T 7 true = a r false 7 →
    T 8 true = a false true 11 → T 8 false = a false true h →
    T h r = a true true h' → T h' r = a true true 0 →
    T 11 r = a true true 11 → T 11 (!r) = a false true 5 →
    T 12 true = a false false 6 → T 12 false = a true false c →
    T c false = a false true 9 → T c true = a b false z →
    T z true = a true true 9 → T 9 b = a true true 4 →
    T 9 true = a true true 4 → T 4 true = a false true 1 →
    T z false = a true true v → T v b = a true true w → T w true = a true true 3 →
    ∀ (x : ℤ) (f : ℤ → Bool) (n : ℕ), 2 ≤ n →
    (∀ t : ℤ, x ≤ t → t ≤ x+n → f t = true) →
    f (x-1) = false → f (x+n+1) = false →
    let track := fun (p q : Z) (t : ℕ) =>
      ∃ y : ℕ → Z, y 0 = p ∧ y t = q ∧
        ∀ j < t, step (y j) = some (y (j+1)) ∧ x-1 ≤ (y j).2.1 ∧ (y j).2.1 ≤ x+n+1
    let d := fun m : ℕ => n-m
    let band := fun (m i : ℕ) (t : ℤ) =>
      if t = x+m ∨ t = x+m-1-i then false else f t
    let start := fun (m i : ℕ) => ((1,x+m+1,band m i) : Z)
    let turn := fun (m i : ℕ) => ((12,x+m,band m i) : Z)
    let finish := fun m : ℕ => ((3,x+m+1,f) : Z)
    let phase := fun (m j : ℕ) => (1+j*d m) % m
    let fee := fun (m i : ℕ) =>
      (d m)^2 + 7*d m + 1 + 2*(∑ j ∈ Finset.range (d m), (i+j) % m) + 2*((i+d m)/m)
    let u := n.minFac
    (∀ m : ℕ, 2 ≤ m → m ≤ n → ∀ i : ℕ, i < m →
      track (start m i) (turn m ((i+d m) % m)) (fee m i)) ∧
    ∃ k : ℕ → ℕ,
      let cost := fun m : ℕ =>
        k m*((d m)^2 + 7*d m + 6) + ((1+k m*d m)/m)*(m*(m-1)+2) -
          (if m < u then 1 else 0)
      (∀ m : ℕ, 2 ≤ m → m ≤ u →
        1 ≤ k m ∧ k m ≤ m ∧ (m = u → k m = 1) ∧
        phase m (k m) = (if m < u then 0 else 1) ∧
        (∀ j : ℕ, 1 ≤ j → j < k m → 1 < phase m j) ∧
        0 < cost m ∧
        track (start m 1) (if m < u then start (m+1) 1 else finish m) (cost m)) ∧
      track (start 2 1) (finish u) (∑ m ∈ Finset.Icc 2 u, cost m)) := by
  intro T r b h h' c z v w Z a step Ht0 Ht0n Ht1f Ht1 Ht5f Ht5 Ht6f Ht6 Ht7f Ht7 Ht8 Ht8f Hth Hthp Ht11 Ht11n Ht12 Ht12f Htcf Htc Htz Ht9b Ht9 Ht4 Htzf Htv Htw x f n hn F FL FR track d band start turn finish phase fee u
  have R : Rotor.Rules T r b h h' c z v w :=
    ⟨Ht0,Ht0n,Ht1f,Ht1,Ht5f,Ht5,Ht6f,Ht6,Ht7f,Ht7,Ht8,Ht8f,Hth,Hthp,Ht11,Ht11n,Ht12,Ht12f,Htcf,Htc,Htz,Ht9b,Ht9,Ht4,Htzf,Htv,Htw⟩
  have run (m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (i : ℕ) (hi : i < m) :
      inside T x n (Rotor.start x f m i) (Rotor.turn x f m ((i+(n-m)) % m))
        (Rotor.fee m (n-m) i) :=
    Rotor.pass R F FR hm hmn hi (Rotor.rotate R F FL hm)
  refine ⟨run,?_⟩
  have hu : 2 ≤ u := Nat.minFac_prime (show n ≠ 1 by omega) |>.two_le
  have hun : u ≤ n := Nat.minFac_le (by omega)
  have ck (m : ℕ) : ∃ k : ℕ, 2 ≤ m → m ≤ u →
      1 ≤ k ∧ k ≤ m ∧ (m=u → k=1) ∧
      phase m k = (if m < u then 0 else 1) ∧
      (∀ j : ℕ, 1 ≤ j → j < k → 1 < phase m j) := by
    by_cases hm : 2 ≤ m ∧ m ≤ u
    · obtain ⟨k,hk⟩ := RotorNumber.choose_k n m hn hm.1 hm.2
      exact ⟨k,fun _ _ => hk⟩
    · exact ⟨1,fun ha hb => (hm ⟨ha,hb⟩).elim⟩
  choose k hk using ck
  refine ⟨k,?_⟩
  intro cost
  have compute (m : ℕ) (hm : 2 ≤ m) (hmu : m ≤ u) :
      0 < cost m ∧ inside T x n (Rotor.start x f m 1)
        (if m < u then Rotor.start x f (m+1) 1 else Rotor.finish x f m) (cost m) := by
    obtain ⟨h1,_,_,hp,hj⟩ := hk m hm hmu
    have hle : Rotor.phase m (n-m) (k m) ≤ 1 := by
      change phase m (k m) ≤ 1
      rw [hp]
      split <;> omega
    exact Rotor.stage R F hm hmu (hmu.trans hun) (run m hm (hmu.trans hun))
      (k m) h1 hj hp (Rotor.fees _ _ _ hm hle)
  refine ⟨?_,Rotor.chain hu cost (fun m hm hmu => (compute m hm hmu).2)⟩
  intro m hm hmu
  obtain ⟨h1,h2,h3,h4,h5⟩ := hk m hm hmu
  exact ⟨h1,h2,h3,h4,h5,compute m hm hmu⟩
