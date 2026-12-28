import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp

/- The two projections for each modulus send i to a chosen square root of -1.
   Their residue tables include every square, even after multiplication by a
   Gaussian unit or by one plus i.  The checks below use only necessary conditions. -/
namespace GKlein.CZero

abbrev G := GaussianInt

def size (z : G) := z.norm.natAbs
def dy : G := ⟨1,1⟩
def ii : G := ⟨0,1⟩

def jac {A : Type} [CommRing A] (k l : A) : A :=
  let s := k^2+l^2
  let t := k*l
  s*(s^2-(522*(k^2-l^2)+10008*t)*t)

private def scalars : List G := [1, -1, ii, -ii, dy, -dy, ii*dy, -ii*dy]

private theorem roots {u : G} (h : u^4=1) :
    u=1 ∨ u= -1 ∨ u=ii ∨ u= -ii := by
  have h2 : u^2=1 ∨ u^2= -1 :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (show (u^2)^2=(1:G)^2 by simpa [← pow_mul] using h)
  rcases h2 with h2|h2
  · rcases eq_or_eq_neg_of_sq_eq_sq u 1 (by simpa using h2) with e|e
    · exact .inl e
    · exact .inr (.inl e)
  · exact .inr (.inr (eq_or_eq_neg_of_sq_eq_sq u ii (by rw [h2];decide)))

private theorem present {u d : G} (hu : u^4=1) (hd : d=1 ∨ d=dy) : u*d ∈ scalars := by
  rcases roots hu with rfl|rfl|rfl|rfl <;> rcases hd with rfl|rfl <;> decide

private structure Gate where
  p : ℕ
  r : ℤ
  m : ℕ
  roots : List ℤ

private def proj (r : ℤ) (z : G) : ℤ := z.re+r*z.im

private def hit (p m : ℕ) (i : ℤ) : Bool :=
  ((m >>> (i % (p:ℤ)).toNat) &&& 1) == 1

private def scan (g : Gate) (z : G) : Bool :=
  hit g.p g.m (proj g.r z)

private def ok (g : Gate) : Prop :=
  0 < g.p ∧ g.r^2 % (g.p:ℤ) = (-1:ℤ) % (g.p:ℤ) ∧
  scalars.all (fun s => g.roots.any (fun j =>
    proj g.r s % (g.p:ℤ) == j^2 % (g.p:ℤ))) = true ∧
  ∀ i : Fin g.p, hit g.p g.m (i.val^2) = true

private instance (g : Gate) : Decidable (ok g) := by unfold ok;infer_instance

private theorem proj_mul (g : Gate) (h : ok g) (a b : G) :
    proj g.r (a*b) ≡ proj g.r a * proj g.r b [ZMOD (g.p:ℤ)] := by
  have hr : g.r^2 ≡ -1 [ZMOD (g.p:ℤ)] := h.2.1
  unfold proj
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  convert (hr.symm.mul_right (a.im*b.im)).add_left
    (a.re*b.re+g.r*(a.re*b.im+a.im*b.re)) using 1 <;> ring

private theorem scan_pass (g : Gate) (h : ok g) (s z : G) (hs : s ∈ scalars) :
    scan g (s*z^2) = true := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2.2.1 s hs)
  have hj' : proj g.r s ≡ j^2 [ZMOD (g.p:ℤ)] := eq_of_beq hj
  have e : proj g.r (s*z^2) ≡ (j*proj g.r z)^2 [ZMOD (g.p:ℤ)] := by
    rw [mul_pow]
    refine (proj_mul _ h _ _).trans (hj'.mul ?_)
    rw [sq, sq]
    exact proj_mul _ h _ _
  let d := (j*proj g.r z) % (g.p:ℤ)
  have d₀ : 0 ≤ d := Int.emod_nonneg _ (by exact_mod_cast h.1.ne')
  have d₁ : d < (g.p:ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast h.1)
  have hd : d.toNat < g.p := by omega
  have he : j*proj g.r z ≡ (d.toNat:ℤ) [ZMOD (g.p:ℤ)] := by
    rw [Int.toNat_of_nonneg d₀]
    exact (Int.emod_emod _ _).symm
  have hf : proj g.r (s*z^2) % (g.p:ℤ) = (d.toNat:ℤ)^2 % (g.p:ℤ) :=
    e.trans (he.pow 2)
  unfold scan hit
  rw [hf]
  exact h.2.2.2 ⟨d.toNat,hd⟩

private def gates : List Gate := [
  ⟨41,9,1870503675703,[1, 9, 3, 14, 16, 20, 7, 19]⟩,
  ⟨41,-9,1870503675703,[1, 9, 14, 3, 19, 7, 20, 16]⟩,
  ⟨113,15,8586949319576899938239170417650583,[1, 15, 44, 18, 4, 53, 50, 41]⟩,
  ⟨113,-15,8586949319576899938239170417650583,[1, 15, 18, 44, 41, 50, 53, 4]⟩,
  ⟨137,37,144045494737659012533968429665233398647703,[1, 37, 41, 10, 60, 28, 6, 52]⟩,
  ⟨137,-37,144045494737659012533968429665233398647703,[1, 37, 10, 41, 52, 6, 28, 60]⟩,
  ⟨257,16,189673887108532091883640599555809057228439300247316657175789612993071949523735,[1, 16, 4, 64, 70, 92, 23, 111]⟩,
  ⟨257,-16,189673887108532091883640599555809057228439300247316657175789612993071949523735,[1, 16, 64, 4, 111, 23, 92, 70]⟩,
  ⟨313,25,16017569878755853917349457629960494352338426658084572966766104817661640601391076862541857373023,[1, 25, 5, 125, 85, 66, 112, 17]⟩,
  ⟨313,-25,16017569878755853917349457629960494352338426658084572966766104817661640601391076862541857373023,[1, 25, 125, 5, 17, 112, 66, 85]⟩,
  ⟨337,148,270797398336555998627119313511295496411949204456569064142835694875978510192256662880220307588026561503,[1, 148, 85, 111, 83, 152, 22, 114]⟩,
  ⟨337,-148,270797398336555998627119313511295496411949204456569064142835694875978510192256662880220307588026561503,[1, 148, 111, 85, 114, 22, 152, 83]⟩,
  ⟨353,42,15025308521976818203027363667218369523285940328354501943614189557605158215676581093439953044403628748540695,[1, 42, 116, 70, 142, 37, 119, 56]⟩,
  ⟨353,-42,15025308521976818203027363667218369523285940328354501943614189557605158215676581093439953044403628748540695,[1, 42, 70, 116, 56, 119, 37, 142]⟩,
  ⟨409,143,1310891794381713504106693705494537642025638899746944271237440210341365622869331803727811484296477256813649651520213421102975,[1, 143, 31, 66, 12, 80, 37, 26]⟩,
  ⟨409,-143,1310891794381713504106693705494537642025638899746944271237440210341365622869331803727811484296477256813649651520213421102975,[1, 143, 66, 31, 26, 37, 80, 12]⟩,
  ⟨457,109,359909599818857142715147353490993586009213404814983778920603390482643578515362190085331272383107425747002172966654920655351325885897593823,[1, 109, 170, 207, 32, 168, 44, 226]⟩,
  ⟨457,-109,359909599818857142715147353490993586009213404814983778920603390482643578515362190085331272383107425747002172966654920655351325885897593823,[1, 109, 207, 170, 226, 44, 168, 32]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private theorem gates_ok : gates.all (fun g => decide (ok g)) = true := by decide +kernel

def pass (z : G) : Bool := gates.all (fun g => scan g z)

theorem pass_sq (u d z : G) (hu : u^4=1) (hd : d=1 ∨ d=dy) :
    pass (u*d*z^2) = true := by
  refine List.all_eq_true.mpr fun g hg => ?_
  exact scan_pass g (of_decide_eq_true (List.all_eq_true.mp gates_ok g hg)) _ z (present hu hd)

private def residue (g : Gate) (a : G) : ℕ :=
  (proj g.r a % (g.p:ℤ)).toNat

private def pos (t k l : ℕ) : ℕ :=
  t*(k^2+l^2)*((k^2+l^2)^2 + 522*l^2*k*l)

private def neg (t k l : ℕ) : ℕ :=
  t*(k^2+l^2)*(522*k^2 + 10008*k*l)*k*l

private def quickly (g : Gate) (r t m n : G) : Bool :=
  let u := residue g r * residue g t
  let k := (residue g t)*(residue g m)^5
  let l := 144*(residue g n)^5
  let w := (pos u k l + g.p - neg u k l % g.p) % g.p
  ((g.m >>> w) &&& 1) == 1

private def screen (r t m n : G) : Bool :=
  gates.all (fun g => quickly g r t m n)

private def projection (g : Gate) (h : ok g) : G →+* ZMod g.p where
  toFun z := (proj g.r z : ZMod g.p)
  map_zero' := by simp [proj]
  map_one' := by simp [proj]
  map_add' x y := by simp [proj]; ring
  map_mul' x y := by
    rw [← Int.cast_mul]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (proj_mul _ h _ _)

private lemma residue_cast (g : Gate) (h : ok g) (a : G) :
    (residue g a : ZMod g.p) = projection g h a := by
  rw [← Int.cast_natCast]
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr
  rw [residue,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast h.1.ne')),Int.emod_emod]

private lemma quick_proj (g : Gate) (h : ok g) (r t m n : G) :
    quickly g r t m n = scan g (r*t*jac (t*m^5) (144*n^5)) := by
  let u := residue g r * residue g t
  let k := (residue g t)*(residue g m)^5
  let l := 144*(residue g n)^5
  let c := pos u k l + g.p - neg u k l % g.p
  have le : neg u k l % g.p ≤ pos u k l + g.p :=
    (Nat.mod_lt _ h.1).le.trans (Nat.le_add_left _ _)
  have hc : (c : ZMod g.p) = projection g h (r*t*jac (t*m^5) (144*n^5)) := by
    unfold c
    rw [Nat.cast_sub le,Nat.cast_add,ZMod.natCast_self,
      ZMod.natCast_mod]
    simp only [pos,neg,u,k,l,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,jac,
      map_add,map_mul,map_sub,map_pow,map_ofNat,residue_cast g h]
    ring
  have hx := (ZMod.natCast_eq_natCast_iff' _ _ g.p).mp
    (hc.trans (residue_cast _ h _).symm)
  have hr : residue g (r*t*jac (t*m^5) (144*n^5)) < g.p := by
    have := Int.emod_lt_of_pos (proj g.r (r*t*jac (t*m^5) (144*n^5)))
      (by exact_mod_cast h.1 : 0 < (g.p:ℤ))
    unfold residue
    have hpos := h.1
    omega
  rw [Nat.mod_eq_of_lt hr] at hx
  change (((g.m >>> (c % g.p)) &&& 1) == 1) = _
  rw [hx]
  rfl

private lemma screen_pass (r t m n : G) (hs : pass (r*t*jac (t*m^5) (144*n^5)) = true) :
    screen r t m n = true := by
  refine List.all_eq_true.mpr fun g hg => ?_
  rw [quick_proj g (of_decide_eq_true (List.all_eq_true.mp gates_ok g hg))]
  exact List.all_eq_true.mp hs _ hg

/- The second lattice coordinate, up to rotation.  The denominator has
   at most one odd nonunit factor, also considered up to rotation. -/
def reps : List G := [1, dy, 2, ⟨1,2⟩, ⟨2,1⟩]

def denoms : List G := [1,3,⟨1,2⟩,⟨2,1⟩]

def th (i j : ℕ) : G := dy^i * 3^j

def checkM (t m : G) : Bool :=
  let k := t*m^5
  if m=0 ∨ 14400000000 < size t*(size m)^5 then true else
  reps.all fun n =>
    let w := jac k (144*n^5)
    denoms.all fun r =>
      decide (63000 < (size r)^5*size t) || !(screen r t m n) || decide (w=0)

def row (t : G) (x : ℕ) : Bool :=
  (List.range 23).all fun y => checkM t ⟨(x:ℤ)-11,(y:ℤ)-11⟩

def table (i j : ℕ) : Bool :=
  let t := th i j
  if 63000 < size t then true else (List.range 23).all (row t)

theorem size_mul (a b : G) : size (a*b)=size a*size b := by
  rw [size,Zsqrtd.norm_mul,Int.natAbs_mul]
  rfl

theorem size_pow (a : G) (j : ℕ) : size (a^j)=size a^j := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; decide
  | succ j ih => rw [pow_succ,size_mul,ih,pow_succ]

theorem size_pos {a : G} (h : a≠0) : 0 < size a :=
  Int.natAbs_pos.mpr (mt GaussianInt.norm_eq_zero.mp h)

private theorem size_bound {z : G} {l : ℕ} (h : size z < (l+1)^2) :
    z.re.natAbs ≤ l ∧ z.im.natAbs ≤ l := by
  rw [size,GaussianInt.natAbs_norm_eq] at h
  constructor
  · by_contra! e
    nlinarith only [h, Nat.mul_self_le_mul_self e, Nat.zero_le (z.im.natAbs*z.im.natAbs)]
  · by_contra! e
    nlinarith only [h, Nat.mul_self_le_mul_self e, Nat.zero_le (z.re.natAbs*z.re.natAbs)]

private theorem unit_four {u : G} (hu : IsUnit u) : u^4=1 := by
  have h : size u = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
  obtain ⟨hx,hy⟩ := size_bound (z:=u) (l:=1) (by rw [h];decide)
  obtain ⟨x,y⟩ := u
  change x.natAbs ≤ 1 at hx
  change y.natAbs ≤ 1 at hy
  have : -1 ≤ x := by omega
  have : x ≤ 1 := by omega
  have : -1 ≤ y := by omega
  have : y ≤ 1 := by omega
  interval_cases x <;> interval_cases y <;> first | decide +kernel | revert h;decide +kernel

theorem size_four {u : G} (hu : u^4=1) : size u=1 := by
  have h := congrArg size hu
  rw [size_pow] at h
  exact (Nat.pow_left_inj (by decide : (4:ℕ)≠0)).mp (show size u^4=1^4 by rw [h];decide)

private theorem primeDy : Prime dy := by
  apply irreducible_iff_prime.mp
  have he : size dy=2 := by decide
  refine ⟨fun h => ?_,?_⟩
  · have : size dy=1 := Zsqrtd.norm_eq_one_iff.mpr h
    omega
  intro a b hab
  rw [hab,size_mul] at he
  have hd : size a ∣ 2 := ⟨_,he.symm⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
  · exact .inl (Zsqrtd.norm_eq_one_iff.mp h)
  · rw [h] at he
    exact .inr (Zsqrtd.norm_eq_one_iff.mp (show size b=1 by omega))

private theorem primeThree : Prime (3:G) := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply irreducible_iff_prime.mp
  by_contra h
  obtain ⟨i,j,e⟩ := GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible 3 (by simpa using h)
  have hi : i ≤ 1 := by nlinarith [Nat.zero_le (j^2)]
  have hj : j ≤ 1 := by nlinarith [Nat.zero_le (i^2)]
  interval_cases i <;> interval_cases j <;> norm_num at e

private theorem normT {t : G} (ht : t ∣ 20736) :
    ∃ (i j : ℕ) (u : G), i ≤ 16 ∧ j ≤ 4 ∧ u^4=1 ∧ t=th i j*u := by
  rw [show (20736:G)=dy^16*3^4 by decide +kernel] at ht
  obtain ⟨d,e,h₁,h₂,rfl⟩ := dvd_mul.mp ht
  obtain ⟨i,hi,hᵢ⟩ := (dvd_prime_pow primeDy 16).mp h₁
  obtain ⟨j,hj,hⱼ⟩ := (dvd_prime_pow primeThree 4).mp h₂
  obtain ⟨u,hu⟩ := (hᵢ.mul_mul hⱼ).symm
  exact ⟨i,j,u,hi,hj,unit_four u.isUnit,hu.symm⟩

private theorem normN {n : G} (hn : size n ≤ 7) (hn' : n≠0) :
    ∃ u : G, u^4=1 ∧ u*n ∈ reps := by
  obtain ⟨hx,hy⟩ := size_bound (l:=2) (show size n<9 by omega)
  let f := fun i j : ℕ => (⟨(i:ℤ)-2,(j:ℤ)-2⟩:G)
  have all : ∀ i j : Fin 5, size (f i j) ≤ 7 → f i j ≠ 0 →
      [1,-1,ii,-ii].any (fun u => decide (u^4=1 ∧ u*f i j ∈ reps)) = true := by
    unfold f
    decide +kernel
  let i : Fin 5 := ⟨(n.re+2).toNat,by omega⟩
  let j : Fin 5 := ⟨(n.im+2).toNat,by omega⟩
  have e : f i j=n := by
    apply Zsqrtd.ext <;> simp only [f,i,j] <;> omega
  have h := all i j
  rw [e] at h
  obtain ⟨u,_,hu⟩ := List.any_eq_true.mp (h hn hn')
  exact ⟨u, of_decide_eq_true hu⟩

theorem size_n {n : G} (hn : size n ≤ 7) (hn' : n ≠ 0) : size n ≤ 5 := by
  obtain ⟨u,hu,hr⟩ := normN hn hn'
  have h : size (u*n) ≤ 5 := by
    have : reps.all (fun n => decide (size n ≤ 5)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this _ hr)
  simpa [size_mul,size_four hu] using h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
private theorem normD {D : G} (hn : size D ≤ 9) (hn' : D≠0) :
    ∃ (r u : G) (i : ℕ), r ∈ denoms ∧ u^4=1 ∧ D=r*u*dy^i := by
  obtain ⟨hx,hy⟩ := size_bound (l:=3) (show size D<16 by omega)
  let f := fun i j : ℕ => (⟨(i:ℤ)-3,(j:ℤ)-3⟩:G)
  have all : ∀ i j : Fin 7, size (f i j) ≤ 9 → f i j ≠ 0 →
      denoms.any (fun r => [1,-1,ii,-ii].any (fun u => (List.range 4).any fun k =>
        decide (u^4=1 ∧ f i j=r*u*dy^k))) = true := by
    unfold f
    decide +kernel
  let i : Fin 7 := ⟨(D.re+3).toNat,by omega⟩
  let j : Fin 7 := ⟨(D.im+3).toNat,by omega⟩
  have e : f i j=D := by
    apply Zsqrtd.ext <;> simp only [f,i,j] <;> omega
  have h := all i j
  rw [e] at h
  obtain ⟨r,hr,h₁⟩ := List.any_eq_true.mp (h hn hn')
  obtain ⟨u,_,h₂⟩ := List.any_eq_true.mp h₁
  obtain ⟨k,_,h₃⟩ := List.any_eq_true.mp h₂
  exact ⟨r,u,k,hr,of_decide_eq_true h₃⟩

private lemma parity (d : G) (hd : d=1 ∨ d=dy) (i : ℕ) :
    ∃ a b : G, (a=1 ∨ a=dy) ∧ d*dy^i = a*b^2 := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, d=dy^j := by
    rcases hd with h|h
    · exact ⟨0,by rw [h,pow_zero]⟩
    · exact ⟨1,by rw [h,pow_one]⟩
  rw [← pow_add]
  refine ⟨dy^((j+i) % 2),dy^((j+i)/2),?_,?_⟩
  · rcases Nat.mod_two_eq_zero_or_one (j+i) with h|h <;> simp [h]
  · rw [← pow_mul,← pow_add]
    congr 1
    omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_0_0 : table 0 0=true := by
  unfold table
  rw [show th 0 0 = ⟨1,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_0_1 : table 0 1=true := by
  unfold table
  rw [show th 0 1 = ⟨3,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_0_2 : table 0 2=true := by
  unfold table
  rw [show th 0 2 = ⟨9,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_0_3 : table 0 3=true := by
  unfold table
  rw [show th 0 3 = ⟨27,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_0_4 : table 0 4=true := by
  unfold table
  rw [show th 0 4 = ⟨81,0⟩ by decide +kernel]
  decide +kernel

private lemma cert_0 (j : ℕ) (hj : j ≤ 4) : table 0 j=true := by
  interval_cases j
  · exact cert_0_0
  · exact cert_0_1
  · exact cert_0_2
  · exact cert_0_3
  · exact cert_0_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_1_0 : table 1 0=true := by
  unfold table
  rw [show th 1 0 = ⟨1,1⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_1_1 : table 1 1=true := by
  unfold table
  rw [show th 1 1 = ⟨3,3⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_1_2 : table 1 2=true := by
  unfold table
  rw [show th 1 2 = ⟨9,9⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_1_3 : table 1 3=true := by
  unfold table
  rw [show th 1 3 = ⟨27,27⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_1_4 : table 1 4=true := by
  unfold table
  rw [show th 1 4 = ⟨81,81⟩ by decide +kernel]
  decide +kernel

private lemma cert_1 (j : ℕ) (hj : j ≤ 4) : table 1 j=true := by
  interval_cases j
  · exact cert_1_0
  · exact cert_1_1
  · exact cert_1_2
  · exact cert_1_3
  · exact cert_1_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_2_0 : table 2 0=true := by
  unfold table
  rw [show th 2 0 = ⟨0,2⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_2_1 : table 2 1=true := by
  unfold table
  rw [show th 2 1 = ⟨0,6⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_2_2 : table 2 2=true := by
  unfold table
  rw [show th 2 2 = ⟨0,18⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_2_3 : table 2 3=true := by
  unfold table
  rw [show th 2 3 = ⟨0,54⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_2_4 : table 2 4=true := by
  unfold table
  rw [show th 2 4 = ⟨0,162⟩ by decide +kernel]
  decide +kernel

private lemma cert_2 (j : ℕ) (hj : j ≤ 4) : table 2 j=true := by
  interval_cases j
  · exact cert_2_0
  · exact cert_2_1
  · exact cert_2_2
  · exact cert_2_3
  · exact cert_2_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_3_0 : table 3 0=true := by
  unfold table
  rw [show th 3 0 = ⟨-2,2⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_3_1 : table 3 1=true := by
  unfold table
  rw [show th 3 1 = ⟨-6,6⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_3_2 : table 3 2=true := by
  unfold table
  rw [show th 3 2 = ⟨-18,18⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_3_3 : table 3 3=true := by
  unfold table
  rw [show th 3 3 = ⟨-54,54⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_3_4 : table 3 4=true := by
  unfold table
  rw [show th 3 4 = ⟨-162,162⟩ by decide +kernel]
  decide +kernel

private lemma cert_3 (j : ℕ) (hj : j ≤ 4) : table 3 j=true := by
  interval_cases j
  · exact cert_3_0
  · exact cert_3_1
  · exact cert_3_2
  · exact cert_3_3
  · exact cert_3_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_4_0 : table 4 0=true := by
  unfold table
  rw [show th 4 0 = ⟨-4,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_4_1 : table 4 1=true := by
  unfold table
  rw [show th 4 1 = ⟨-12,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_4_2 : table 4 2=true := by
  unfold table
  rw [show th 4 2 = ⟨-36,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_4_3 : table 4 3=true := by
  unfold table
  rw [show th 4 3 = ⟨-108,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_4_4 : table 4 4=true := by
  unfold table
  rw [show th 4 4 = ⟨-324,0⟩ by decide +kernel]
  decide +kernel

private lemma cert_4 (j : ℕ) (hj : j ≤ 4) : table 4 j=true := by
  interval_cases j
  · exact cert_4_0
  · exact cert_4_1
  · exact cert_4_2
  · exact cert_4_3
  · exact cert_4_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_5_0 : table 5 0=true := by
  unfold table
  rw [show th 5 0 = ⟨-4,-4⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_5_1 : table 5 1=true := by
  unfold table
  rw [show th 5 1 = ⟨-12,-12⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_5_2 : table 5 2=true := by
  unfold table
  rw [show th 5 2 = ⟨-36,-36⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_5_3 : table 5 3=true := by
  unfold table
  rw [show th 5 3 = ⟨-108,-108⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_5_4 : table 5 4=true := by
  unfold table
  rw [show th 5 4 = ⟨-324,-324⟩ by decide +kernel]
  decide +kernel

private lemma cert_5 (j : ℕ) (hj : j ≤ 4) : table 5 j=true := by
  interval_cases j
  · exact cert_5_0
  · exact cert_5_1
  · exact cert_5_2
  · exact cert_5_3
  · exact cert_5_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_6_0 : table 6 0=true := by
  unfold table
  rw [show th 6 0 = ⟨0,-8⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_6_1 : table 6 1=true := by
  unfold table
  rw [show th 6 1 = ⟨0,-24⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_6_2 : table 6 2=true := by
  unfold table
  rw [show th 6 2 = ⟨0,-72⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_6_3 : table 6 3=true := by
  unfold table
  rw [show th 6 3 = ⟨0,-216⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_6_4 : table 6 4=true := by
  unfold table
  rw [show th 6 4 = ⟨0,-648⟩ by decide +kernel]
  decide +kernel

private lemma cert_6 (j : ℕ) (hj : j ≤ 4) : table 6 j=true := by
  interval_cases j
  · exact cert_6_0
  · exact cert_6_1
  · exact cert_6_2
  · exact cert_6_3
  · exact cert_6_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_7_0 : table 7 0=true := by
  unfold table
  rw [show th 7 0 = ⟨8,-8⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_7_1 : table 7 1=true := by
  unfold table
  rw [show th 7 1 = ⟨24,-24⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_7_2 : table 7 2=true := by
  unfold table
  rw [show th 7 2 = ⟨72,-72⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_7_3 : table 7 3=true := by
  unfold table
  rw [show th 7 3 = ⟨216,-216⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_7_4 : table 7 4=true := by
  unfold table
  rw [show th 7 4 = ⟨648,-648⟩ by decide +kernel]
  decide +kernel

private lemma cert_7 (j : ℕ) (hj : j ≤ 4) : table 7 j=true := by
  interval_cases j
  · exact cert_7_0
  · exact cert_7_1
  · exact cert_7_2
  · exact cert_7_3
  · exact cert_7_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_8_0 : table 8 0=true := by
  unfold table
  rw [show th 8 0 = ⟨16,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_8_1 : table 8 1=true := by
  unfold table
  rw [show th 8 1 = ⟨48,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_8_2 : table 8 2=true := by
  unfold table
  rw [show th 8 2 = ⟨144,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_8_3 : table 8 3=true := by
  unfold table
  rw [show th 8 3 = ⟨432,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_8_4 : table 8 4=true := by
  unfold table
  rw [show th 8 4 = ⟨1296,0⟩ by decide +kernel]
  decide +kernel

private lemma cert_8 (j : ℕ) (hj : j ≤ 4) : table 8 j=true := by
  interval_cases j
  · exact cert_8_0
  · exact cert_8_1
  · exact cert_8_2
  · exact cert_8_3
  · exact cert_8_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_9_0 : table 9 0=true := by
  unfold table
  rw [show th 9 0 = ⟨16,16⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_9_1 : table 9 1=true := by
  unfold table
  rw [show th 9 1 = ⟨48,48⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_9_2 : table 9 2=true := by
  unfold table
  rw [show th 9 2 = ⟨144,144⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_9_3 : table 9 3=true := by
  unfold table
  rw [show th 9 3 = ⟨432,432⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_9_4 : table 9 4=true := by
  unfold table
  rw [show th 9 4 = ⟨1296,1296⟩ by decide +kernel]
  decide +kernel

private lemma cert_9 (j : ℕ) (hj : j ≤ 4) : table 9 j=true := by
  interval_cases j
  · exact cert_9_0
  · exact cert_9_1
  · exact cert_9_2
  · exact cert_9_3
  · exact cert_9_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_10_0 : table 10 0=true := by
  unfold table
  rw [show th 10 0 = ⟨0,32⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_10_1 : table 10 1=true := by
  unfold table
  rw [show th 10 1 = ⟨0,96⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_10_2 : table 10 2=true := by
  unfold table
  rw [show th 10 2 = ⟨0,288⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_10_3 : table 10 3=true := by
  unfold table
  rw [show th 10 3 = ⟨0,864⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_10_4 : table 10 4=true := by
  unfold table
  rw [show th 10 4 = ⟨0,2592⟩ by decide +kernel]
  decide +kernel

private lemma cert_10 (j : ℕ) (hj : j ≤ 4) : table 10 j=true := by
  interval_cases j
  · exact cert_10_0
  · exact cert_10_1
  · exact cert_10_2
  · exact cert_10_3
  · exact cert_10_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_11_0 : table 11 0=true := by
  unfold table
  rw [show th 11 0 = ⟨-32,32⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_11_1 : table 11 1=true := by
  unfold table
  rw [show th 11 1 = ⟨-96,96⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_11_2 : table 11 2=true := by
  unfold table
  rw [show th 11 2 = ⟨-288,288⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_11_3 : table 11 3=true := by
  unfold table
  rw [show th 11 3 = ⟨-864,864⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_11_4 : table 11 4=true := by
  unfold table
  rw [show th 11 4 = ⟨-2592,2592⟩ by decide +kernel]
  decide +kernel

private lemma cert_11 (j : ℕ) (hj : j ≤ 4) : table 11 j=true := by
  interval_cases j
  · exact cert_11_0
  · exact cert_11_1
  · exact cert_11_2
  · exact cert_11_3
  · exact cert_11_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_12_0 : table 12 0=true := by
  unfold table
  rw [show th 12 0 = ⟨-64,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_12_1 : table 12 1=true := by
  unfold table
  rw [show th 12 1 = ⟨-192,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_12_2 : table 12 2=true := by
  unfold table
  rw [show th 12 2 = ⟨-576,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_12_3 : table 12 3=true := by
  unfold table
  rw [show th 12 3 = ⟨-1728,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_12_4 : table 12 4=true := by
  unfold table
  rw [show th 12 4 = ⟨-5184,0⟩ by decide +kernel]
  decide +kernel

private lemma cert_12 (j : ℕ) (hj : j ≤ 4) : table 12 j=true := by
  interval_cases j
  · exact cert_12_0
  · exact cert_12_1
  · exact cert_12_2
  · exact cert_12_3
  · exact cert_12_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_13_0 : table 13 0=true := by
  unfold table
  rw [show th 13 0 = ⟨-64,-64⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_13_1 : table 13 1=true := by
  unfold table
  rw [show th 13 1 = ⟨-192,-192⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_13_2 : table 13 2=true := by
  unfold table
  rw [show th 13 2 = ⟨-576,-576⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_13_3 : table 13 3=true := by
  unfold table
  rw [show th 13 3 = ⟨-1728,-1728⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_13_4 : table 13 4=true := by
  unfold table
  rw [show th 13 4 = ⟨-5184,-5184⟩ by decide +kernel]
  decide +kernel

private lemma cert_13 (j : ℕ) (hj : j ≤ 4) : table 13 j=true := by
  interval_cases j
  · exact cert_13_0
  · exact cert_13_1
  · exact cert_13_2
  · exact cert_13_3
  · exact cert_13_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_14_0 : table 14 0=true := by
  unfold table
  rw [show th 14 0 = ⟨0,-128⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_14_1 : table 14 1=true := by
  unfold table
  rw [show th 14 1 = ⟨0,-384⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_14_2 : table 14 2=true := by
  unfold table
  rw [show th 14 2 = ⟨0,-1152⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_14_3 : table 14 3=true := by
  unfold table
  rw [show th 14 3 = ⟨0,-3456⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_14_4 : table 14 4=true := by
  unfold table
  rw [show th 14 4 = ⟨0,-10368⟩ by decide +kernel]
  decide +kernel

private lemma cert_14 (j : ℕ) (hj : j ≤ 4) : table 14 j=true := by
  interval_cases j
  · exact cert_14_0
  · exact cert_14_1
  · exact cert_14_2
  · exact cert_14_3
  · exact cert_14_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_15_0 : table 15 0=true := by
  unfold table
  rw [show th 15 0 = ⟨128,-128⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_15_1 : table 15 1=true := by
  unfold table
  rw [show th 15 1 = ⟨384,-384⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_15_2 : table 15 2=true := by
  unfold table
  rw [show th 15 2 = ⟨1152,-1152⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_15_3 : table 15 3=true := by
  unfold table
  rw [show th 15 3 = ⟨3456,-3456⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_15_4 : table 15 4=true := by
  unfold table
  rw [show th 15 4 = ⟨10368,-10368⟩ by decide +kernel]
  decide +kernel

private lemma cert_15 (j : ℕ) (hj : j ≤ 4) : table 15 j=true := by
  interval_cases j
  · exact cert_15_0
  · exact cert_15_1
  · exact cert_15_2
  · exact cert_15_3
  · exact cert_15_4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_16_0 : table 16 0=true := by
  unfold table
  rw [show th 16 0 = ⟨256,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_16_1 : table 16 1=true := by
  unfold table
  rw [show th 16 1 = ⟨768,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_16_2 : table 16 2=true := by
  unfold table
  rw [show th 16 2 = ⟨2304,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_16_3 : table 16 3=true := by
  unfold table
  rw [show th 16 3 = ⟨6912,0⟩ by decide +kernel]
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private lemma cert_16_4 : table 16 4=true := by
  unfold table
  rw [show th 16 4 = ⟨20736,0⟩ by decide +kernel]
  decide +kernel

private lemma cert_16 (j : ℕ) (hj : j ≤ 4) : table 16 j=true := by
  interval_cases j
  · exact cert_16_0
  · exact cert_16_1
  · exact cert_16_2
  · exact cert_16_3
  · exact cert_16_4
private lemma certified (i j : ℕ) (hi : i ≤ 16) (hj : j ≤ 4) : table i j=true := by
  interval_cases i
  · exact cert_0 j hj
  · exact cert_1 j hj
  · exact cert_2 j hj
  · exact cert_3 j hj
  · exact cert_4 j hj
  · exact cert_5 j hj
  · exact cert_6 j hj
  · exact cert_7 j hj
  · exact cert_8 j hj
  · exact cert_9 j hj
  · exact cert_10 j hj
  · exact cert_11 j hj
  · exact cert_12 j hj
  · exact cert_13 j hj
  · exact cert_14 j hj
  · exact cert_15 j hj
  · exact cert_16 j hj
private lemma prohibited (i j : ℕ) (htab : table i j=true)
    {r m n : G} (ht : size (th i j) ≤ 63000) (hn : n ∈ reps)
    (hr : r ∈ denoms) (hrb : size r ^ 5 * size (th i j) ≤ 63000)
    (hm : m ≠ 0) (hk : size (th i j*m^5) ≤ 14400000000)
    (hp : pass (r*th i j*jac (th i j*m^5) (144*n^5))=true) :
    jac (th i j*m^5) (144*n^5)=0 := by
  have hi : th i j ≠ 0 := mul_ne_zero (pow_ne_zero i (by decide)) (pow_ne_zero j (by decide))
  rw [size_mul,size_pow] at hk
  have hb : size m < (11+1)^2 := by
    by_contra! e
    have hd := Nat.mul_le_mul (size_pos hi) (Nat.pow_le_pow_left e 5)
    omega
  obtain ⟨hx,hy⟩ := size_bound hb
  let x := (m.re+11).toNat
  let y := (m.im+11).toNat
  have hx' : x ∈ List.range 23 := List.mem_range.mpr (by unfold x;omega)
  have hy' : y ∈ List.range 23 := List.mem_range.mpr (by unfold y;omega)
  have em : (⟨(x:ℤ)-11,(y:ℤ)-11⟩ : G)=m := by
    apply Zsqrtd.ext <;> simp only [x,y] <;> omega
  simp only [table,ite_eq_right (not_lt_of_ge ht)] at htab
  have hrow := List.all_eq_true.mp htab x hx'
  unfold row at hrow
  have hw := List.all_eq_true.mp hrow y hy'
  rw [em] at hw
  simp only [checkM, ite_eq_right (not_or.mpr ⟨hm,not_lt_of_ge hk⟩)] at hw
  have h := List.all_eq_true.mp hw n hn
  have h₁ := List.all_eq_true.mp h r hr
  simpa only [decide_eq_false (not_lt_of_ge hrb), screen_pass _ _ _ _ hp, Bool.not_true,
    Bool.false_or, decide_eq_true_eq] using h₁

private lemma jac_scale (a k l : G) : jac (a*k) (a*l)=a^6*jac k l := by
  unfold jac
  ring

theorem rejectCore {r t m n d s z : G} (hr : r ∈ denoms) (hrb : size r ^ 5 * size t ≤ 63000) (hd : d=1 ∨ d=dy)
    (hs : s^4=1) (htd : t ∣ 20736) (ht : size t ≤ 63000)
    (hn : size n ≤ 7) (hn' : n≠0) (hm : m≠0)
    (hk : size (t*m^5) ≤ 14400000000)
    (hw : jac (t*m^5) (144*n^5) ≠ 0)
    (he : r * t * jac (t*m^5) (144*n^5) = s*d*z^2) : False := by
  obtain ⟨i,j,u,hi,hj,hu,hut⟩ := normT htd
  obtain ⟨v,hv,hvn⟩ := normN hn hn'
  have un : u≠0 := by intro e; rw [e] at hu; exact (by decide : (0:G)^4≠1) hu
  have vn : v≠0 := by intro e; rw [e] at hv; exact (by decide : (0:G)^4≠1) hv
  have k1 : th i j * (u*v*m)^5 = v * (t*m^5) := by
    rw [hut,mul_pow,mul_pow,show (5:ℕ)=4+1 by decide,pow_add u,pow_add v,hu,hv]
    ring
  have l1 : 144*(v*n)^5 = v*(144*n^5) := by
    rw [mul_pow,show (5:ℕ)=4+1 by decide,pow_add v,hv]
    ring
  have w1 : jac (th i j*(u*v*m)^5) (144*(v*n)^5) =
      v^6 * jac (t*m^5) (144*n^5) := by rw [k1,l1,jac_scale]
  have ht' : size (th i j) ≤ 63000 := by simpa only [hut,size_mul,size_four hu,mul_one] using ht
  have hk' : size (th i j*(u*v*m)^5) ≤ 14400000000 := by
    rw [k1,size_mul,size_four hv,one_mul]
    exact hk
  have hp : pass (r*th i j * jac (th i j*(u*v*m)^5) (144*(v*n)^5))=true := by
    have hh : th i j*v^6 = u^3*v^6*t := by
      rw [hut,show u^3*v^6*(th i j*u)=th i j*v^6*u^4 by ring,hu,mul_one]
    rw [w1]
    have hmul : ∀ w : G, r * th i j * (v^6*w) = u^3*v^6*(r*t*w) := by
      intro w
      calc
        _ = r*(th i j*v^6)*w := by ring
        _ = _ := by rw [hh];ring
    rw [hmul,he,← mul_assoc,← mul_assoc]
    exact pass_sq _ _ _ (by rw [mul_pow,mul_pow,← pow_mul,← pow_mul,
      mul_comm 3 4,mul_comm 6 4,pow_mul u,pow_mul v,hu,hv,hs];simp) hd
  have hrb' : size r^5 * size (th i j) ≤ 63000 := by
    simpa only [hut,size_mul,size_four hu,mul_one] using hrb
  have bad := prohibited i j (certified i j hi hj) ht' hvn hr hrb'
    (mul_ne_zero (mul_ne_zero un vn) hm) hk' hp
  rw [w1] at bad
  exact (mul_ne_zero (pow_ne_zero 6 vn) hw) bad


theorem reject {t m n d s z D : G} (hd : d=1 ∨ d=dy)
    (hs : s^4=1) (htd : t ∣ 20736) (ht : size (t*D^5) ≤ 63000)
    (ht' : t≠0) (hD : D≠0) (hn : size n ≤ 7) (hn' : n≠0) (hm : m≠0)
    (hk : size (t*m^5) ≤ 14400000000)
    (hw : jac (t*m^5) (144*n^5) ≠ 0)
    (he : t * jac (t*m^5) (144*n^5) = s*d*D*z^2) : False := by
  rw [size_mul,size_pow,mul_comm] at ht
  have hh : size D ≤ 9 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.pow_le_pow_left h 5) (size_pos ht')
    change (100000:ℕ) ≤ size D^5 * size t at this
    omega
  have ht₀ : size t ≤ 63000 :=
    (Nat.le_mul_of_pos_left _ (pow_pos (size_pos hD) 5)).trans ht
  obtain ⟨r,u,i,hr,hu,e⟩ := normD hh hD
  obtain ⟨a,b,ha,hb⟩ := parity d hd i
  have hrb : size r^5 * size t ≤ 63000 := by
    have hle : size r ≤ size D := by
      rw [e,size_mul,size_mul,size_four hu,mul_one]
      exact Nat.le_mul_of_pos_right _ (size_pos (pow_ne_zero i primeDy.ne_zero))
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 5)).trans ht
  refine rejectCore (s:=s*u) (z:=r*z*b) hr hrb ha (by rw [mul_pow,hs,hu,mul_one])
    htd ht₀ hn hn' hm hk hw ?_
  rw [mul_assoc,he,e]
  linear_combination r^2*s*u*z^2*hb

end GKlein.CZero
