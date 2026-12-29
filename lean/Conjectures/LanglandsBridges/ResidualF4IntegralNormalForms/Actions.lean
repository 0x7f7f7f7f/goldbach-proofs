import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.RootSystem

noncomputable section
namespace RankOne

structure Split {K : Type} [Field K] (r : K) where
  z : K → K
  h : K → K
  expand : ∀ v, v = (z v)^2 + r*(h v)^2
  sep : ∀ x y : K, x^2 + r*y^2 = 0 → x = 0 ∧ y = 0

variable (k : Type) [Field k]

abbrev O := PowerSeries k
abbrev F := FractionRing (O k)
abbrev ι := algebraMap (O k) (F k)
def t : F k := ι k PowerSeries.X
def c : k →+* F k := (ι k).comp PowerSeries.C
def pole (m : ℕ) (x : F k) : Prop := ∃ p : O k, (t k)^m * x = ι k p
def ct (r₀ : O k) : F k := c k (PowerSeries.constantCoeff r₀)
def rr (r₀ : O k) : F k := ι k r₀ + ct k r₀

end RankOne
end

noncomputable section
namespace RankOne
open QME


abbrev W (K : Type) := List (D × K)
abbrev Cell (K : Type) := Bool × K × K × K
abbrev Mat (K : Type) := Matrix (Fin 2) (Fin 2) K

def a : Fin 14 → D :=
  ![![0,1,0,0,0,0],![1,1,0,0,0,0],![1,1,1,0,0,0],
    ![1,1,1,0,1,0],![1,1,1,1,0,0],![2,1,1,0,1,0],
    ![1,1,1,1,1,0],![2,1,1,1,1,0],![1,1,1,1,1,1],
    ![2,1,2,1,1,0],![2,1,1,1,1,1],![2,1,2,1,1,1],
    ![2,1,2,1,2,1],![3,1,2,1,2,1]]

def rb : D := ![1,0,1,0,1,0]
def rc : D := ![1,0,1,1,0,0]
def rd : D := flip rc
def ρ : D := ![1,0,1,1,1,1]

variable {K : Type} [Field K]

def valid (w : W K) : Prop := ∀ p ∈ w, root p.1

def act : W K → M K →ₗ[K] M K
  | [] => LinearMap.id
  | (s,z)::w =>
    if flip s = s then (T s z).comp (act w)
    else (T (flip s) z).comp ((T s z).comp (act w))

lemma act_nil (X : M K) : act [] X = X := by rw [act]; rfl

lemma act_cons (p : D × K) (w : W K) (X : M K) :
    act (p::w) X = folded p.1 p.2 (act w X) := by
  rcases p with ⟨s,z⟩
  simp only [act, folded]
  split <;> rfl

lemma act_append (u w : W K) (X : M K) :
    act (u++w) X = act u (act w X) := by
  induction u with
  | nil => rw [List.nil_append,act_nil]
  | cons p u ih => rw [List.cons_append,act_cons,ih,act_cons]

def upper (r x y z : K) : W K :=
  [(a 0,x),(a 9,r*x),(a 10,r*x),(a 3,y),(a 4,y),(a 13,r*y),(θ,z)]

def sw (K : Type) [Field K] : W K := [(θ,1),(-θ,1),(θ,1)]

def lin (f : K) : W K := [(rb,f),(rc,f)]
def low (f : K) : W K := [(-rb,f),(-rc,f)]
def rev (K : Type) [Field K] : W K := lin 1 ++ low 1 ++ lin 1
def sr (K : Type) [Field K] : W K := [(e 1,1),(-e 1,1),(e 1,1)]

def shift (m : ℕ) (s : D) : ℤ :=
  ((m / 2 : ℕ) : ℤ) * s 1 +
  (if m % 2 = 0 then 0 else s 0 - s 1)

def tor (p : K) (m : ℕ) : M K →ₗ[K] M K where
  toFun := fun X => (X.1, fun s : R => p ^ (shift m s.val) * X.2 s)
  map_add' := by intros; simp [mul_add, Pi.add_def]
  map_smul' := by
    intro z X
    refine Prod.ext rfl (funext fun s => ?_)
    change p ^ (shift m s.val) * (z * X.2 s) = z * (p ^ (shift m s.val) * X.2 s)
    ring

def cell (r : K) (p : Cell K) : W K :=
  let w := upper r p.2.1 p.2.2.1 p.2.2.2
  if p.1 then sw K ++ w ++ sw K else w

def image (r : K) (p : Cell K) : Mat K :=
  let v := p.2.2.2 ^ 2 + r * (p.2.2.1 ^ 2 + r * p.2.1 ^ 2) ^ 2
  if p.1 then !![1,0;v,1] else !![1,v;0,1]

def proj (r : K) (w : List (Cell K)) : Mat K := (w.map (image r)).prod
def G (r : K) (w : List (Cell K)) := act (w.flatMap (cell r))
def ψ (r : K) (X : M K) : K := cf (e 0) X + cf (e 2) X + cf (e 3) X + r * cf (-ρ) X

variable {k : Type} [Field k]

def integral (w : W (F k)) : Prop := ∀ p ∈ w, root p.1 ∧ pole k 0 p.2

def base (k : Type) [Field k] : Set (M (F k)) := {X |
  Mirror X X ∧ (∀ i, pole k 0 (X.1 i)) ∧ (∀ s, pole k 0 (cf s X))}

def same (g h : M (F k) → M (F k)) : Prop := g '' base k = h '' base k

def pos (g : M (F k) → M (F k)) (m : ℕ) : Prop :=
  ∃ w : W (F k), integral w ∧ same g (act w ∘ tor (t k) m)

def atMost (m : ℕ) (A : Mat (F k)) : Prop := ∀ i j, pole k m (A i j)
def dist (A : Mat (F k)) (m : ℕ) : Prop :=
  atMost m A ∧ (∀ n, atMost n A → m ≤ n)

def constant (v : M (F k)) : Prop :=
  Mirror v v ∧ v ≠ 0 ∧ (∀ i, v.1 i ∈ Set.range (c k)) ∧ (∀ s, cf s v ∈ Set.range (c k))

def flag (r : F k) (m : ℕ) (v : M (F k)) : Prop :=
  ∃ (w : List (Cell (F k))) (u : W (F k)) (z : k), dist (proj r w) m ∧ integral u ∧
    same (G r w) (act u ∘ tor (t k) 2) ∧ z ≠ 0 ∧
    ∃ h ∈ base k, act u (E (-θ)) = c k z • v + t k • h

def lev (w : W (F k)) : Prop :=
  ∀ p ∈ w, root p.1 ∧ p.1 1 = 0 ∧ (∀ i, 0 ≤ p.1 i) ∧ p.2 ∈ Set.range (c k)

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

def Preserves (f : M K →ₗ[K] M K) : Prop :=
  ∀ x y, f (br x y) = br (f x) (f y)

lemma Preserves.comp {f g : M K →ₗ[K] M K} (hf : Preserves f) (hg : Preserves g) :
    Preserves (f.comp g) := by
  intro x y
  rw [LinearMap.comp_apply,hg,hf]
  rfl

lemma tor_H (p : K) (m : ℕ) (s : D) : tor p m (H s) = H s := by
  refine Prod.ext rfl ?_
  funext r
  exact mul_zero _

lemma tor_E (p : K) (m : ℕ) (s : D) : tor p m (E s) = p ^ (shift m s) • E s := by
  apply Prod.ext
  · simp [tor,E]
  funext r
  change p ^ (shift m r.val) * (if r.val = s then (1 : K) else 0) =
    p ^ (shift m s) * (if r.val = s then (1 : K) else 0)
  split
  · rename_i h
    rw [h]
  · rw [mul_zero,mul_zero]

lemma shift_add (m : ℕ) (r s : D) : shift m (r+s) = shift m r + shift m s := by
  simp only [shift,Pi.add_apply]
  split <;> ring

lemma shift_neg (m : ℕ) (r : D) : shift m (-r) = -shift m r := by
  simp only [shift,Pi.neg_apply]
  split <;> ring

lemma tor_preserves {p : K} (hp : p ≠ 0) (m : ℕ) : Preserves (tor p m) := by
  apply testM (fun x => ∀ y, tor p m (br x y) = br (tor p m x) (tor p m y))
  · intro r
    apply testM
    · intro s
      simp only [br_HH,tor_H,map_zero]
    · intro s hs
      rw [br_HE _ _ hs,map_smul,tor_E,tor_H,map_smul,br_HE _ _ hs,smul_comm]
    · intro x y hx hy
      simp only [map_add,hx,hy]
    · intro c x hx
      simp only [map_smul,hx]
  · intro r hr
    apply testM
    · intro s
      rw [br_EH _ _ hr,map_smul,tor_E,tor_H,map_smul,LinearMap.smul_apply,
        br_EH _ _ hr,smul_comm]
    · intro s hs
      rw [tor_E,tor_E,map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm,
        ← zpow_add₀ hp,br_EE _ _ hr hs]
      split
      · rename_i h
        rw [h,shift_neg,add_neg_cancel,zpow_zero,one_smul,tor_H]
      · rw [tor_E,shift_add]
    · intro x y hx hy
      simp only [map_add,hx,hy]
    · intro c x hx
      simp only [map_smul,hx]
  · intro x y hx hy z
    simp only [map_add,LinearMap.add_apply,hx,hy]
  · intro c x hx z
    simp only [map_smul,LinearMap.smul_apply,hx]

variable [CharP K 2]

lemma T_preserves {r : D} (hr : root r) (z : K) : Preserves (T r z) := by
  intro x y
  exact (orbit_br br_comm (br_jac jac_roots) br_extremal br_sq [(r,z)]
    (by simpa using hr) x y).symm

lemma act_preserves (w : W K) (hw : valid w) : Preserves (act w) := by
  induction w with
  | nil => intro x y; rfl
  | cons p w ih =>
    rcases p with ⟨r,z⟩
    obtain ⟨hr,hw⟩ := List.forall_mem_cons.mp hw
    rw [act]
    split
    · exact (T_preserves hr z).comp (ih hw)
    · exact (T_preserves ((pFlipRoot r).mpr hr) z).comp ((T_preserves hr z).comp (ih hw))

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

abbrev Pair (K : Type) := K × K

structure Quad (K : Type) where
  x : Pair K
  y : Pair K
  s : Pair K
  v : Pair K

def up (x : K) : Mat K := !![1,x;0,1]
def down (x : K) : Mat K := !![1,0;x,1]
def ref (K : Type) [Field K] : Mat K := !![0,1;1,0]
def diag (x : K) : Mat K := !![x,0;0,x⁻¹]

namespace Split
variable [CharP K 2] {r : K} (s : Split r)

lemma unique (v a b : K) (hv : v = a^2+r*b^2) : s.z v = a ∧ s.h v = b := by
  have h1 : ∀ x y : K, (x+y)^2 = x^2 + y^2 := by
    intro x y
    rw [add_sq,CharTwo.two_eq_zero (R := K),zero_mul,zero_mul,add_zero]
  have he : (s.z v + a)^2 + r*(s.h v + b)^2 = 0 := by
    rw [h1,h1,show s.z v ^ 2 + a^2 + r*(s.h v ^ 2 + b^2) =
      (s.z v ^ 2+r*s.h v ^ 2)+(a^2+r*b^2) by ring,← hv,← s.expand]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨ha,hb⟩ := s.sep _ _ he
  exact ⟨(eq_neg_of_add_eq_zero_left ha).trans (CharTwo.neg_eq _),
    (eq_neg_of_add_eq_zero_left hb).trans (CharTwo.neg_eq _)⟩

lemma zero : s.z 0 = 0 ∧ s.h 0 = 0 := s.unique _ _ _ (by simp)
lemma one : s.z 1 = 1 ∧ s.h 1 = 0 := s.unique _ _ _ (by simp)
lemma sq (x : K) : s.z (x^2) = x ∧ s.h (x^2) = 0 := s.unique _ _ _ (by simp)
lemma rat : s.z r = 0 ∧ s.h r = 1 := s.unique _ _ _ (by simp)

lemma add (x y : K) : s.z (x+y) = s.z x + s.z y ∧ s.h (x+y) = s.h x + s.h y := by
  apply s.unique
  conv_lhs => rw [s.expand x,s.expand y]
  rw [add_sq,add_sq,CharTwo.two_eq_zero (R := K)]
  ring

lemma mul (x y : K) :
    s.z (x*y) = s.z x * s.z y + r * s.h x * s.h y ∧
    s.h (x*y) = s.z x * s.h y + s.h x * s.z y := by
  apply s.unique
  conv_lhs => rw [s.expand x,s.expand y]
  rw [add_sq,add_sq,CharTwo.two_eq_zero (R := K)]
  ring

lemma h_sq_mul (x y : K) : s.h (x^2*y) = x*s.h y := by
  rw [(s.mul _ _).2,(s.sq x).1,(s.sq x).2,zero_mul,add_zero]

lemma h_mul_sq (x y : K) : s.h (x*y)^2 = x*(s.h y)^2+y*(s.h x)^2 := by
  rw [(s.mul _ _).2,add_sq,CharTwo.two_eq_zero (R := K),zero_mul,zero_mul,add_zero]
  conv_rhs => lhs; lhs; rw [s.expand x]
  conv_rhs => rhs; lhs; rw [s.expand y]
  symm
  linear_combination r*(s.h x)^2*(s.h y)^2 * (CharTwo.two_eq_zero (R := K))

def m (v : K) : Pair K →ₗ[K] Pair K where
  toFun := fun X => (s.z v * X.1 + s.h v * X.2, r * s.h v * X.1 + s.z v * X.2)
  map_add' := by
    intro x y
    ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' := by
    intro a x
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring

lemma m_add (x y : K) (v : Pair K) : s.m (x+y) v = s.m x v + s.m y v := by
  ext <;> simp only [m, LinearMap.coe_mk,AddHom.coe_mk, (s.add _ _).1,(s.add _ _).2,
    Prod.fst_add,Prod.snd_add] <;> ring

lemma m_mul (x y : K) (v : Pair K) : s.m (x*y) v = s.m x (s.m y v) := by
  ext <;> simp only [m, LinearMap.coe_mk,AddHom.coe_mk,(s.mul _ _).1,(s.mul _ _).2] <;> ring

lemma m_zero (v : Pair K) : s.m 0 v = 0 := by simp [m,s.zero.1,s.zero.2]
lemma m_one (v : Pair K) : s.m 1 v = v := by simp [m,s.one.1,s.one.2]

def twist (a b c d : K) : K :=
  d*s.h a^2 + c*s.h b^2 + s.h (a*b) * s.h (c*d)

lemma twist_ref (a b c d : K) (hd : a*d + b*c = 1) :
    s.twist c d a b = s.twist a b c d := by
  have h : s.h (a*d) = s.h (b*c) := by
    have he := (s.add (a*d) (b*c)).2
    rw [hd,s.one.2] at he
    exact (eq_neg_of_add_eq_zero_left he.symm).trans (CharTwo.neg_eq _)
  have hx := congrArg (fun x : K => x^2) h
  rw [s.h_mul_sq,s.h_mul_sq] at hx
  unfold twist
  linear_combination hx + (b*(s.h c)^2 - d*(s.h a)^2) * (CharTwo.two_eq_zero (R := K))

lemma h_up (a b c d t : K) (hd : a*d+b*c = 1) :
    s.h ((a+t*c)*(b+t*d)) = s.h (a*b) + t*s.h (c*d) + s.h t := by
  rw [show (a+t*c)*(b+t*d) = a*b+t^2*(c*d)+t by linear_combination t*hd,
    (s.add _ _).2,(s.add _ _).2,s.h_sq_mul]

lemma twist_up (a b c d t : K) (hd : a*d+b*c = 1) :
    s.twist (a+t*c) (b+t*d) c d = s.twist a b c d + s.h t*s.h (c*d) := by
  unfold twist
  rw [s.h_up _ _ _ _ _ hd,(s.add a _).2,(s.add b _).2,add_sq,add_sq,
    CharTwo.two_eq_zero (R := K),s.h_mul_sq t c,s.h_mul_sq t d]
  have hh := s.h_mul_sq c d
  linear_combination t*hh + (c*d*s.h t^2 + t*(c*s.h d^2+d*s.h c^2)) *
    (CharTwo.two_eq_zero (R := K))

end Split

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

lemma down_eq (t : K) : down t = ref K * up t * ref K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up,down,ref,Matrix.mul_apply,Fin.sum_univ_two]

lemma det_up (t : K) : (up t).det = 1 := by simp [up,Matrix.det_fin_two]

lemma det_ref (K : Type) [Field K] [CharP K 2] : (ref K).det = 1 := by
  simp [ref,Matrix.det_fin_two,CharTwo.neg_eq]

lemma det_diag {t : K} (ht : t ≠ 0) : (diag t).det = 1 := by
  simp [diag,Matrix.det_fin_two,ht]

def swapLift (q : Quad K) : Quad K := ⟨q.y,q.x,q.s,q.v⟩

namespace Split
variable [CharP K 2] {r : K} (s : Split r)

def lift (A : Mat K) (q : Quad K) : Quad K :=
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  ⟨s.m a q.x + s.m b q.y + s.m (s.h (a*b)) q.v,
   s.m c q.x + s.m d q.y + s.m (s.h (c*d)) q.v,
   q.s + s.m (s.h (a*c)) q.x + s.m (s.h (b*d)) q.y + s.m (s.twist a b c d) q.v,
   q.v⟩

def upperLift (t : K) (q : Quad K) : Quad K :=
  ⟨q.x + s.m t q.y + s.m (s.h t) q.v, q.y, q.s + s.m (s.h t) q.y, q.v⟩

lemma lift_one (q : Quad K) : s.lift 1 q = q := by
  simp [lift,twist,s.one.2,s.zero.2,s.m_one,s.m_zero]

lemma lift_ref (A : Mat K) (ha : A.det = 1) (q : Quad K) :
    s.lift (ref K * A) q = swapLift (s.lift A q) := by
  rw [Matrix.det_fin_two,sub_eq_add_neg,CharTwo.neg_eq] at ha
  simp [lift,swapLift,ref,Matrix.mul_apply,Fin.sum_univ_two,s.twist_ref _ _ _ _ ha,
    mul_comm (A 1 0) (A 0 0),mul_comm (A 1 1) (A 0 1)]

lemma h_ac (a c t : K) :
    s.h ((a+t*c)*c) = s.h (a*c) + s.h t*c := by
  rw [show (a+t*c)*c = a*c+c^2*t by ring, (s.add _ _).2,s.h_sq_mul,mul_comm c]

lemma lift_up (A : Mat K) (ha : A.det = 1) (t : K) (q : Quad K) :
    s.lift (up t * A) q = s.upperLift t (s.lift A q) := by
  rw [Matrix.det_fin_two,sub_eq_add_neg,CharTwo.neg_eq] at ha
  simp [lift,upperLift,up,Matrix.mul_apply,Fin.sum_univ_two,s.twist_up _ _ _ _ _ ha,
    s.h_up _ _ _ _ _ ha, s.h_ac]
  simp only [s.m_add,s.m_mul]
  constructor <;> abel

end Split
end RankOne
end

noncomputable section
namespace RankOne
open QME

def block : Fin 4 → Fin 8 → D :=
  ![![![-2,-1,-2,-1,-2,-1],![-1,-1,-1,-1,-1,-1],![-1,0,-1,-1,-1,-1],![0,0,-1,-1,0,0],![0,0,0,0,-1,-1],![1,0,0,0,0,0],![1,1,0,0,0,0],![2,1,1,0,1,0]],
   ![![-2,-1,-1,-1,-1,0],![-1,-1,0,0,-1,0],![-1,0,0,0,-1,0],![0,0,0,0,0,1],![0,0,1,0,0,0],![1,0,1,0,1,1],![1,1,1,0,1,1],![2,1,2,1,1,1]],
   ![![-2,-1,-1,0,-1,-1],![-1,-1,-1,0,0,0],![-1,0,-1,0,0,0],![0,0,0,1,0,0],![0,0,0,0,1,0],![1,0,1,1,1,0],![1,1,1,1,1,0],![2,1,1,1,2,1]],
   ![![-2,-1,-1,0,-1,0],![-1,-1,0,0,0,0],![-1,0,0,0,0,0],![0,0,0,0,1,1],![0,0,1,1,0,0],![1,0,1,1,1,1],![1,1,1,1,1,1],![2,1,2,1,2,1]]]

def turn : Fin 4 → Fin 16 → D :=
  ![![a 0,a 9,flip (a 9),a 10,a 3,a 4,flip (a 4),a 13,θ,-θ,rb,rc,rd,-rb,-rc,-rd],
   ![a 0,a 9,a 10,flip (a 9),a 4,a 3,flip (a 4),a 13,θ,-θ,rc,rb,rd,-rc,-rb,-rd],
   ![a 0,flip (a 9),a 10,a 9,flip (a 4),a 3,a 4,a 13,θ,-θ,rd,rb,rc,-rd,-rb,-rc],
   ![a 0,a 9,flip (a 9),a 10,a 3,a 4,flip (a 4),a 13,θ,-θ,rb,rc,rd,-rb,-rc,-rd]]

lemma block_root (i : Fin 4) (j : Fin 8) : root (block i j) := by
  revert i j
  decide +kernel

lemma turn_root (i : Fin 4) (j : Fin 16) : root (turn i j) := by
  revert i j
  decide +kernel

variable {K : Type} [Field K]

def raw (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) : M K :=
  u0 • E (block i 0) + u1 • E (block i 1) + u2 • E (block i 2) +
  u3 • E (block i 3) + u4 • E (block i 4) + u5 • E (block i 5) +
  u6 • E (block i 6) + u7 • E (block i 7)

def vec (i : Fin 4) (r : K) (q : Quad K) : M K :=
  raw i q.y.1 q.y.2 q.s.1 (q.s.2+q.v.1) q.s.2 (r*q.s.1+q.v.2) q.x.1 q.x.2

lemma turn_shift {s t u : D} (hs : root s) (ht : root t) (h : s + t = u) (hu : root u)
    (z : K) : T s z (E t) = E t + z • E u := by
  have hn : t ≠ -s := by
    intro h'
    rw [h',add_neg_cancel] at h
    exact not_root_zero (h.symm ▸ hu)
  rw [T_apply,cf_E _ _ ((root_neg_iff _).mpr hs),ite_eq_right (Ne.symm hn),
    mul_zero,zero_smul,add_zero,br_EE _ _ hs ht,ite_eq_right hn,h]

lemma turn_stay {s t : D} (hs : root s) (ht : root t) (h : 0 ≤ b s t)
    (z : K) : T s z (E t) = E t := by
  have hn : t ≠ -s := by
    intro h'
    rw [h',b_neg_right,show b s s = 2 from hs] at h
    omega
  have hnr : ¬root (s+t) := fun hx => by
    have := (root_add_iff hs ht).mp hx
    omega
  rw [T_apply,cf_E _ _ ((root_neg_iff _).mpr hs),ite_eq_right (Ne.symm hn),
    mul_zero,zero_smul,add_zero,br_EE _ _ hs ht,ite_eq_right hn,E_nonroot _ hnr,smul_zero,add_zero]

lemma raw0 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 0) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 (u2 + u1*z) u3 u4 u5 (u6 + u5*z) u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 0) (block i 0) ∧
      turn i 0 + block i 1 = block i 2 ∧
      0 ≤ b (turn i 0) (block i 2) ∧
      0 ≤ b (turn i 0) (block i 3) ∧
      0 ≤ b (turn i 0) (block i 4) ∧
      turn i 0 + block i 5 = block i 6 ∧
      0 ≤ b (turn i 0) (block i 6) ∧
      0 ≤ b (turn i 0) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 0) (block_root i 0) h0 z,
    turn_shift (turn_root i 0) (block_root i 1) h1 (block_root i 2) z,
    turn_stay (turn_root i 0) (block_root i 2) h2 z,
    turn_stay (turn_root i 0) (block_root i 3) h3 z,
    turn_stay (turn_root i 0) (block_root i 4) h4 z,
    turn_shift (turn_root i 0) (block_root i 5) h5 (block_root i 6) z,
    turn_stay (turn_root i 0) (block_root i 6) h6 z,
    turn_stay (turn_root i 0) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw1 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 1) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 (u4 + u0*z) u5 u6 (u7 + u3*z) := by
  have h : ∀ i : Fin 4,
      turn i 1 + block i 0 = block i 4 ∧
      0 ≤ b (turn i 1) (block i 1) ∧
      0 ≤ b (turn i 1) (block i 2) ∧
      turn i 1 + block i 3 = block i 7 ∧
      0 ≤ b (turn i 1) (block i 4) ∧
      0 ≤ b (turn i 1) (block i 5) ∧
      0 ≤ b (turn i 1) (block i 6) ∧
      0 ≤ b (turn i 1) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 1) (block_root i 0) h0 (block_root i 4) z,
    turn_stay (turn_root i 1) (block_root i 1) h1 z,
    turn_stay (turn_root i 1) (block_root i 2) h2 z,
    turn_shift (turn_root i 1) (block_root i 3) h3 (block_root i 7) z,
    turn_stay (turn_root i 1) (block_root i 4) h4 z,
    turn_stay (turn_root i 1) (block_root i 5) h5 z,
    turn_stay (turn_root i 1) (block_root i 6) h6 z,
    turn_stay (turn_root i 1) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw2 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 2) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 (u3 + u0*z) u4 u5 u6 (u7 + u4*z) := by
  have h : ∀ i : Fin 4,
      turn i 2 + block i 0 = block i 3 ∧
      0 ≤ b (turn i 2) (block i 1) ∧
      0 ≤ b (turn i 2) (block i 2) ∧
      0 ≤ b (turn i 2) (block i 3) ∧
      turn i 2 + block i 4 = block i 7 ∧
      0 ≤ b (turn i 2) (block i 5) ∧
      0 ≤ b (turn i 2) (block i 6) ∧
      0 ≤ b (turn i 2) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 2) (block_root i 0) h0 (block_root i 3) z,
    turn_stay (turn_root i 2) (block_root i 1) h1 z,
    turn_stay (turn_root i 2) (block_root i 2) h2 z,
    turn_stay (turn_root i 2) (block_root i 3) h3 z,
    turn_shift (turn_root i 2) (block_root i 4) h4 (block_root i 7) z,
    turn_stay (turn_root i 2) (block_root i 5) h5 z,
    turn_stay (turn_root i 2) (block_root i 6) h6 z,
    turn_stay (turn_root i 2) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw3 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 3) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 u4 (u5 + u1*z) (u6 + u2*z) u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 3) (block i 0) ∧
      turn i 3 + block i 1 = block i 5 ∧
      turn i 3 + block i 2 = block i 6 ∧
      0 ≤ b (turn i 3) (block i 3) ∧
      0 ≤ b (turn i 3) (block i 4) ∧
      0 ≤ b (turn i 3) (block i 5) ∧
      0 ≤ b (turn i 3) (block i 6) ∧
      0 ≤ b (turn i 3) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 3) (block_root i 0) h0 z,
    turn_shift (turn_root i 3) (block_root i 1) h1 (block_root i 5) z,
    turn_shift (turn_root i 3) (block_root i 2) h2 (block_root i 6) z,
    turn_stay (turn_root i 3) (block_root i 3) h3 z,
    turn_stay (turn_root i 3) (block_root i 4) h4 z,
    turn_stay (turn_root i 3) (block_root i 5) h5 z,
    turn_stay (turn_root i 3) (block_root i 6) h6 z,
    turn_stay (turn_root i 3) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw4 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 4) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 (u2 + u0*z) u3 u4 u5 u6 (u7 + u5*z) := by
  have h : ∀ i : Fin 4,
      turn i 4 + block i 0 = block i 2 ∧
      0 ≤ b (turn i 4) (block i 1) ∧
      0 ≤ b (turn i 4) (block i 2) ∧
      0 ≤ b (turn i 4) (block i 3) ∧
      0 ≤ b (turn i 4) (block i 4) ∧
      turn i 4 + block i 5 = block i 7 ∧
      0 ≤ b (turn i 4) (block i 6) ∧
      0 ≤ b (turn i 4) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 4) (block_root i 0) h0 (block_root i 2) z,
    turn_stay (turn_root i 4) (block_root i 1) h1 z,
    turn_stay (turn_root i 4) (block_root i 2) h2 z,
    turn_stay (turn_root i 4) (block_root i 3) h3 z,
    turn_stay (turn_root i 4) (block_root i 4) h4 z,
    turn_shift (turn_root i 4) (block_root i 5) h5 (block_root i 7) z,
    turn_stay (turn_root i 4) (block_root i 6) h6 z,
    turn_stay (turn_root i 4) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw5 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 5) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 (u4 + u1*z) u5 (u6 + u3*z) u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 5) (block i 0) ∧
      turn i 5 + block i 1 = block i 4 ∧
      0 ≤ b (turn i 5) (block i 2) ∧
      turn i 5 + block i 3 = block i 6 ∧
      0 ≤ b (turn i 5) (block i 4) ∧
      0 ≤ b (turn i 5) (block i 5) ∧
      0 ≤ b (turn i 5) (block i 6) ∧
      0 ≤ b (turn i 5) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 5) (block_root i 0) h0 z,
    turn_shift (turn_root i 5) (block_root i 1) h1 (block_root i 4) z,
    turn_stay (turn_root i 5) (block_root i 2) h2 z,
    turn_shift (turn_root i 5) (block_root i 3) h3 (block_root i 6) z,
    turn_stay (turn_root i 5) (block_root i 4) h4 z,
    turn_stay (turn_root i 5) (block_root i 5) h5 z,
    turn_stay (turn_root i 5) (block_root i 6) h6 z,
    turn_stay (turn_root i 5) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw6 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 6) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 (u3 + u1*z) u4 u5 (u6 + u4*z) u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 6) (block i 0) ∧
      turn i 6 + block i 1 = block i 3 ∧
      0 ≤ b (turn i 6) (block i 2) ∧
      0 ≤ b (turn i 6) (block i 3) ∧
      turn i 6 + block i 4 = block i 6 ∧
      0 ≤ b (turn i 6) (block i 5) ∧
      0 ≤ b (turn i 6) (block i 6) ∧
      0 ≤ b (turn i 6) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 6) (block_root i 0) h0 z,
    turn_shift (turn_root i 6) (block_root i 1) h1 (block_root i 3) z,
    turn_stay (turn_root i 6) (block_root i 2) h2 z,
    turn_stay (turn_root i 6) (block_root i 3) h3 z,
    turn_shift (turn_root i 6) (block_root i 4) h4 (block_root i 6) z,
    turn_stay (turn_root i 6) (block_root i 5) h5 z,
    turn_stay (turn_root i 6) (block_root i 6) h6 z,
    turn_stay (turn_root i 6) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw7 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 7) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 u4 (u5 + u0*z) u6 (u7 + u2*z) := by
  have h : ∀ i : Fin 4,
      turn i 7 + block i 0 = block i 5 ∧
      0 ≤ b (turn i 7) (block i 1) ∧
      turn i 7 + block i 2 = block i 7 ∧
      0 ≤ b (turn i 7) (block i 3) ∧
      0 ≤ b (turn i 7) (block i 4) ∧
      0 ≤ b (turn i 7) (block i 5) ∧
      0 ≤ b (turn i 7) (block i 6) ∧
      0 ≤ b (turn i 7) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 7) (block_root i 0) h0 (block_root i 5) z,
    turn_stay (turn_root i 7) (block_root i 1) h1 z,
    turn_shift (turn_root i 7) (block_root i 2) h2 (block_root i 7) z,
    turn_stay (turn_root i 7) (block_root i 3) h3 z,
    turn_stay (turn_root i 7) (block_root i 4) h4 z,
    turn_stay (turn_root i 7) (block_root i 5) h5 z,
    turn_stay (turn_root i 7) (block_root i 6) h6 z,
    turn_stay (turn_root i 7) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw8 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 8) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 u4 u5 (u6 + u0*z) (u7 + u1*z) := by
  have h : ∀ i : Fin 4,
      turn i 8 + block i 0 = block i 6 ∧
      turn i 8 + block i 1 = block i 7 ∧
      0 ≤ b (turn i 8) (block i 2) ∧
      0 ≤ b (turn i 8) (block i 3) ∧
      0 ≤ b (turn i 8) (block i 4) ∧
      0 ≤ b (turn i 8) (block i 5) ∧
      0 ≤ b (turn i 8) (block i 6) ∧
      0 ≤ b (turn i 8) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 8) (block_root i 0) h0 (block_root i 6) z,
    turn_shift (turn_root i 8) (block_root i 1) h1 (block_root i 7) z,
    turn_stay (turn_root i 8) (block_root i 2) h2 z,
    turn_stay (turn_root i 8) (block_root i 3) h3 z,
    turn_stay (turn_root i 8) (block_root i 4) h4 z,
    turn_stay (turn_root i 8) (block_root i 5) h5 z,
    turn_stay (turn_root i 8) (block_root i 6) h6 z,
    turn_stay (turn_root i 8) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw9 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 9) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i (u0 + u6*z) (u1 + u7*z) u2 u3 u4 u5 u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 9) (block i 0) ∧
      0 ≤ b (turn i 9) (block i 1) ∧
      0 ≤ b (turn i 9) (block i 2) ∧
      0 ≤ b (turn i 9) (block i 3) ∧
      0 ≤ b (turn i 9) (block i 4) ∧
      0 ≤ b (turn i 9) (block i 5) ∧
      turn i 9 + block i 6 = block i 0 ∧
      turn i 9 + block i 7 = block i 1 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 9) (block_root i 0) h0 z,
    turn_stay (turn_root i 9) (block_root i 1) h1 z,
    turn_stay (turn_root i 9) (block_root i 2) h2 z,
    turn_stay (turn_root i 9) (block_root i 3) h3 z,
    turn_stay (turn_root i 9) (block_root i 4) h4 z,
    turn_stay (turn_root i 9) (block_root i 5) h5 z,
    turn_shift (turn_root i 9) (block_root i 6) h6 (block_root i 0) z,
    turn_shift (turn_root i 9) (block_root i 7) h7 (block_root i 1) z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw10 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 10) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 (u1 + u0*z) u2 u3 u4 u5 u6 (u7 + u6*z) := by
  have h : ∀ i : Fin 4,
      turn i 10 + block i 0 = block i 1 ∧
      0 ≤ b (turn i 10) (block i 1) ∧
      0 ≤ b (turn i 10) (block i 2) ∧
      0 ≤ b (turn i 10) (block i 3) ∧
      0 ≤ b (turn i 10) (block i 4) ∧
      0 ≤ b (turn i 10) (block i 5) ∧
      turn i 10 + block i 6 = block i 7 ∧
      0 ≤ b (turn i 10) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_shift (turn_root i 10) (block_root i 0) h0 (block_root i 1) z,
    turn_stay (turn_root i 10) (block_root i 1) h1 z,
    turn_stay (turn_root i 10) (block_root i 2) h2 z,
    turn_stay (turn_root i 10) (block_root i 3) h3 z,
    turn_stay (turn_root i 10) (block_root i 4) h4 z,
    turn_stay (turn_root i 10) (block_root i 5) h5 z,
    turn_shift (turn_root i 10) (block_root i 6) h6 (block_root i 7) z,
    turn_stay (turn_root i 10) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw11 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 11) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 u3 (u4 + u2*z) (u5 + u3*z) u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 11) (block i 0) ∧
      0 ≤ b (turn i 11) (block i 1) ∧
      turn i 11 + block i 2 = block i 4 ∧
      turn i 11 + block i 3 = block i 5 ∧
      0 ≤ b (turn i 11) (block i 4) ∧
      0 ≤ b (turn i 11) (block i 5) ∧
      0 ≤ b (turn i 11) (block i 6) ∧
      0 ≤ b (turn i 11) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 11) (block_root i 0) h0 z,
    turn_stay (turn_root i 11) (block_root i 1) h1 z,
    turn_shift (turn_root i 11) (block_root i 2) h2 (block_root i 4) z,
    turn_shift (turn_root i 11) (block_root i 3) h3 (block_root i 5) z,
    turn_stay (turn_root i 11) (block_root i 4) h4 z,
    turn_stay (turn_root i 11) (block_root i 5) h5 z,
    turn_stay (turn_root i 11) (block_root i 6) h6 z,
    turn_stay (turn_root i 11) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw12 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 12) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 u2 (u3 + u2*z) u4 (u5 + u4*z) u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 12) (block i 0) ∧
      0 ≤ b (turn i 12) (block i 1) ∧
      turn i 12 + block i 2 = block i 3 ∧
      0 ≤ b (turn i 12) (block i 3) ∧
      turn i 12 + block i 4 = block i 5 ∧
      0 ≤ b (turn i 12) (block i 5) ∧
      0 ≤ b (turn i 12) (block i 6) ∧
      0 ≤ b (turn i 12) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 12) (block_root i 0) h0 z,
    turn_stay (turn_root i 12) (block_root i 1) h1 z,
    turn_shift (turn_root i 12) (block_root i 2) h2 (block_root i 3) z,
    turn_stay (turn_root i 12) (block_root i 3) h3 z,
    turn_shift (turn_root i 12) (block_root i 4) h4 (block_root i 5) z,
    turn_stay (turn_root i 12) (block_root i 5) h5 z,
    turn_stay (turn_root i 12) (block_root i 6) h6 z,
    turn_stay (turn_root i 12) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw13 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 13) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i (u0 + u1*z) u1 u2 u3 u4 u5 (u6 + u7*z) u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 13) (block i 0) ∧
      turn i 13 + block i 1 = block i 0 ∧
      0 ≤ b (turn i 13) (block i 2) ∧
      0 ≤ b (turn i 13) (block i 3) ∧
      0 ≤ b (turn i 13) (block i 4) ∧
      0 ≤ b (turn i 13) (block i 5) ∧
      0 ≤ b (turn i 13) (block i 6) ∧
      turn i 13 + block i 7 = block i 6 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 13) (block_root i 0) h0 z,
    turn_shift (turn_root i 13) (block_root i 1) h1 (block_root i 0) z,
    turn_stay (turn_root i 13) (block_root i 2) h2 z,
    turn_stay (turn_root i 13) (block_root i 3) h3 z,
    turn_stay (turn_root i 13) (block_root i 4) h4 z,
    turn_stay (turn_root i 13) (block_root i 5) h5 z,
    turn_stay (turn_root i 13) (block_root i 6) h6 z,
    turn_shift (turn_root i 13) (block_root i 7) h7 (block_root i 6) z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw14 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 14) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 (u2 + u4*z) (u3 + u5*z) u4 u5 u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 14) (block i 0) ∧
      0 ≤ b (turn i 14) (block i 1) ∧
      0 ≤ b (turn i 14) (block i 2) ∧
      0 ≤ b (turn i 14) (block i 3) ∧
      turn i 14 + block i 4 = block i 2 ∧
      turn i 14 + block i 5 = block i 3 ∧
      0 ≤ b (turn i 14) (block i 6) ∧
      0 ≤ b (turn i 14) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 14) (block_root i 0) h0 z,
    turn_stay (turn_root i 14) (block_root i 1) h1 z,
    turn_stay (turn_root i 14) (block_root i 2) h2 z,
    turn_stay (turn_root i 14) (block_root i 3) h3 z,
    turn_shift (turn_root i 14) (block_root i 4) h4 (block_root i 2) z,
    turn_shift (turn_root i 14) (block_root i 5) h5 (block_root i 3) z,
    turn_stay (turn_root i 14) (block_root i 6) h6 z,
    turn_stay (turn_root i 14) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

lemma raw15 (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (turn i 15) z (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 (u2 + u3*z) u3 (u4 + u5*z) u5 u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (turn i 15) (block i 0) ∧
      0 ≤ b (turn i 15) (block i 1) ∧
      0 ≤ b (turn i 15) (block i 2) ∧
      turn i 15 + block i 3 = block i 2 ∧
      0 ≤ b (turn i 15) (block i 4) ∧
      turn i 15 + block i 5 = block i 4 ∧
      0 ≤ b (turn i 15) (block i 6) ∧
      0 ≤ b (turn i 15) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  simp only [raw,map_add,map_smul,
    turn_stay (turn_root i 15) (block_root i 0) h0 z,
    turn_stay (turn_root i 15) (block_root i 1) h1 z,
    turn_stay (turn_root i 15) (block_root i 2) h2 z,
    turn_shift (turn_root i 15) (block_root i 3) h3 (block_root i 2) z,
    turn_stay (turn_root i 15) (block_root i 4) h4 z,
    turn_shift (turn_root i 15) (block_root i 5) h5 (block_root i 4) z,
    turn_stay (turn_root i 15) (block_root i 6) h6 z,
    turn_stay (turn_root i 15) (block_root i 7) h7 z,
    (add_smul),smul_add,smul_smul]
  abel

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

lemma e_in_vec [CharP K 2] (r : K) (i : Fin 4) (j : Fin 8) :
    ∃ q : Quad K, E (block i j) = vec i r q := by
  fin_cases j
  · exact ⟨⟨0,(1,0),0,0⟩,by simp [vec,raw]⟩
  · exact ⟨⟨0,(0,1),0,0⟩,by simp [vec,raw]⟩
  · exact ⟨⟨0,0,(1,0),(0,r)⟩,by simp [vec,raw,CharTwo.add_self_eq_zero]⟩
  · exact ⟨⟨0,0,0,(1,0)⟩,by simp [vec,raw]⟩
  · exact ⟨⟨0,0,(0,1),(1,0)⟩,by simp [vec,raw,CharTwo.add_self_eq_zero]⟩
  · exact ⟨⟨0,0,0,(0,1)⟩,by simp [vec,raw]⟩
  · exact ⟨⟨(1,0),0,0,0⟩,by simp [vec,raw]⟩
  · exact ⟨⟨(0,1),0,0,0⟩,by simp [vec,raw]⟩

lemma e_join {r s t : D} (hr : root r) (hs : root s) (ht : root t) (h : r+s=t) :
    br (E r : M K) (E s) = E t := by
  have hn : s ≠ -r := fun hx => root_ne_zero ht (by rw [← h,hx,add_neg_cancel])
  rw [br_EE _ _ hr hs,ite_eq_right hn,h]

lemma blocks_generate (P : D → Prop)
    (hb : ∀ i j, P (block i j))
    (hadd : ∀ {r s t : D}, root r → root s → root t → r+s=t → P r → P s → P t)
    (r : D) (hr : root r) : P r := by
  have he : ∀ i, P (e i) := by
    intro i
    fin_cases i
    · change P (e 0)
      rw [show e (0 : Fin 6) = block 0 5 by decide +kernel]
      exact hb _ _
    · exact hadd (block_root 0 2) (block_root 3 6) (root_e 1) (by decide +kernel)
        (hb _ _) (hb _ _)
    · change P (e 2)
      rw [show e (2 : Fin 6) = block 1 4 by decide +kernel]
      exact hb _ _
    · change P (e 3)
      rw [show e (3 : Fin 6) = block 2 3 by decide +kernel]
      exact hb _ _
    · change P (e 4)
      rw [show e (4 : Fin 6) = block 2 4 by decide +kernel]
      exact hb _ _
    · change P (e 5)
      rw [show e (5 : Fin 6) = block 1 3 by decide +kernel]
      exact hb _ _
  by_cases h : ∃ i, r = e i
  · obtain ⟨i,hi⟩ := h
    exact hi.symm ▸ he i
  push Not at h
  by_cases h' : ∃ i, root (r - e i)
  · obtain ⟨i,hi⟩ := h'
    exact hadd hi (root_e i) hr (sub_add_cancel _ _)
      (blocks_generate P hb hadd _ hi) (he i)
  push Not at h'
  rw [root_minimal hr h' h]
  exact hadd (block_root 0 0) (block_root 3 1) ((root_neg_iff _).mpr root_theta)
    (by decide +kernel) (hb _ _) (hb _ _)
termination_by (11 + ht r).toNat
decreasing_by
  have hx := ht_le ((root_neg_iff _).mpr hi)
  rw [ht_neg,ht_sub,ht_e] at hx
  rw [ht_sub,ht_e]
  omega

lemma agree [CharP K 2] {f g : M K →ₗ[K] M K} (hf : Preserves f) (hg : Preserves g)
    (r : K) (h : ∀ i q, f (vec i r q) = g (vec i r q)) : f = g := by
  have he : ∀ s, root s → f (E s) = g (E s) := by
    apply blocks_generate
    · intro i j
      obtain ⟨q,hq⟩ := e_in_vec r i j
      rw [hq,h]
    · intro a b d ha hb hd he h1 h2
      rw [← e_join ha hb hd he,hf,hg,h1,h2]
  have hh (i) : f (H (e i)) = g (H (e i)) := by
    have hr := (root_neg_iff _).mpr (root_e i)
    have hb : br (E (e i) : M K) (E (-e i)) = H (e i) := by
      rw [br_EE _ _ (root_e _) hr,ite_eq_left rfl]
    rw [← hb,hf,hg,he _ (root_e _),he _ hr]
  apply LinearMap.ext
  intro x
  rw [expandM x,map_add,map_add,map_sum,map_sum,map_sum,map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,hh i]
  · exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,he _ i.2]

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

lemma upper_exp (r x y z : K) (X : M K) :
    act (upper r x y z) X =
    T (a 0) x (T (flip (a 9)) (r*x) (T (a 9) (r*x) (T (a 10) (r*x)
    (T (a 3) y (T (flip (a 4)) y (T (a 4) y (T (a 13) (r*y) (T θ z X)))))))) := by
  simp only [upper,act_cons,act_nil,folded,
    ite_eq_left (show flip (a 0) = a 0 by decide +kernel),
    ite_eq_right (show flip (a 9) ≠ a 9 by decide +kernel),
    ite_eq_left (show flip (a 10) = a 10 by decide +kernel),
    ite_eq_left (show flip (a 3) = a 3 by decide +kernel),
    ite_eq_right (show flip (a 4) ≠ a 4 by decide +kernel),
    ite_eq_left (show flip (a 13) = a 13 by decide +kernel),
    ite_eq_left (show flip θ = θ by decide +kernel)]

lemma lin_exp (z : K) (X : M K) :
    act (lin z) X = T rb z (T rd z (T rc z X)) := by
  simp only [lin,act_cons,act_nil,folded,rd,
    ite_eq_left (show flip rb = rb by decide +kernel),
    ite_eq_right (show flip rc ≠ rc by decide +kernel)]

lemma low_exp (z : K) (X : M K) :
    act (low z) X = T (-rb) z (T (-rd) z (T (-rc) z X)) := by
  simp only [low,act_cons,act_nil,folded,rd,
    ite_eq_left (show flip (-rb) = -rb by decide +kernel),
    ite_eq_right (show flip (-rc) ≠ -rc by decide +kernel)]
  rw [pFlipNeg]

lemma sw_exp (X : M K) :
    act (sw K) X = T θ 1 (T (-θ) 1 (T θ 1 X)) := by
  simp only [sw,act_cons,act_nil,folded,
    ite_eq_left (show flip θ = θ by decide +kernel),
    ite_eq_left (show flip (-θ) = -θ by decide +kernel)]

variable [CharP K 2]

set_option maxHeartbeats 2000000 in
lemma raw_upper (i : Fin 4) (r x y z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (upper r x y z) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u1 (u2+y*u0+x*u1) (u3+r*x*u0+y*u1)
      (u4+r*x*u0+y*u1) (u5+r*y*u0+r*x*u1)
      (u6+z*u0+(y^2+r*x^2)*u1+y*(u3+u4)+x*(u5+r*u2))
      (u7+r*(y^2+r*x^2)*u0+z*u1+r*x*(u3+u4)+y*(u5+r*u2)) := by
  rw [upper_exp]
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl | rfl | rfl | rfl
  · rw [show a 0 = turn 0 0 by rfl,
        show flip (a 9) = turn 0 2 by rfl,
        show a 9 = turn 0 1 by rfl,
        show a 10 = turn 0 3 by rfl,
        show a 3 = turn 0 4 by rfl,
        show flip (a 4) = turn 0 6 by rfl,
        show a 4 = turn 0 5 by rfl,
        show a 13 = turn 0 7 by rfl,
        show θ = turn 0 8 by rfl]
    rw [raw8,raw7,raw5,raw6,raw4,raw3,raw1,raw2,raw0]
    congr 1
    all_goals first | ring1 | linear_combination r*u0*x*y*(CharTwo.two_eq_zero (R := K)) |
      linear_combination r*u1*x*y*(CharTwo.two_eq_zero (R := K))
  · rw [show a 0 = turn 1 0 by rfl,
        show flip (a 9) = turn 1 3 by rfl,
        show a 9 = turn 1 1 by rfl,
        show a 10 = turn 1 2 by rfl,
        show a 3 = turn 1 5 by rfl,
        show flip (a 4) = turn 1 6 by rfl,
        show a 4 = turn 1 4 by rfl,
        show a 13 = turn 1 7 by rfl,
        show θ = turn 1 8 by rfl]
    rw [raw8,raw7,raw4,raw6,raw5,raw2,raw1,raw3,raw0]
    congr 1
    all_goals first | ring1 | linear_combination r*u0*x*y*(CharTwo.two_eq_zero (R := K)) |
      linear_combination r*u1*x*y*(CharTwo.two_eq_zero (R := K))
  · rw [show a 0 = turn 2 0 by rfl,
        show flip (a 9) = turn 2 1 by rfl,
        show a 9 = turn 2 3 by rfl,
        show a 10 = turn 2 2 by rfl,
        show a 3 = turn 2 5 by rfl,
        show flip (a 4) = turn 2 4 by rfl,
        show a 4 = turn 2 6 by rfl,
        show a 13 = turn 2 7 by rfl,
        show θ = turn 2 8 by rfl]
    rw [raw8,raw7,raw6,raw4,raw5,raw2,raw3,raw1,raw0]
    congr 1
    all_goals first | ring1 | linear_combination r*u0*x*y*(CharTwo.two_eq_zero (R := K)) |
      linear_combination r*u1*x*y*(CharTwo.two_eq_zero (R := K))
  · rw [show a 0 = turn 3 0 by rfl,
        show flip (a 9) = turn 3 2 by rfl,
        show a 9 = turn 3 1 by rfl,
        show a 10 = turn 3 3 by rfl,
        show a 3 = turn 3 4 by rfl,
        show flip (a 4) = turn 3 6 by rfl,
        show a 4 = turn 3 5 by rfl,
        show a 13 = turn 3 7 by rfl,
        show θ = turn 3 8 by rfl]
    rw [raw8,raw7,raw5,raw6,raw4,raw3,raw1,raw2,raw0]
    congr 1
    all_goals first | ring1 | linear_combination r*u0*x*y*(CharTwo.two_eq_zero (R := K)) |
      linear_combination r*u1*x*y*(CharTwo.two_eq_zero (R := K))

omit [CharP K 2] in
set_option maxHeartbeats 2000000 in
lemma raw_lin (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (lin z) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 (u1+z*u0) u2 (u3+z*u2) (u4+z*u2)
      (u5+z*(u3+u4)+z^2*u2) u6 (u7+z*u6) := by
  rw [lin_exp]
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl | rfl | rfl | rfl
  · rw [show rb = turn 0 10 by rfl,
        show rd = turn 0 12 by rfl,
        show rc = turn 0 11 by rfl]
    rw [raw11,raw12,raw10]
    congr 1 <;> ring
  · rw [show rb = turn 1 11 by rfl,
        show rd = turn 1 12 by rfl,
        show rc = turn 1 10 by rfl]
    rw [raw10,raw12,raw11]
    congr 1 <;> ring
  · rw [show rb = turn 2 11 by rfl,
        show rd = turn 2 10 by rfl,
        show rc = turn 2 12 by rfl]
    rw [raw12,raw10,raw11]
    congr 1 <;> ring
  · rw [show rb = turn 3 10 by rfl,
        show rd = turn 3 12 by rfl,
        show rc = turn 3 11 by rfl]
    rw [raw11,raw12,raw10]
    congr 1 <;> ring

omit [CharP K 2] in
set_option maxHeartbeats 2000000 in
lemma raw_low (i : Fin 4) (z u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (low z) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i (u0+z*u1) u1 (u2+z*(u3+u4)+z^2*u5) (u3+z*u5) (u4+z*u5)
      u5 (u6+z*u7) u7 := by
  rw [low_exp]
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl | rfl | rfl | rfl
  · rw [show -rb = turn 0 13 by rfl,
        show -rd = turn 0 15 by rfl,
        show -rc = turn 0 14 by rfl]
    rw [raw14,raw15,raw13]
    congr 1 <;> ring
  · rw [show -rb = turn 1 14 by rfl,
        show -rd = turn 1 15 by rfl,
        show -rc = turn 1 13 by rfl]
    rw [raw13,raw15,raw14]
    congr 1 <;> ring
  · rw [show -rb = turn 2 14 by rfl,
        show -rd = turn 2 13 by rfl,
        show -rc = turn 2 15 by rfl]
    rw [raw15,raw13,raw14]
    congr 1 <;> ring
  · rw [show -rb = turn 3 13 by rfl,
        show -rd = turn 3 15 by rfl,
        show -rc = turn 3 14 by rfl]
    rw [raw14,raw15,raw13]
    congr 1 <;> ring

lemma raw_sw (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (sw K) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u6 u7 u2 u3 u4 u5 u0 u1 := by
  have hh : ∀ i : Fin 4, θ = turn i 8 ∧ -θ = turn i 9 := by decide +kernel
  rw [sw_exp,(hh i).2,(hh i).1,raw8,raw9,raw8]
  have h3 : (3 : K) = 1 := by linear_combination CharTwo.two_eq_zero (R := K)
  congr 1 <;> ring_nf <;> simp [CharTwo.two_eq_zero (R := K),h3]

lemma raw_rev (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (rev K) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u1 u0 u5 u4 u3 u2 u7 u6 := by
  rw [rev,act_append,act_append,raw_lin,raw_low,raw_lin]
  have h3 : (3 : K) = 1 := by linear_combination CharTwo.two_eq_zero (R := K)
  have h4 : (4 : K) = 0 := by linear_combination 2 * CharTwo.two_eq_zero (R := K)
  have h6 : (6 : K) = 0 := by linear_combination 3 * CharTwo.two_eq_zero (R := K)
  have h9 : (9 : K) = 1 := by linear_combination 4 * CharTwo.two_eq_zero (R := K)
  congr 1 <;> ring_nf <;> simp [CharTwo.two_eq_zero (R := K),h3,h4,h6,h9]

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

omit [Field K] in
lemma valid_append {u v : W K} (hu : valid u) (hv : valid v) : valid (u ++ v) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hu p) (hv p)

lemma valid_upper (r x y z : K) : valid (upper r x y z) := by
  simp only [valid,upper,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  decide +kernel

lemma valid_sw : valid (sw K) := by
  simp [valid,sw,root_theta,root_neg_iff]

omit [Field K] in
lemma valid_lin (x : K) : valid (lin x) := by
  simp only [valid,lin,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  decide +kernel

omit [Field K] in
lemma valid_low (x : K) : valid (low x) := by
  simp only [valid,low,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  decide +kernel

lemma valid_rev : valid (rev K) :=
  valid_append (valid_append (valid_lin _) (valid_low _)) (valid_lin _)

lemma valid_cell (r : K) (p : Cell K) : valid (cell r p) := by
  simp only [cell]
  split
  · exact valid_append (valid_append valid_sw (valid_upper _ _ _ _)) valid_sw
  · exact valid_upper _ _ _ _

lemma valid_g (r : K) (w : List (Cell K)) : valid (w.flatMap (cell r)) := by
  intro p hp
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hp
  exact valid_cell r q p hq

lemma proj_append (r : K) (v w : List (Cell K)) :
    proj r (v ++ w) = proj r v * proj r w := by simp [proj]

lemma g_append (r : K) (v w : List (Cell K)) (X : M K) :
    G r (v ++ w) X = G r v (G r w X) := by simp only [G,List.flatMap_append,act_append]

variable [CharP K 2] {r : K}

omit [CharP K 2] in
lemma det_image (r : K) (p : Cell K) : (image r p).det = 1 := by
  simp only [image]
  split <;> simp [Matrix.det_fin_two]

omit [CharP K 2] in
lemma det_proj (r : K) (w : List (Cell K)) : (proj r w).det = 1 := by
  induction w with
  | nil => simp [proj]
  | cons p w ih =>
    change (image r p * proj r w).det = 1
    rw [Matrix.det_mul,det_image,ih,one_mul]

def enc (r x y z : K) := z^2 + r*(y^2+r*x^2)^2

lemma upper_vec (s : Split r) (x y z : K) (i : Fin 4) (q : Quad K) :
    act (upper r x y z) (vec i r q) = vec i r (s.upperLift (enc r x y z) q) := by
  have ha := s.unique (enc r x y z) z (y^2+r*x^2) rfl
  have hb := s.unique (y^2+r*x^2) y x rfl
  rw [vec, raw_upper,vec]
  simp only [Split.upperLift,Split.m,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,
    Prod.snd_add,ha.1,ha.2,hb.1,hb.2]
  congr 1
  all_goals first | ring1 |
    linear_combination (y*q.s.2+r*x*q.s.1)*(CharTwo.two_eq_zero (R := K)) |
    linear_combination (r*x*q.s.2+r*y*q.s.1)*(CharTwo.two_eq_zero (R := K))

lemma sw_vec (r : K) (i : Fin 4) (q : Quad K) :
    act (sw K) (vec i r q) = vec i r (swapLift q) := by rw [vec, raw_sw]; rfl

lemma cell_vec (s : Split r) (p : Cell K) (A : Mat K) (ha : A.det = 1)
    (i : Fin 4) (q : Quad K) :
    act (cell r p) (vec i r (s.lift A q)) = vec i r (s.lift (image r p * A) q) := by
  rcases p with ⟨b,x,y,z⟩
  cases b
  · rw [show cell r (false,x,y,z) = upper r x y z from rfl,
      show image r (false,x,y,z) = up (enc r x y z) from rfl,upper_vec s,s.lift_up _ ha]
  · rw [show cell r (true,x,y,z) = sw K ++ upper r x y z ++ sw K from rfl,
      show image r (true,x,y,z) = down (enc r x y z) from rfl,act_append,act_append,sw_vec,upper_vec s,sw_vec,down_eq,mul_assoc,mul_assoc,
      s.lift_ref _ (by rw [Matrix.det_mul,Matrix.det_mul,det_up,det_ref,ha,one_mul,one_mul]),
      s.lift_up _ (by rw [Matrix.det_mul,det_ref,ha,one_mul]), s.lift_ref _ ha]

lemma g_vec (s : Split r) (w : List (Cell K)) (i : Fin 4) (q : Quad K) :
    G r w (vec i r q) = vec i r (s.lift (proj r w) q) := by
  induction w with
  | nil =>
    change vec i r q = vec i r (s.lift 1 q)
    rw [s.lift_one]
  | cons p w ih =>
    change act (cell r p ++ w.flatMap (cell r)) _ = vec i r (s.lift (image r p * proj r w) q)
    rw [act_append]
    exact (congrArg (act (cell r p)) ih).trans (cell_vec s p _ (det_proj r w) i q)

lemma g_preserves (r : K) (w : List (Cell K)) : Preserves (G r w) :=
  act_preserves _ (valid_g r w)

theorem g_equal (s : Split r) (v w : List (Cell K)) (h : proj r v = proj r w) :
    G r v = G r w := by
  apply agree (g_preserves _ _) (g_preserves _ _) r
  intro i q
  rw [g_vec s,g_vec s,h]

end RankOne
end
