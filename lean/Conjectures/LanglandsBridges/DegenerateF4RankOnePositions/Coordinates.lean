import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.RootSystem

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
