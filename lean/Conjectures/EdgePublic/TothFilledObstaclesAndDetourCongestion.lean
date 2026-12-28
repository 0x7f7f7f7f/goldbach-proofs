import Mathlib

open Set Filter Topology MeasureTheory
noncomputable section
namespace Obst
abbrev X (d:ℕ) := Fin d → ℤ
variable {d : ℕ}

noncomputable def rho (x y:X d) := ‖fun i => (x i:ℝ)-(y i:ℝ)‖
open scoped Classical
def cube (x:X d) (n:ℕ) : Finset (X d) :=
  Fintype.piFinset (fun i:Fin d => Finset.Icc (x i-(n:ℤ)) (x i+n))

set_option maxHeartbeats 1200000 in
lemma cardCube (x:X d) (n:ℕ) : (cube x n).card = (2*n+1)^d := by
  unfold cube
  rw [Fintype.card_piFinset]
  have h (i:Fin d) : (Finset.Icc (x i-(n:ℤ)) (x i+n)).card=2*n+1 := by
    rw [Int.card_Icc];omega
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

set_option maxHeartbeats 1200000 in
lemma self (x:X d) : rho x x=0 := by simp [rho];rfl

set_option maxHeartbeats 1200000 in
lemma flip (x y:X d) : rho x y = rho y x := by
  exact norm_sub_rev (fun i => (x i:ℝ)) (fun i => (y i:ℝ))

set_option maxHeartbeats 1200000 in
lemma tri (x y z:X d) : rho x z ≤ rho x y + rho y z :=
  norm_sub_le_norm_sub_add_norm_sub (fun i => (x i:ℝ)) (fun i => (y i:ℝ)) (fun i => (z i:ℝ))

set_option maxHeartbeats 1200000 in
lemma cover {x y:X d} {n:ℕ} (h:rho y x ≤ (n:ℝ)) : y∈cube x n := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : ‖(y i:ℝ)-x i‖ ≤ (n:ℝ) :=
    (norm_le_pi_norm (fun j => (y j:ℝ)-x j) i).trans h
  rw [Real.norm_eq_abs,abs_le] at hi
  have h1 : -(n:ℤ) ≤ y i - x i := by exact_mod_cast hi.1
  have h2 : y i - x i ≤ (n:ℤ) := by exact_mod_cast hi.2
  rw [Finset.mem_Icc]
  omega

def step (x:X d) (i:Fin d) := Function.update x i (x i+1)
def NN (x y:X d) := ∑ i,(x i-y i).natAbs=1
def Adj (x y:X d) := ∃ i,step x i=y ∨ step y i=x

set_option maxHeartbeats 1200000 in
lemma unbox {x y:X d} {n:ℕ} (h:y∈cube x n) : rho y x ≤ (n:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ n)).mpr
  intro i
  have ⟨lo,hi⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h i)
  rw [Real.norm_eq_abs,abs_le]
  exact_mod_cast (show -(n:ℤ) ≤ y i-x i ∧ y i-x i ≤ n by omega)

set_option maxHeartbeats 1200000 in
lemma adNN {x y:X d} (h:Adj x y) : NN x y := by
  obtain ⟨i,h|h⟩ := h
  · subst y
    unfold NN
    rw [Finset.sum_eq_single i]
    · simp [step]
    · intro j _ e;simp [step,Function.update_of_ne e]
    · simp
  · subst x
    unfold NN
    rw [Finset.sum_eq_single i]
    · simp [step]
    · intro j _ e;simp [step,Function.update_of_ne e]
    · simp

set_option maxHeartbeats 1200000 in
lemma oneStep (x:X d) (i:Fin d) : rho (step x i) x ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro j
  by_cases h:j=i
  · subst j;simp [step]
  · simp [step,h]

inductive Walk (S:Set (X d)) : X d → X d → ℕ → Prop
| stay {x:X d} : x ∈ S → Walk S x x 0
| edge {x y:X d} : x ∈ S → y ∈ S → Adj x y → Walk S x y 1
| append {x y z:X d} {n m:ℕ} : Walk S x y n → Walk S y z m → Walk S x z (n+m)

variable {S : Set (X d)} {x y z:X d} {n m:ℕ}

set_option maxHeartbeats 1200000 in
lemma Walk.rev (w:Walk S x y n) : Walk S y x n := by
  induction w with
  | stay hx => exact .stay hx
  | edge hx hy h => obtain ⟨i,a⟩ := h;exact .edge hy hx ⟨i,a.symm⟩
  | append _ _ ih jh => rw [Nat.add_comm];exact jh.append ih

set_option maxHeartbeats 1200000 in
lemma Walk.record (w:Walk S x y n) :
    ∃ f:ℕ → X d, f 0=x ∧ f n=y ∧ (∀ k ≤ n,f k∈S) ∧ ∀ k < n,Adj (f k) (f (k+1)) := by
  induction w with
  | @stay x hx => exact ⟨fun _ => x,rfl,rfl,fun _ _ => hx,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | @edge x y hx hy h =>
    refine ⟨fun k => if k=0 then x else y,by simp,by simp,fun k hk => ?_,fun k hk => ?_⟩
    · dsimp only;split <;> assumption
    · simpa [show k=0 by omega] using h
  | @append x y z n m u v ih jh =>
    obtain ⟨f,f0,fn,fs,fe⟩ := ih
    obtain ⟨g,g0,gm,gs,ge⟩ := jh
    let a := fun k => if k < n then f k else g (k-n)
    have l (k) (h:k≤n) : a k=f k := by
      rcases h.lt_or_eq with w|rfl
      · simp [a,w]
      · simp [a,g0,fn]
    refine ⟨a,(l 0 (Nat.zero_le _)).trans f0,by simp [a,gm],?_,?_⟩
    · intro k hk
      unfold a
      split
      · exact fs _ (by omega)
      · exact gs _ (by omega)
    · intro k hk
      by_cases e:k < n
      · rw [l k e.le,l _ (by omega)]
        exact fe _ e
      · simpa [a,e,show ¬ k+1 < n by omega,show k+1-n=k-n+1 by omega]
          using ge (k-n) (by omega)

set_option maxHeartbeats 1200000 in
lemma axisAdj (x:X d) (i:Fin d) (a:ℤ) :
    step (Function.update x i a) i = Function.update x i (a+1) := by
  simp [step]

set_option maxHeartbeats 1200000 in
lemma along (x:X d) (i:Fin d) (a b:ℤ)
    (h:∀ t:ℤ,(a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → Function.update x i t ∈ S) :
    Walk S (Function.update x i a) (Function.update x i b) (b-a).natAbs := by
  have w (a:ℤ) (n:ℕ)
      (hs : ∀ t:ℤ,a ≤ t → t ≤ a+n → Function.update x i t ∈ S) :
      Walk S (Function.update x i a) (Function.update x i (a+n)) n := by
    induction n with
    | zero => simpa using (Walk.stay (hs a le_rfl (by omega)))
    | succ n ih =>
      have e : a+↑(n+1:ℕ)=a+n+1 := by omega
      rw [e]
      exact (ih (fun t ta tb => hs t ta (by omega))).append
        (Walk.edge (hs _ (by omega) (by omega)) (hs _ (by omega) (by omega)) ⟨i,Or.inl (axisAdj _ _ _)⟩)
  rcases le_total a b with e|e
  · simpa only [show a+↑(b-a).natAbs=b by omega] using
      w a (b-a).natAbs (fun t p q => h t (by omega))
  · simpa only [show b+↑(b-a).natAbs=a by omega] using
      (w b (b-a).natAbs (fun t p q => h t (by omega))).rev


def onRay (x y:X d) (s:Fin d × Bool) :=
  (∀ j,j ≠ s.1 → y j=x j) ∧ (if s.2 then x s.1 < y s.1 else y s.1 < x s.1)

set_option maxHeartbeats 1200000 in
lemma rayUnique {s t:Fin d × Bool} (h:onRay x y s) (g:onRay x y t) : s=t := by
  have k : s.1=t.1 := by
    by_contra e
    have l := g.1 _ e
    have w := h.2
    split at w <;> omega
  apply Prod.ext k
  have a := h.2
  have b := g.2
  rw [k] at a
  split at a <;> split at b <;> first | omega | simp_all

set_option maxHeartbeats 1200000 in
lemma free (B:Finset (X d)) (h:B.card < 2*d) (x:X d) :
    ∃ s:Fin d × Bool,∀ y,onRay x y s → y∉B := by
  by_contra! bad
  choose y hy byy using bad
  have inj : Function.Injective y := by
    intro s t e
    exact rayUnique (hy s) (e.symm ▸ hy t)
  have le := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=B) y (fun s _ => byy s) inj.injOn
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at le
  omega

set_option maxHeartbeats 1200000 in
lemma neighbor (B:Finset (X d)) (h:B.card < 2*d) (x:X d) :
    ∃ y∉B,Adj x y ∧ rho y x ≤ 1 := by
  obtain ⟨⟨i,b⟩,g⟩ := free B h x
  cases b
  · let y := Function.update x i (x i-1)
    have e : step y i = x := by simp [step,y]
    refine ⟨y,g y ?_,⟨i,Or.inr e⟩,?_⟩
    · exact ⟨fun j hj => by simp [y,show j≠i from hj], by simp [y]⟩
    · rw [flip,← show step y i = x from e];exact oneStep _ _
  · refine ⟨step x i,g _ ?_,⟨i,Or.inl rfl⟩,oneStep _ _⟩
    exact ⟨fun j hj => by simp [step,show j≠i from hj], by simp [step]⟩

set_option maxHeartbeats 1200000 in
lemma level (B:Finset (X d)) (h:B.card < 2*d) (o:X d) (i:Fin d) (R:ℕ) :
    ∃ t:ℤ, o i+R < t ∧ t ≤ o i+↑(R+2*d) ∧ ∀ y∈B,y i≠t := by
  let I := Finset.Icc (o i+R+1) (o i+↑(R+2*d))
  by_contra! bad
  have sub : I ⊆ B.image (fun y => y i) := by
    intro t ht
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp ht
    obtain ⟨y,hy,he⟩ := bad t (by omega) hb
    exact Finset.mem_image.mpr ⟨y,hy,he⟩
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  unfold I at le
  rw [Int.card_Icc] at le
  omega

set_option maxHeartbeats 1200000 in
lemma opposite (B:Finset (X d)) (h:B.card < 2*d) (o:X d) (i:Fin d) (R:ℕ) :
    ∃ t:ℤ, t < o i-R ∧ o i-↑(R+2*d) ≤ t ∧ ∀ y∈B,y i≠t := by
  let I := Finset.Icc (o i-↑(R+2*d)) (o i-R-1)
  by_contra! bad
  have sub : I ⊆ B.image (fun y => y i) := by
    intro t ht
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp ht
    obtain ⟨y,hy,he⟩ := bad t (by omega) ha
    exact Finset.mem_image.mpr ⟨y,hy,he⟩
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  unfold I at le
  rw [Int.card_Icc] at le
  omega

def region (B:Finset (X d)) (o:X d) (M:ℕ) := {y | y∈cube o M ∧ y∉B}

set_option maxHeartbeats 1200000 in
lemma between {o:X d} {M:ℕ} (hx:x∈cube o M) (i:Fin d) (u:ℤ)
    (h:o i - M ≤ u ∧ u ≤ o i + M) : Function.update x i u ∈ cube o M := by
  apply Fintype.mem_piFinset.mpr
  intro j
  by_cases e:j=i
  · subst j;rw [Function.update_self, Finset.mem_Icc];exact h
  · rw [Function.update_of_ne e];exact Fintype.mem_piFinset.mp hx j

set_option maxHeartbeats 1200000 in
lemma plane (B:Finset (X d)) (o:X d) (M:ℕ) (i:Fin d)
    (hx:x∈cube o M) (hy:y∈cube o M) (hi:x i=y i) (safe:∀ z∈B,z i≠x i) :
    ∃ n≤d*(2*M),Walk (region B o M) x y n := by
  let mix := fun T:Finset (Fin d) => fun j => if j∈T then y j else x j
  have here (T) : mix T ∈ cube o M := by
    apply Fintype.mem_piFinset.mpr
    intro j
    unfold mix;split
    · exact Fintype.mem_piFinset.mp hy j
    · exact Fintype.mem_piFinset.mp hx j
  have eq (T) : mix T i=x i := by simp [mix,hi]
  have t (T:Finset (Fin d)) : ∃ n≤T.card*(2*M),Walk (region B o M) x (mix T) n := by
    induction T using Finset.induction_on with
    | empty =>
      have nb : x∉B := fun h => safe x h rfl
      refine ⟨0,Nat.zero_le _,?_⟩
      rw [show mix ∅=x by funext j;simp [mix]]
      exact .stay ⟨hx,nb⟩
    | insert j T hj ih =>
      obtain ⟨n,hn,w⟩ := ih
      have a := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (here T) j)
      have b := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy j)
      have update : mix (insert j T) = Function.update (mix T) j (y j) := by
        funext l;by_cases e:l=j <;> simp [mix,e]
      have path := along (S:=region B o M) (mix T) j (mix T j) (y j) (by
        intro r hr
        refine ⟨between (here T) j r (by omega),?_⟩
        intro bad
        apply safe _ bad
        by_cases e:i=j
        · subst j
          rw [Function.update_self]
          have hh := eq T;omega
        · rw [Function.update_of_ne e,eq])
      rw [Function.update_eq_self] at path
      refine ⟨n+(y j-mix T j).natAbs,?_,by rw [update];exact w.append path⟩
      rw [Finset.card_insert_of_notMem hj,add_mul,one_mul];omega
  simpa [mix] using t Finset.univ


set_option maxHeartbeats 1200000 in
lemma toTop (B:Finset (X d)) (h:B.card < 2*d) (o:X d) (R:ℕ)
    (hx:x∈cube o R) (nx:x∉B) :
    ∃ y:X d, ∃ i:Fin d,(∀ z∈B,z i≠y i) ∧ y∈cube o (R+2*d) ∧
      ∃ n≤2*(R+2*d), Walk (region B o (R+2*d)) x y n := by
  obtain ⟨⟨i,b⟩,clear⟩ := free B h x
  let M := R+2*d
  have hx' : x ∈ cube o M := by
    apply Fintype.mem_piFinset.mpr
    intro j
    have a := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx j)
    rw [Finset.mem_Icc];unfold M;omega
  have a := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  obtain ⟨t,bt,ht,nt⟩ : ∃ t:ℤ,(o i-M ≤ t ∧ t ≤ o i+M) ∧
      (if b then x i < t else t < x i) ∧ ∀ z∈B,z i≠t := by
    cases b
    · obtain ⟨u,lo,hi,s⟩ := opposite B h o i R
      exact ⟨u,by unfold M;omega,by simp;omega,s⟩
    · obtain ⟨u,lo,hi,s⟩ := level B h o i R
      exact ⟨u,by unfold M;omega,by simp;omega,s⟩
  have a' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx' i)
  refine ⟨Function.update x i t,i,by rw [Function.update_self];exact nt,between hx' i t bt,
    (t-x i).natAbs,show _ ≤ 2*M by omega,?_⟩
  have w := along (S:=region B o M) x i (x i) t (by
    intro u hu
    refine ⟨between hx' _ _ (by omega),?_⟩
    by_cases e:u=x i
    · rw [e,Function.update_eq_self];exact nx
    apply clear
    refine ⟨fun j hj => Function.update_of_ne hj _ _,?_⟩
    change if b then x i < Function.update x i u i else Function.update x i u i < x i
    rw [Function.update_self]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ht ⊢ <;> omega)
  rwa [Function.update_eq_self] at w

def reachLen (d M:ℕ) := 2*M+d*(2*M)+d*(2*M)
def bound (d R:ℕ) := reachLen d (R+2*d)+reachLen d (R+2*d)

set_option maxHeartbeats 1200000 in
lemma toCommon (hd:3≤d) (B:Finset (X d)) (h:B.card < 2*d) (o:X d) (R:ℕ)
    (v:X d) (hv:v∈cube o (R+2*d)) (safe:∀ i,∀ z∈B,z i≠v i)
    (hx:x∈cube o R) (nx:x∉B) :
    ∃ n≤reachLen d (R+2*d), Walk (region B o (R+2*d)) x v n := by
  obtain ⟨y,i,ci,hy,n,hn,path⟩ := toTop B h o R hx nx
  let j : Fin d := if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have ne : j≠i := by
    intro he
    have := congrArg Fin.val he
    unfold j at this;split at this <;> simp at this <;> omega
  let u := Function.update v i (y i)
  have hu := between hv i _ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i))
  obtain ⟨m,hm,q⟩ := plane B o _ i hy hu (by rw [Function.update_self]) ci
  have eq : u j=v j := Function.update_of_ne ne _ _
  obtain ⟨l,hl,r⟩ := plane B o _ j hu hv eq (by rw [Function.update_of_ne ne];exact safe j)
  exact ⟨n+m+l,Nat.add_le_add (Nat.add_le_add hn hm) hl,(path.append q).append r⟩

set_option maxHeartbeats 1200000 in
lemma route (hd:3≤d) (B:Finset (X d)) (h:B.card < 2*d) (o:X d) (R:ℕ)
    (hx:x∈cube o R) (nx:x∉B) (hy:y∈cube o R) (ny:y∉B) :
    ∃ n≤bound d R, Walk (region B o (R+2*d)) x y n := by
  choose v lo hi safe using fun i => level B h o i R
  have hv : v ∈ cube o (R+2*d) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_Icc.mpr ⟨by have := lo i;omega,hi i⟩
  obtain ⟨n,hn,s⟩ := toCommon hd B h o R v hv safe hx nx
  obtain ⟨m,hm,t⟩ := toCommon hd B h o R v hv safe hy ny
  exact ⟨n+m,Nat.add_le_add hn hm,s.append t.rev⟩


abbrev nnPath (S : Set (X d)) := Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ NN u v)
def cluster (B : Finset (X d)) (z : X d) := {w | w ∈ B ∧
  Relation.ReflTransGen (fun u v => u ∈ B ∧ v ∈ B ∧ rho u v ≤ 8) z w}
def thick (S : Set (X d)) := {y | ∃ z ∈ S, rho y z ≤ 4}
def filled (S : Set (X d)) :=
  S ∪ {z | z ∉ S ∧ Set.Finite {w | w ∉ S ∧ nnPath Sᶜ z w}}
def fam (B : Finset (X d)) := {H | ∃ z ∈ B, H = filled (thick (cluster B z))}
def large (B : Finset (X d)) := {H ∈ fam B | ∀ K ∈ fam B, H ⊆ K → K ⊆ H}
def bd (S : Set (X d)) := {z | z ∉ S ∧ ∃ y ∈ S, NN z y}
def diam (S : Set (X d)) := sSup {r : ℝ | ∃ u ∈ S, ∃ v ∈ S, r = rho u v}
def joined (S : Set (X d)) := ∀ x ∈ S, ∀ y ∈ S, nnPath S x y
def line (S : Set (X d)) (x : X d) (i : Fin d) := ∀ z ∈ S, z i ≠ x i
variable {B : Finset (X d)} {T H K : Set (X d)} {i : Fin d} {u v w : X d}

set_option maxHeartbeats 1200000 in
lemma pos (x y : X d) : 0 ≤ rho x y := norm_nonneg _

set_option maxHeartbeats 1200000 in
lemma nnAdj (h : NN x y) : Adj x y := by
  let f := fun i => (x i - y i).natAbs
  change ∑ i, f i = 1 at h
  obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ i, f i) ≠ 0 by omega)
  have he := Finset.sum_erase_add Finset.univ f hi
  have h1 : (x i - y i).natAbs = 1 := by change f i = 1; omega
  have h2 (j : Fin d) (hj : j ≠ i) : x j = y j := by
    have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
    have hf : f j ≤ ∑ k ∈ Finset.univ.erase i, f k :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (f k)) hj'
    have hz : (x j - y j).natAbs = 0 := by change f j = 0; omega
    omega
  refine ⟨i,?_⟩
  rcases (show y i = x i+1 ∨ x i = y i+1 by omega) with e|e
  · left; funext j
    by_cases hj : j = i
    · subst j; simp [step,e]
    · exact (Function.update_of_ne hj _ _).trans (h2 j hj)
  · right; funext j
    by_cases hj : j = i
    · subst j; simp [step,e]
    · exact (Function.update_of_ne hj _ _).trans (h2 j hj).symm

set_option maxHeartbeats 1200000 in
lemma revN (h : NN x y) : NN y x := by
  obtain ⟨i,hi⟩ := nnAdj h
  exact adNN ⟨i,hi.symm⟩

set_option maxHeartbeats 1200000 in
lemma lenN (h : NN x y) : rho x y ≤ 1 := by
  obtain ⟨i,h|h⟩ := nnAdj h
  · subst y; rw [flip]; exact oneStep _ _
  · subst x; exact oneStep _ _

set_option maxHeartbeats 1200000 in
lemma revP (h : nnPath S x y) : nnPath S y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.2.1,h.1,revN h.2.2⟩ ih

set_option maxHeartbeats 1200000 in
lemma cat (h : nnPath S x y) (g : nnPath S y z) : nnPath S x z :=
  Relation.ReflTransGen.trans h g

set_option maxHeartbeats 1200000 in
lemma monoP (h : nnPath S x y) (hs : S ⊆ T) : nnPath T x y := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih ⟨hs h.1,hs h.2.1,h.2.2⟩

set_option maxHeartbeats 1200000 in
lemma walkPath (h : Walk S x y n) (hs : S ⊆ T) : nnPath T x y := by
  induction h with
  | stay => exact .refl
  | edge a b e => exact .single ⟨hs a,hs b,adNN e⟩
  | append _ _ ih jh => exact cat ih jh

set_option maxHeartbeats 1200000 in
lemma boxPath (x y : X d) (hs : ∀ z : X d,
    (∀ i, (x i ≤ z i ∧ z i ≤ y i) ∨ (y i ≤ z i ∧ z i ≤ x i)) → z ∈ S) :
    nnPath S x y := by
  let mix := fun A : Finset (Fin d) => fun j => if j ∈ A then y j else x j
  have hp (A : Finset (Fin d)) : nnPath S x (mix A) := by
    induction A using Finset.induction_on with
    | empty =>
      rw [show mix ∅ = x by funext; simp [mix]]
    | insert i A hi ih =>
      have e : mix (insert i A) = Function.update (mix A) i (y i) := by
        funext k
        by_cases hk : k=i <;> simp [mix,hk]
      have q := along (S := S) (mix A) i (mix A i) (y i) (by
        intro t ht
        apply hs
        intro j
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          simpa [mix,hi] using ht
        rw [Function.update_of_ne hj]
        unfold mix
        split <;> omega)
      rw [Function.update_eq_self] at q
      rw [e]
      exact cat ih (walkPath q (Subset.refl _))
  simpa [mix] using hp Finset.univ

set_option maxHeartbeats 1200000 in
lemma everywhere (x y : X d) : nnPath univ x y := boxPath _ _ fun _ _ => mem_univ _

set_option maxHeartbeats 1200000 in
lemma seed (hx : x ∈ S) : x ∈ filled S := Or.inl hx

set_option maxHeartbeats 1200000 in
lemma keep (hx : x ∉ filled S) (h : nnPath Sᶜ x y) : y ∉ filled S := by
  have hy : y ∉ S := by
    induction h with
    | refl => exact fun hz => hx (seed hz)
    | tail _ t _ => exact t.2.1
  rintro (he|⟨_,hf⟩)
  · exact hy he
  exact hx (.inr ⟨fun he => hx (seed he),
    hf.subset fun z hz => ⟨hz.1,cat (revP h) hz.2⟩⟩)

set_option maxHeartbeats 1200000 in
lemma outside (hx : x ∉ filled S) (h : nnPath Sᶜ x y) : nnPath (filled S)ᶜ x y := by
  induction h with
  | refl => exact .refl
  | tail g t ih => exact .tail ih ⟨keep hx g,keep hx (.tail g t),t.2.2⟩

set_option maxHeartbeats 1200000 in
lemma clearP (hx : line S x i) (he : y i = x i) : nnPath Sᶜ x y := by
  apply boxPath
  exact fun z hz hs => hx _ hs (by have := hz i; omega)

set_option maxHeartbeats 1200000 in
lemma distinct (hd : 3 ≤ d) (i : Fin d) : ∃ j : Fin d, j ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp [h] at this⟩
  · exact ⟨⟨0,by omega⟩,by intro he; apply h; exact congrArg Fin.val he.symm⟩

set_option maxHeartbeats 1200000 in
lemma clearOut (hd : 3 ≤ d) (hx : line S x i) : x ∉ filled S := by
  rintro (h|⟨_,hf⟩)
  · exact hx x h rfl
  obtain ⟨j,hj⟩ := distinct hd i
  obtain ⟨t,_,ht⟩ := (Set.infinite_univ : (univ : Set ℤ).Infinite).exists_notMem_finite
    (hf.image (fun v => v j))
  let y := Function.update x j t
  have he : y i = x i := Function.update_of_ne hj.symm _ _
  exact ht ⟨y,⟨fun h => hx y h he,clearP hx he⟩,Function.update_self _ _ _⟩

set_option maxHeartbeats 1200000 in
lemma coords (hd : 3 ≤ d) (hx : x ∈ filled S) (i : Fin d) :
    (∃ v ∈ S, v i ≤ x i) ∧ (∃ v ∈ S, x i ≤ v i) := by
  have hh : ¬ line S x i := fun h => clearOut hd h hx
  unfold line at hh
  push Not at hh
  obtain ⟨v,hv,he⟩ := hh
  exact ⟨⟨v,hv,he.le⟩,v,hv,he.ge⟩

set_option maxHeartbeats 1200000 in
lemma finiteFill (hd : 3 ≤ d) (hs : S.Finite) : (filled S).Finite := by
  refine (Set.Finite.pi' (t := fun i : Fin d => (fun z : X d => z i) '' S)
    (fun _ => hs.image _)).subset ?_
  intro x hx i
  by_contra hn
  exact clearOut hd (i := i) (fun v hv he => hn ⟨v,hv,he⟩) hx

set_option maxHeartbeats 1200000 in
lemma escape (hs : S.Finite) (hx : x ∉ filled S) :
    ∃ y, nnPath Sᶜ x y ∧ ∃ i : Fin d, line S y i := by
  have inf : {w | w ∉ S ∧ nnPath Sᶜ x w}.Infinite :=
    fun hf => hx (.inr ⟨fun h => hx (seed h),hf⟩)
  obtain ⟨y,hy,hn⟩ := inf.exists_notMem_finite (Set.Finite.pi'
    (t := fun i : Fin d => (fun z : X d => z i) '' S) (fun _ => hs.image _))
  refine ⟨y,hy.2,?_⟩
  by_contra! h
  apply hn
  intro i
  by_contra ht
  exact h i (fun z hz he => ht ⟨z,hz,he⟩)

set_option maxHeartbeats 1200000 in
lemma clearJoin (hd : 3 ≤ d) (hs : S.Finite) {j : Fin d}
    (hx : line S x i) (hy : line S y j) : nnPath Sᶜ x y := by
  have aux (u v : X d) (a b : Fin d) (ha : line S u a) (hb : line S v b) (ne : a ≠ b) :
      nnPath Sᶜ u v := by
    let z := Function.update u b (v b)
    exact cat (clearP (y := z) ha (Function.update_of_ne ne _ _))
      (revP (clearP hb (Function.update_self _ _ _)))
  by_cases he : i = j
  · subst j
    obtain ⟨k,hk⟩ := distinct hd i
    obtain ⟨t,_,ht⟩ := (Set.infinite_univ : (univ : Set ℤ).Infinite).exists_notMem_finite
      (hs.image (fun v => v k))
    let z : X d := fun _ => t
    have hz : line S z k := fun v hv he => ht ⟨v,hv,he⟩
    exact cat (aux x z i k hx hz hk.symm) (aux z y k i hz hy hk)
  exact aux x y i j hx hy he

set_option maxHeartbeats 1200000 in
lemma joinsOut (hd : 3 ≤ d) (hs : S.Finite) : joined (filled S)ᶜ := by
  intro x hx y hy
  obtain ⟨u,hu,i,hi⟩ := escape hs hx
  obtain ⟨v,hv,j,hj⟩ := escape hs hy
  exact outside hx (cat hu (cat (clearJoin hd hs hi hj) (revP hv)))

set_option maxHeartbeats 1200000 in
lemma entry (x : X d) (hx : x ∈ filled S) (hy : y ∈ S) :
    ∃ z ∈ S, nnPath (filled S) x z := by
  by_cases hh : x ∈ S
  · exact ⟨x,hh,.refl⟩
  have aux (w) (h : nnPath univ x w) :
      (∃ z ∈ S, nnPath (filled S) x z) ∨
      (w ∉ S ∧ nnPath Sᶜ x w ∧ nnPath (filled S) x w ∧ w ∈ filled S) := by
    induction h with
    | refl => exact .inr ⟨hh,.refl,.refl,hx⟩
    | @tail u v h t ih =>
      obtain done|⟨hu,p,q,hw⟩ := ih
      · exact .inl done
      by_cases hv : v ∈ S
      · exact .inl ⟨v,hv,.tail q ⟨hw,seed hv,t.2.2⟩⟩
      have hp : nnPath Sᶜ x v := .tail p ⟨hu,hv,t.2.2⟩
      have hv' : v ∈ filled S := by
        by_contra hn
        exact keep hn (revP hp) hx
      exact .inr ⟨hv,hp,.tail q ⟨hw,hv',t.2.2⟩,hv'⟩
  exact (aux y (everywhere x y)).resolve_right fun he => he.1 hy

set_option maxHeartbeats 1200000 in
lemma joinsIn (hs : joined S) (hn : S.Nonempty) : joined (filled S) := by
  intro x hx y hy
  obtain ⟨u,hu,pu⟩ := entry x hx hn.some_mem
  obtain ⟨v,hv,pv⟩ := entry y hy hn.some_mem
  exact cat pu (cat (monoP (hs u hu v hv) (fun _ he => seed he)) (revP pv))

set_option maxHeartbeats 1200000 in
lemma finiteThick (hs : S.Finite) : (thick S).Finite := by
  refine (hs.biUnion (fun z _ => (cube z 4).finite_toSet)).subset ?_
  rintro x ⟨z,hz,h⟩
  exact Set.mem_iUnion₂.mpr ⟨z,hz,cover (by norm_num;exact h)⟩

set_option maxHeartbeats 1200000 in
lemma inThick (hx : x ∈ S) : x ∈ thick S := ⟨x,hx,by rw [self];norm_num⟩

set_option maxHeartbeats 1200000 in
lemma boxBound (h : rho x y ≤ (n : ℝ)) (i : Fin d) :
    y i - (n : ℤ) ≤ x i ∧ x i ≤ y i + (n : ℤ) :=
  Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (cover h) i)

set_option maxHeartbeats 1200000 in
lemma toCenter (hz : z ∈ S) (h : rho x z ≤ 4) : nnPath (thick S) x z := by
  apply boxPath
  intro y hy
  have hp : y ∈ cube z 4 := by
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [Finset.mem_Icc]
    have := boxBound (n := 4) (x := x) (y := z) (by norm_num;exact h) i
    have := hy i
    omega
  exact ⟨z,hz,by simpa using unbox hp⟩

set_option maxHeartbeats 1200000 in
lemma bridge (hx : x ∈ S) (hy : y ∈ S) (h : rho x y ≤ 8) : nnPath (thick S) x y := by
  let z : X d := fun i => max (x i) (y i) - 4
  have h1 : z ∈ cube x 4 ∧ z ∈ cube y 4 := by
    constructor <;> apply Fintype.mem_piFinset.mpr <;> intro i <;>
      have := boxBound (n := 8) (x := x) (y := y) (by norm_num;exact h) i <;>
      rw [Finset.mem_Icc] <;> unfold z <;> omega
  exact cat (revP (toCenter (x := z) hx (by simpa using unbox h1.1)))
    (toCenter hy (by simpa using unbox h1.2))

set_option maxHeartbeats 1200000 in
lemma zMem (hz : z ∈ B) : z ∈ cluster B z := ⟨hz,.refl⟩

set_option maxHeartbeats 1200000 in
lemma thickNE (hz : z ∈ B) : (thick (cluster B z)).Nonempty := ⟨z,inThick (zMem hz)⟩

set_option maxHeartbeats 1200000 in
lemma thickFin (B : Finset (X d)) (z) : (thick (cluster B z)).Finite :=
  finiteThick (B.finite_toSet.subset fun _ h => h.1)

set_option maxHeartbeats 1200000 in
lemma chain (hz : z ∈ B) (hy : y ∈ cluster B z) :
    nnPath (thick (cluster B z)) z y := by
  obtain ⟨_,hy⟩ := hy
  induction hy with
  | refl => exact .refl
  | tail p e ih =>
    exact cat (ih e.1) (bridge ⟨e.1,p⟩ ⟨e.2.1,.tail p e⟩ e.2.2)

set_option maxHeartbeats 1200000 in
lemma thickJoin (hz : z ∈ B) : joined (thick (cluster B z)) := by
  rintro x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩
  exact cat (toCenter hu hx) (cat (revP (chain hz hu))
    (cat (chain hz hv) (revP (toCenter hv hy))))

set_option maxHeartbeats 1200000 in
lemma fillJoin (hz : z ∈ B) : joined (filled (thick (cluster B z))) :=
  joinsIn (thickJoin hz) (thickNE hz)

set_option maxHeartbeats 1200000 in
lemma clusterEq (hz : z ∈ B) (hx : x ∈ cluster B z) : cluster B x = cluster B z := by
  have hr : Relation.ReflTransGen (fun u v => u ∈ B ∧ v ∈ B ∧ rho u v ≤ 8) x z := by
    have he := hx.2
    clear hx
    induction he with
    | refl => exact .refl
    | tail _ h ih => exact .head ⟨h.2.1,h.1,(flip _ _).le.trans h.2.2⟩ ih
  ext y
  exact ⟨fun h => ⟨h.1,hx.2.trans h.2⟩,fun h => ⟨h.1,hr.trans h.2⟩⟩

set_option maxHeartbeats 1200000 in
lemma joinOr (hz : z ∈ B) (hw : w ∈ B) :
    thick (cluster B z) = thick (cluster B w) ∨
      Disjoint (thick (cluster B z)) (thick (cluster B w)) := by
  by_cases he : ∃ x, x ∈ thick (cluster B z) ∧ x ∈ thick (cluster B w)
  · obtain ⟨x,⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ := he
    have h : rho u v ≤ 8 := by linarith [tri u x v,flip u x]
    have hvz : v ∈ cluster B z := ⟨hv.1,.tail hu.2 ⟨hu.1,hv.1,h⟩⟩
    exact .inl (congrArg thick ((clusterEq hz hvz).symm.trans (clusterEq hw hv)))
  exact .inr (Set.disjoint_left.mpr fun x hx hy => he ⟨x,hx,hy⟩)

set_option maxHeartbeats 1200000 in
lemma absorb (h : S ⊆ filled T) : filled S ⊆ filled T := by
  intro x hx
  by_contra hn
  obtain h1|⟨_,hf⟩ := hx
  · exact hn (h h1)
  apply hn
  refine .inr ⟨fun he => hn (seed he),hf.subset ?_⟩
  rintro y ⟨_,p⟩
  exact ⟨fun he => keep hn p (h he),monoP (outside hn p) (fun v hv hs => hv (h hs))⟩

set_option maxHeartbeats 1200000 in
lemma splitSide (h : joined S) (hd : Disjoint S T) :
    S ⊆ filled T ∨ Disjoint S (filled T) := by
  by_cases he : S ⊆ filled T
  · exact .inl he
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp he
  exact .inr (Set.disjoint_left.mpr fun y hy =>
    keep hn (monoP (h _ hx _ hy) (fun _ hh => Set.disjoint_left.mp hd hh)))

set_option maxHeartbeats 1200000 in
lemma laminar (hH : H ∈ fam B) (hK : K ∈ fam B) :
    Disjoint H K ∨ H ⊆ K ∨ K ⊆ H := by
  obtain ⟨z,hz,rfl⟩ := hH
  obtain ⟨w,hw,rfl⟩ := hK
  rcases joinOr hz hw with he|he
  · rw [he]; exact .inr (.inl (Subset.refl _))
  rcases splitSide (thickJoin hz) he with hu|hu
  · exact .inr (.inl (absorb hu))
  rcases splitSide (thickJoin hw) he.symm with hv|hv
  · exact .inr (.inr (absorb hv))
  rcases splitSide (fillJoin hz) hv.symm with hg|hg
  · exact .inr (.inl hg)
  · exact .inl hg

set_option maxHeartbeats 1200000 in
lemma famFin (B : Finset (X d)) : (fam B).Finite :=
  (B.finite_toSet.image (fun z => filled (thick (cluster B z)))).subset
    (by rintro H ⟨z,hz,rfl⟩;exact ⟨z,hz,rfl⟩)

set_option maxHeartbeats 1200000 in
lemma inMax (hx : x ∈ B) : ∃ H ∈ large B, x ∈ H := by
  have h : filled (thick (cluster B x)) ∈ fam B := ⟨x,hx,rfl⟩
  obtain ⟨K,hk,m⟩ := (famFin B).exists_le_maximal h
  exact ⟨K,⟨m.1,fun _ hs hle => m.2 hs hle⟩,hk (seed (inThick (zMem hx)))⟩

set_option maxHeartbeats 1200000 in
lemma uniqueMax (hh : H ∈ large B) (hk : K ∈ large B) (hx : x ∈ H) (hy : x ∈ K) : H = K := by
  rcases laminar hh.1 hk.1 with he|he|he
  · exact False.elim (Set.disjoint_left.mp he hx hy)
  · exact Set.Subset.antisymm he (hh.2 _ hk.1 he)
  · exact Set.Subset.antisymm (hk.2 _ hh.1 he) he

def nearPath (H : Set (X d)) :=
  Relation.ReflTransGen (fun x y => x ∈ bd H ∧ y ∈ bd H ∧ rho x y ≤ 1)

def seen (H : Set (X d)) (u x : X d) := x ∈ bd H ∧ nearPath H u x

def flux (H : Set (X d)) (u x y : X d) : ℤ :=
  (if seen H u x ∧ y ∈ H then 1 else 0) - (if seen H u y ∧ x ∈ H then 1 else 0)

def tile (x : X d) := {y : X d | ∀ i, x i ≤ y i ∧ y i ≤ x i+1}

set_option maxHeartbeats 1200000 in
lemma tileClose (hx : x ∈ tile z) (hy : y ∈ tile z) : rho x y ≤ 1 := by
  have hs : x ∈ cube y 1 := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have a := hx i
    have b := hy i
    rw [Finset.mem_Icc]; omega
  simpa using unbox hs

set_option maxHeartbeats 1200000 in
lemma tileGrad (H : Set (X d)) (u z : X d) :
    ∃ f : X d → ℤ, ∀ x ∈ tile z, ∀ y ∈ tile z, NN x y →
      flux H u x y = f y - f x := by
  by_cases h : ∃ v ∈ tile z, seen H u v
  · obtain ⟨v,hv,hv'⟩ := h
    have link (x) (hx : x ∈ tile z) (hb : x ∈ bd H) : seen H u x :=
      ⟨hb,.tail hv'.2 ⟨hv'.1,hb,tileClose hv hx⟩⟩
    refine ⟨fun x => if x ∈ H then 1 else 0,?_⟩
    intro x hx y hy he
    by_cases a : x ∈ H
    · have nx : ¬ seen H u x := fun h => h.1.1 a
      by_cases b : y ∈ H
      · have ny : ¬ seen H u y := fun h => h.1.1 b
        simp [flux,a,b,nx,ny]
      · have sy := link y hy ⟨b,x,a,revN he⟩
        simp [flux,a,b,nx,sy]
    · by_cases b : y ∈ H
      · have sx := link x hx ⟨a,y,b,he⟩
        simp [flux,a,b,sx]
      · simp [flux,a,b]
  refine ⟨fun _ => 0,fun x hx y hy _ => ?_⟩
  have hx' : ¬ seen H u x := fun hx' => h ⟨x,hx,hx'⟩
  have hy' : ¬ seen H u y := fun hy' => h ⟨y,hy,hy'⟩
  simp [flux,hx',hy']

set_option maxHeartbeats 1200000 in
lemma commute (x : X d) (i j : Fin d) : step (step x i) j = step (step x j) i := by
  by_cases h : i = j
  · rw [h]
  funext k
  by_cases e : k = i
  · subst k; simp [step,h]
  by_cases e' : k = j
  · subst k; simp [step,Ne.symm h]
  simp [step,e,e']

set_option maxHeartbeats 1200000 in
lemma nnShift (i : Fin d) (e : NN x y) : NN (step x i) (step y i) := by
  obtain ⟨j,h|h⟩ := nnAdj e
  · subst y; exact adNN ⟨j,.inl (commute _ _ _)⟩
  · subst x; exact adNN ⟨j,.inr (commute _ _ _)⟩

set_option maxHeartbeats 1200000 in
lemma gridEq (H : Set (X d)) (u : X d) (i : Fin d) (e : NN x y) :
    flux H u x (step x i) - flux H u y (step y i) =
      flux H u x y - flux H u (step x i) (step y i) := by
  have lineEq (x : X d) (j : Fin d) :
      flux H u x (step x i) - flux H u (step x j) (step (step x j) i) =
        flux H u x (step x j) - flux H u (step x i) (step (step x j) i) := by
    by_cases h : j = i
    · subst j; rfl
    have one (k : Fin d) : step x k ∈ tile x := by
      intro l; by_cases he : l = k
      · subst l; simp [step]
      · simp [step,he]
    have two : step (step x j) i ∈ tile x := by
      intro k
      by_cases he : k = i
      · subst k; simp [step,Ne.symm h]
      rw [step,Function.update_of_ne he]
      exact one j k
    obtain ⟨f,hf⟩ := tileGrad H u x
    have base : x ∈ tile x := fun _ => by omega
    rw [hf _ base _ (one i) (adNN ⟨i,.inl rfl⟩),
        hf _ (one j) _ two (adNN ⟨i,.inl rfl⟩),
        hf _ base _ (one j) (adNN ⟨j,.inl rfl⟩),
        hf _ (one i) _ two (adNN ⟨j,.inl (commute _ _ _)⟩)]
    abel
  obtain ⟨j,h|h⟩ := nnAdj e
  · subst y; exact lineEq _ _
  · subst x
    have he := lineEq y j
    unfold flux at *
    omega

def pot (H : Set (X d)) (u : X d) (i : Fin d) : ℕ → X d → ℤ
  | 0,_ => 0
  | k+1,x => flux H u x (step x i) + pot H u i k (step x i)

set_option maxHeartbeats 1200000 in
lemma potDiff (H : Set (X d)) (u : X d) (i : Fin d) (e : NN x y) (n : ℕ) :
    pot H u i n x - pot H u i n y =
      flux H u x y - flux H u ((fun z => step z i)^[n] x) ((fun z => step z i)^[n] y) := by
  induction n generalizing x y with
  | zero => simp [pot]
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,pot,pot]
    have h := ih (nnShift i e)
    have g := gridEq H u i e
    omega

set_option maxHeartbeats 1200000 in
lemma gone (h : H.Finite) (i : Fin d) (x : X d) :
    ∀ᶠ n : ℕ in atTop, (fun z => step z i)^[n] x ∉ H := by
  obtain ⟨k,hk⟩ := (h.image (fun z => z i)).bddAbove
  filter_upwards [eventually_ge_atTop ((k-x i).toNat+1)] with n hn
  intro he
  have hs := hk (Set.mem_image_of_mem (fun z => z i) he)
  have eq (n : ℕ) : ((fun z => step z i)^[n] x) i = x i + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (step ((fun z => step z i)^[n] x) i) i = _
      rw [show ∀ z : X d, step z i i = z i + 1 from fun z => Function.update_self _ _ _,ih]
      omega
  change ((fun z => step z i)^[n] x) i ≤ k at hs
  rw [eq] at hs
  omega

set_option maxHeartbeats 1200000 in
lemma potEdge (h : H.Finite) (u : X d) (i : Fin d) (he : NN x y) :
    ∀ᶠ n : ℕ in atTop, pot H u i n x - pot H u i n y = flux H u x y := by
  filter_upwards [gone h i x,gone h i y] with n hx hy
  rw [potDiff H u i he]
  simp [flux,hx,hy]

set_option maxHeartbeats 1200000 in
lemma potFlat (h : H.Finite) (u : X d) (i : Fin d) (hp : nnPath S x y)
    (hs : S = H ∨ S = Hᶜ) :
    ∀ᶠ n : ℕ in atTop, pot H u i n x = pot H u i n y := by
  induction hp with
  | refl => exact Filter.Eventually.of_forall fun _ => rfl
  | @tail v w p e ih =>
    have hz : flux H u v w = 0 := by
      obtain rfl|rfl := hs
      · have a : ¬ seen S u v := fun hh => hh.1.1 e.1
        have b : ¬ seen S u w := fun hh => hh.1.1 e.2.1
        simp [flux,a,b]
      · simp [flux,show v ∉ H from e.1,show w ∉ H from e.2.1]
    filter_upwards [ih,potEdge h u i e.2.2] with n hn hn'
    exact hn.trans (sub_eq_zero.mp (hn'.trans hz))

set_option maxHeartbeats 1200000 in
lemma boundaryWalk (hd : 3 ≤ d) (h : H.Finite) (hi : joined H) (ho : joined Hᶜ)
    (hx : x ∈ bd H) (hy : y ∈ bd H) : nearPath H x y := by
  obtain ⟨nx,u,hu,hxu⟩ := hx
  obtain ⟨ny,v,hv,hyv⟩ := hy
  let i : Fin d := ⟨0,by omega⟩
  have a := potFlat h x i (hi u hu v hv) (.inl rfl)
  have b := potFlat h x i (ho x nx y ny) (.inr rfl)
  obtain ⟨n,ha,hb,h1,h2⟩ := (a.and (b.and ((potEdge h x i hxu).and (potEdge h x i hyv)))).exists
  have sx : seen H x x := ⟨⟨nx,u,hu,hxu⟩,.refl⟩
  by_contra hn
  have sy : ¬ seen H x y := fun he => hn he.2
  simp [flux,sx,hu,nx,sy,ny,hv] at h1 h2
  omega

set_option maxHeartbeats 1200000 in
lemma boundaryNE (hd : 3 ≤ d) (hh : H ∈ fam B) : (bd H).Nonempty := by
  obtain ⟨z,hz,rfl⟩ := hh
  let K := filled (thick (cluster B z))
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨p,hp⟩ := Set.Finite.exists_maximalFor (fun y : X d => y i) K
    (finiteFill hd (thickFin _ _)) ⟨z,seed (inThick (zMem hz))⟩
  refine ⟨step p i,?_,p,hp.1,adNN ⟨i,.inr rfl⟩⟩
  intro hs
  have h := hp.2 hs (show p i ≤ step p i i by simp [step])
  change step p i i ≤ p i at h
  simp [step] at h

set_option maxHeartbeats 1200000 in
lemma bdSource (h : x ∈ bd (filled S)) : ∃ y ∈ S, NN x y := by
  obtain ⟨hx,y,hy,he⟩ := h
  refine ⟨y,?_,he⟩
  by_contra hn
  exact keep hx (.single ⟨fun h => hx (seed h),hn,he⟩) hy

set_option maxHeartbeats 1200000 in
lemma bdAvoid (hh : H ∈ fam B) (hx : x ∈ bd H) (hy : rho y x ≤ 1) : y ∉ B := by
  obtain ⟨z,hz,rfl⟩ := hh
  obtain ⟨v,⟨w,hw,hv⟩,e⟩ := bdSource hx
  intro h
  have hd : rho w y ≤ 8 := by
    linarith [tri w v y,tri v x y,flip v w,flip v x,flip x y,lenN e]
  exact hx.1 (seed ⟨y,⟨h,.tail hw.2 ⟨hw.1,h,hd⟩⟩,by linarith [flip x y]⟩)

def patch (B : Finset (X d)) (H : Set (X d)) :=
  {x | x ∉ B ∧ ∃ y ∈ H, rho x y ≤ 2}

set_option maxHeartbeats 1200000 in
lemma patchBall (hh : H ∈ fam B) (hx : x ∈ bd H) (hy : rho y x ≤ 1) : y ∈ patch B H := by
  obtain ⟨v,hv,h⟩ := hx.2
  exact ⟨bdAvoid hh hx hy,v,hv,by linarith [tri y x v,lenN h]⟩

set_option maxHeartbeats 1200000 in
lemma patchJoin (hd : 3 ≤ d) (hh : H ∈ fam B) (hx : x ∈ bd H) (hy : y ∈ bd H) :
    nnPath (patch B H) x y := by
  have hp : nearPath H x y := by
    obtain ⟨z,hz,rfl⟩ := hh
    exact boundaryWalk hd (finiteFill hd (thickFin B z)) (fillJoin hz)
      (joinsOut hd (thickFin B z)) hx hy
  clear hy
  induction hp with
  | refl => exact .refl
  | @tail v w g e ih =>
    refine cat ih (boxPath v w ?_)
    intro z hz
    apply patchBall hh e.1
    have ht : z ∈ cube v 1 := by
      apply Fintype.mem_piFinset.mpr
      intro i
      have p := boxBound (n := 1) (x := v) (y := w) (by simpa using e.2.2) i
      have := hz i
      rw [Finset.mem_Icc]
      omega
    simpa using unbox ht

abbrev MaxSet (B : Finset (X d)) := {H // H ∈ large B}

def allow (B : Finset (X d)) (x y : X d) := {v | v ∉ B ∧
    (v = x ∨ v = y ∨ ∃ H ∈ large B, (x ∈ H ∨ y ∈ H) ∧ ∃ z ∈ H, rho v z ≤ 2)}

set_option maxHeartbeats 1200000 in
lemma pathRep (hd : 3 ≤ d) (B : Finset (X d)) :
    ∃ (rep : MaxSet B → X d) (ψ : X d → X d),
    (∀ H, rep H ∈ bd H.val) ∧
    (∀ y (H : MaxSet B), y ∈ H.val → ψ y = rep H) ∧
    (∀ y, (∀ H ∈ large B,y ∉ H) → ψ y = y) ∧
    ∀ x y, NN x y → ψ x ∈ allow B x y ∧ nnPath (allow B x y) (ψ x) (ψ y) := by
  choose rep hr using fun H : MaxSet B => boundaryNE hd H.property.1
  let ψ := fun x : X d => if h : ∃ H : MaxSet B, x ∈ H.val then rep h.choose else x
  have inside (y : X d) (H : MaxSet B) (hy : y ∈ H.val) : ψ y = rep H := by
    have hh : ∃ K : MaxSet B, y ∈ K.val := ⟨H,hy⟩
    have he : hh.choose = H := Subtype.ext (uniqueMax hh.choose.property H.property hh.choose_spec hy)
    rw [show ψ y = rep hh.choose from dif_pos hh,he]
  have free (y) (h : ∀ H ∈ large B,y ∉ H) : ψ y = y :=
    dif_neg (by rintro ⟨H,hh⟩;exact h _ H.property hh)
  refine ⟨rep,ψ,hr,inside,free,?_⟩
  intro x y e
  let A := allow B x y
  have side (v) (hv : v = x ∨ v = y) (H : MaxSet B) (hh : v ∈ H.val) : patch B H.val ⊆ A := by
    intro z hz
    exact ⟨hz.1,.inr (.inr ⟨H.val,H.property,by rcases hv with rfl|rfl <;> simp [hh],hz.2⟩)⟩
  have stay (v) (hv : v = x ∨ v = y) : ψ v ∈ A := by
    by_cases h : ∃ H : MaxSet B, v ∈ H.val
    · obtain ⟨H,hh⟩ := h
      rw [inside _ H hh]
      exact side _ hv H hh (patchBall H.property.1 (hr H) (by rw [self];norm_num))
    have he : ∀ H ∈ large B, v ∉ H := fun H hH he => h ⟨⟨H,hH⟩,he⟩
    rw [free _ he]
    exact ⟨fun h' => by obtain ⟨H,hH,hv'⟩ := inMax h';exact he H hH hv',hv.imp_right Or.inl⟩
  refine ⟨stay x (.inl rfl),?_⟩
  by_cases same : ∃ H : MaxSet B, x ∈ H.val ∧ y ∈ H.val
  · obtain ⟨H,hx,hy⟩ := same
    rw [inside x H hx,inside y H hy]
  have chain (v w) (hv : v = x ∨ v = y) (ne : NN v w)
      (ns : ∀ H : MaxSet B, v ∈ H.val → w ∉ H.val) : v ∈ A ∧ nnPath A (ψ v) w ∨ ψ v = v := by
    by_cases h : ∃ H : MaxSet B, v ∈ H.val
    · obtain ⟨H,hh⟩ := h
      have hw : w ∈ bd H.val := ⟨ns H hh,v,hh,revN ne⟩
      rw [inside v H hh]
      exact .inl ⟨side v hv H hh (patchBall H.property.1 hw (lenN ne)),
        monoP (patchJoin hd H.property.1 (hr H) hw) (side v hv H hh)⟩
    exact .inr (free v fun K hk he => h ⟨⟨K,hk⟩,he⟩)
  have a1 := chain x y (.inl rfl) e (fun H hx hy => same ⟨H,hx,hy⟩)
  have a2 := chain y x (.inr rfl) (revN e) (fun H hy hx => same ⟨H,hx,hy⟩)
  rcases a1 with ⟨hx,hp⟩|hx <;> rcases a2 with ⟨hy,hq⟩|hy
  · exact cat hp (cat (.single ⟨hy,hx,revN e⟩) (revP hq))
  · rwa [hy]
  · rw [hx];exact revP hq
  · have b1 := stay x (.inl rfl)
    have b2 := stay y (.inr rfl)
    rw [hx] at b1
    rw [hy] at b2
    rw [hx,hy]
    exact .single ⟨b1,b2,e⟩

set_option maxHeartbeats 1200000 in
lemma simple {Y : Type} (S : Set Y) (R : Y → Y → Prop) {x y : Y} (hx : x ∈ S)
    (h : Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ R u v) x y) :
    ∃ (n : ℕ) (f : ℕ → Y), f 0 = x ∧ f n = y ∧ (∀ k ≤ n, f k ∈ S) ∧
      (∀ k < n, R (f k) (f (k+1))) ∧ Set.InjOn f (Set.Iic n) := by
  let P := fun (y : Y) (n : ℕ) => ∃ f : ℕ → Y, f 0 = x ∧ f n = y ∧
    (∀ k ≤ n, f k ∈ S) ∧ (∀ k < n, R (f k) (f (k+1)))
  have ex : ∃ n, P y n := by
    induction h with
    | refl => exact ⟨0,fun _ => x,rfl,rfl,fun _ _ => hx,by simp⟩
    | @tail u v p e ih =>
      obtain ⟨n,f,f0,fn,hf,hr⟩ := ih
      refine ⟨n+1,fun k => if k ≤ n then f k else v,by simp [f0],by simp,?_,?_⟩
      · intro k _
        dsimp only
        split
        next h => exact hf k h
        next => exact e.2.1
      · intro k hk
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hl
        · simpa [fn] using e.2.2
        · simpa [hl.le,show k+1 ≤ n by omega] using hr k hl
  let n := Nat.find ex
  obtain ⟨f,f0,fn,hf,hr⟩ := Nat.find_spec ex
  refine ⟨n,f,f0,fn,hf,hr,?_⟩
  have ne (i j : ℕ) (hij : i < j) (hj : j ≤ n) (he : f i = f j) : False := by
    let m := n-(j-i)
    let g := fun k => if k ≤ i then f k else f (k+(j-i))
    have hi (k) (hk : i ≤ k) : g k = f (k+(j-i)) := by
      rcases hk.eq_or_lt with rfl|h
      · simp [g,show i+(j-i)=j by omega,he]
      simp [g,not_le.mpr h]
    have hn : m < n := by unfold m; omega
    apply Nat.find_min ex hn
    refine ⟨g,by simp [g,f0],?_,?_,?_⟩
    · rw [hi m (by unfold m; omega),show m+(j-i)=n by unfold m;omega]
      exact fn
    · intro k hk
      unfold g
      split <;> apply hf <;> unfold m at hk <;> omega
    · intro k hk
      by_cases hk' : k < i
      · rw [show g k = f k from if_pos hk'.le, show g (k+1) = f (k+1) from if_pos hk']
        exact hr _ (by omega)
      rw [hi k (by omega),hi _ (by omega),show k+1+(j-i) = k+(j-i)+1 by omega]
      exact hr _ (by unfold m at hk; omega)
  intro i hi j hj he
  rcases lt_trichotomy i j with hl|he'|hl
  · exact False.elim (ne i j hl hj he)
  · exact he'
  · exact False.elim (ne j i hl hi he.symm)

abbrev E (d : ℕ) := X d × Fin d
def tip (e : E d) := step e.1 e.2
def uses (n : E d → ℕ) (r : E d → ℕ → X d) (e a : E d) := ∃ k < n a,
  (r a k = e.1 ∧ r a (k+1) = tip e) ∨ (r a k = tip e ∧ r a (k+1) = e.1)
def near (B : Finset (X d)) (n : E d → ℕ) (r : E d → ℕ → X d) :=
  ∀ a, ∀ k ≤ n a, r a k = a.1 ∨ r a k = tip a ∨
    ∃ H ∈ large B, (a.1 ∈ H ∨ tip a ∈ H) ∧ ∃ z ∈ H, rho (r a k) z ≤ 2

set_option maxHeartbeats 1200000 in
lemma paths (hd : 3 ≤ d) (B : Finset (X d)) :
    ∃ (rep : MaxSet B → X d) (ψ : X d → X d) (n : E d → ℕ) (r : E d → ℕ → X d),
    (∀ H, rep H ∈ bd H.val) ∧
    (∀ y (H : MaxSet B), y ∈ H.val → ψ y = rep H) ∧
    (∀ y, (∀ H ∈ large B,y ∉ H) → ψ y = y) ∧
    (∀ e, r e 0 = ψ e.1 ∧ r e (n e) = ψ (tip e) ∧ (∀ k ≤ n e, r e k ∉ B) ∧
      (∀ k < n e, NN (r e k) (r e (k+1))) ∧ Set.InjOn (r e) (Set.Iic (n e))) ∧
    near B n r := by
  obtain ⟨rep,ψ,hr,hi,hf,he⟩ := pathRep hd B
  have aux (a : E d) := he _ _ (show NN a.1 (tip a) from adNN ⟨a.2,.inl rfl⟩)
  choose n r r0 rn rc nn inj using fun a => simple (allow B a.1 (tip a)) NN (aux a).1 (aux a).2
  exact ⟨rep,ψ,n,r,hr,hi,hf,fun e =>
    ⟨r0 e,rn e,fun k hk => (rc e k hk).1,nn e,inj e⟩,fun a k hk => (rc a k hk).2⟩

set_option maxHeartbeats 1200000 in
lemma filledRadius (hd : 3 ≤ d) (hx : x ∈ filled (thick S)) {r : ℝ}
    (bound : ∀ w ∈ S, rho w z ≤ r) (hr : 0 ≤ r) : rho x z ≤ r+4 := by
  apply (pi_norm_le_iff_of_nonneg (by linarith : (0:ℝ) ≤ r+4)).mpr
  intro i
  have ex : ∃ v ∈ thick S, v i = x i := by
    by_contra! hn
    exact clearOut hd (i := i) hn hx
  obtain ⟨v,⟨w,hw,hv⟩,he⟩ := ex
  have h : rho v z ≤ r+4 := by linarith [tri v w z,bound w hw]
  have hm := (norm_le_pi_norm (fun j => (v j : ℝ) - z j) i).trans h
  simpa only [he] using hm

set_option maxHeartbeats 1200000 in
lemma radius (hd : 3 ≤ d) (hz : z ∈ B) :
    ∃ w ∈ cluster B z, ∀ x ∈ filled (thick (cluster B z)), rho x z ≤ rho w z + 4 := by
  have ht : (cluster B z).Finite := B.finite_toSet.subset fun _ h => h.1
  obtain ⟨w,hw,hm⟩ := Finset.exists_max_image ht.toFinset (fun w => rho w z)
    ⟨z,ht.mem_toFinset.mpr (zMem hz)⟩
  exact ⟨w,ht.mem_toFinset.mp hw,fun _ hx =>
    filledRadius hd hx (fun _ h => hm _ (ht.mem_toFinset.mpr h)) (pos w z)⟩

set_option maxHeartbeats 1200000 in
lemma diamBound (hd : 3 ≤ d) (hz : z ∈ B) :
    ∃ w ∈ cluster B z, diam (filled (thick (cluster B z))) ≤ 2 * (rho w z + 4) ∧
    ∀ x ∈ filled (thick (cluster B z)), rho x z ≤ rho w z + 4 := by
  obtain ⟨w,hw,b⟩ := radius hd hz
  have h : z ∈ filled (thick (cluster B z)) := seed (inThick (zMem hz))
  refine ⟨w,hw,csSup_le ⟨rho z z,z,h,z,h,rfl⟩ ?_,b⟩
  rintro r ⟨u,hu,v,hv,rfl⟩
  linarith [tri u z v,flip v z,b u hu,b v hv]

variable {len : E d → ℕ} {rte : E d → ℕ → X d} {e a : E d}

set_option maxHeartbeats 1200000 in
lemma nearUse (hd : 3 ≤ d) (h : near B len rte) (he : uses len rte e a) :
    rho a.1 e.1 ≤ 1 ∨ ∃ z ∈ B, ∃ w ∈ cluster B z, rho e.1 z ≤ rho w z + 6 ∧
      rho a.1 z ≤ rho w z + 5 := by
  obtain ⟨k,hk,h1|h2⟩ := he
  all_goals
    have hz : e.1 = a.1 ∨ e.1 = tip a ∨
        ∃ H ∈ large B, (a.1 ∈ H ∨ tip a ∈ H) ∧ ∃ z ∈ H, rho e.1 z ≤ 2 := by
      first | rw [← h1.1]; exact h a k hk.le
            | rw [← h2.2]; exact h a (k+1) hk
    have t : rho (tip a) a.1 ≤ 1 := oneStep _ _
    rcases hz with hz|hz|⟨H,hH,ha,z,hz,hz'⟩
    · left; rw [hz,self];norm_num
    · left; rw [hz,flip]; exact t
    · obtain ⟨u,hu,rfl⟩ := hH.1
      obtain ⟨w,hw,b⟩ := radius hd hu
      refine .inr ⟨u,hu,w,hw,by linarith [tri e.1 z u,b z hz],?_⟩
      rcases ha with ha|ha
      · linarith [b a.1 ha]
      · linarith [b _ ha,tri a.1 (tip a) u,flip a.1 (tip a)]

def boxE (z : X d) (n : ℕ) := (cube z n) ×ˢ (Finset.univ : Finset (Fin d))
def useSet (len : E d → ℕ) (rte : E d → ℕ → X d) (e : E d) := {a | uses len rte e a}
def loadE (len : E d → ℕ) (rte : E d → ℕ → X d) (e : E d) : ℝ :=
  Nat.card {a : E d // uses len rte e a}

set_option maxHeartbeats 1200000 in
lemma inE (h : rho a.1 z ≤ (n : ℝ)) : a ∈ boxE z n :=
  Finset.mem_product.mpr ⟨cover h,Finset.mem_univ _⟩

set_option maxHeartbeats 1200000 in
lemma finiteUses (hd : 3 ≤ d) (h : near B len rte) (e : E d) :
    (useSet len rte e).Finite := by
  let K := fun z w : X d => boxE z ⌈rho w z + 5⌉₊
  refine ((boxE e.1 1).finite_toSet.union
    (B.finite_toSet.biUnion fun z _ => B.finite_toSet.biUnion fun w _ =>
      (K z w).finite_toSet)).subset ?_
  intro a ha
  rcases nearUse hd h ha with hu | ⟨z,hz,w,hw,_,hu⟩
  · exact .inl (inE (by simpa using hu))
  · exact .inr (mem_iUnion₂.mpr ⟨z,hz,mem_iUnion₂.mpr
      ⟨w,hw.1,inE (hu.trans (Nat.le_ceil _))⟩⟩)

set_option maxHeartbeats 1200000 in
lemma countUses (z : X d) (n : ℕ) (h : ∀ a, uses len rte e a → rho a.1 z ≤ (n : ℝ)) :
    loadE len rte e ≤ (2*n+1:ℝ)^d*d := by
  have hh : useSet len rte e ⊆ (↑(boxE z n) : Set (E d)) := fun a ha => inE (h a ha)
  have hc := Set.ncard_le_ncard hh (boxE z n).finite_toSet
  rw [Set.ncard_coe_finset,← Nat.card_coe_set_eq] at hc
  rw [boxE,Finset.card_product,cardCube,Finset.card_univ,Fintype.card_fin] at hc
  change (Nat.card (useSet len rte e) : ℝ) ≤ _
  exact_mod_cast hc

def cap (d : ℕ) := 100*d+100
def rad (d : ℕ) := 32*d+12
def cst (d : ℕ) : ℝ := (cap d : ℝ) + bound d (rad d) + (2*(rad d : ℝ)+1)^d*d

def closeC (x : X d) (A : ℝ) (B : Finset (X d)) := ∀ z, rho z x ≤ 11*A →
  (B.filter (fun w => rho w z ≤ (cap d : ℝ))).card < 2*d
def farC (x : X d) (A : ℝ) (B : Finset (X d)) := ∀ z ∈ B, 10*A < rho z x →
  ∀ w ∈ cluster B z, rho w z ≤ (1+rho z x)^((1:ℝ)/(100*d))

variable {A : ℝ}

set_option maxHeartbeats 1200000 in
lemma limited (hz : z ∈ B) (h : B.card < 2*d) (hy : y ∈ cluster B z) :
    rho y z ≤ 16*d := by
  obtain ⟨n,f,f0,fn,hf,hr,hi⟩ := simple (↑B : Set (X d))
    (fun u v => rho u v ≤ 8) hz hy.2
  have hc : n ≤ B.card := by
    rw [← Finset.card_range n]
    exact Finset.card_le_card_of_injOn f
      (fun k hk => hf k (Finset.mem_range.mp hk).le)
      (fun _ hk _ hl he => hi (Finset.mem_range.mp hk).le (Finset.mem_range.mp hl).le he)
  have ht (k) (hk : k ≤ n) : rho (f k) z ≤ 8*k := by
    induction k with
    | zero => simp [f0,self]
    | succ k ih =>
      have hu : rho (f k) (f (k+1)) ≤ 8 := hr k hk
      push_cast
      linarith [ih (by omega),tri (f (k+1)) (f k) z,flip (f k) (f (k+1))]
  have hw := ht n le_rfl
  rw [fn] at hw
  have he : (n : ℝ) < 2*d := by exact_mod_cast lt_of_le_of_lt hc h
  linarith

set_option maxHeartbeats 1200000 in
lemma nearSize (h : closeC x A B) (hz : z ∈ B) (hx : rho z x ≤ 11*A)
    (hw : w ∈ cluster B z) : rho w z ≤ 16*d := by
  let D := B.filter (fun u => rho u z ≤ (cap d : ℝ))
  have hd : D.card < 2*d := h _ hx
  have hm : z ∈ D := Finset.mem_filter.mpr ⟨hz,by rw [self];positivity⟩
  apply limited hm hd
  have p := hw.2
  clear hw
  induction p with
  | refl => exact zMem hm
  | @tail u v p e ih =>
    have hl := limited hm hd (y := u) ih
    have hv : v ∈ D := by
      refine Finset.mem_filter.mpr ⟨e.2.1,?_⟩
      unfold cap
      push_cast
      linarith [tri v u z,flip v u,e.2.2,Nat.cast_nonneg (α := ℝ) d]
    exact ⟨hv,.tail ih.2 ⟨ih.1,hv,e.2.2⟩⟩

set_option maxHeartbeats 1200000 in
lemma capLow (d : ℕ) : 100 ≤ (cap d : ℝ) := by
  unfold cap; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) d]

set_option maxHeartbeats 1200000 in
lemma cstLow (d : ℕ) : (cap d : ℝ) ≤ cst d := by
  unfold cst
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

set_option maxHeartbeats 1200000 in
lemma radLow (d : ℕ) : (rad d : ℝ) + 2*d ≤ cap d := by
  unfold rad cap;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) d]

set_option maxHeartbeats 1200000 in
lemma farSmall (hd : 3 ≤ d) {r : ℝ} (hr : 100 ≤ r) :
    (1+r)^((1:ℝ)/(100*d)) ≤ r/4 := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1:ℝ)/(100*d) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 100*d)];linarith
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+r) h1).trans ?_
  rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
  exact ⟨by linarith,by nlinarith⟩

set_option maxHeartbeats 1200000 in
lemma closeDetour (hd : 3 ≤ d) (ha : (cap d : ℝ) ≤ A) (hc : closeC x A B) (hf : farC x A B)
    (hh : H ∈ fam B) (hy : y ∈ H) (hx : rho y x ≤ A) (hu : u ∈ bd H) :
    rho u y ≤ (rad d : ℝ) := by
  obtain ⟨z,hz,rfl⟩ := hh
  obtain ⟨w,hw,her⟩ := radius hd hz
  have hr : rho z x ≤ 11*A := by
    by_contra! hn
    have ah := capLow d
    have h1 := hf z hz (by linarith) w hw
    have h2 := farSmall hd (r := rho z x) (by linarith)
    linarith [tri z y x,flip z y,her y hy]
  obtain ⟨v,hv,he⟩ := hu.2
  unfold rad
  push_cast
  linarith [tri u v y,tri v z y,flip z y,her y hy,her v hv,nearSize hc hz hr hw,lenN he]

set_option maxHeartbeats 1200000 in
lemma walkLocal (hd : 3 ≤ d) (ha : (cap d : ℝ) ≤ A) (hc : closeC x A B)
    (h : y ∉ B) (hx : rho y x ≤ A) (hu : u ∉ B) (he : rho u y ≤ (rad d : ℝ)) :
    ∃ l : ℕ, ∃ f : ℕ → X d, f 0 = y ∧ f l = u ∧ (l : ℝ) ≤ cst d ∧
      (∀ k ≤ l, f k ∉ B ∧ rho (f k) y ≤ cst d) ∧ ∀ k < l, NN (f k) (f (k+1)) := by
  let D := B.filter (fun w => rho w y ≤ (cap d : ℝ))
  have hh : D.card < 2*d := hc y (by linarith [capLow d])
  obtain ⟨l,hl,p⟩ := route hd D hh y (rad d) (x := y) (y := u)
    (cover (by rw [self]; positivity)) (fun hm => h (Finset.mem_filter.mp hm).1)
    (cover he) (fun hm => hu (Finset.mem_filter.mp hm).1)
  obtain ⟨f,f0,fl,fs,fe⟩ := p.record
  refine ⟨l,f,f0,fl,?_,?_,fun k hk => adNN (fe k hk)⟩
  · have h1 : (l:ℝ) ≤ bound d (rad d) := by exact_mod_cast hl
    exact h1.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))
  intro k hk
  have h2 : rho (f k) y ≤ cap d := (unbox (fs k hk).1).trans (by push_cast; exact radLow d)
  exact ⟨fun he => (fs k hk).2 (Finset.mem_filter.mpr ⟨he,h2⟩),h2.trans (cstLow _)⟩

set_option maxHeartbeats 1200000 in
lemma useDist (hd : 3 ≤ d) (ha : (cap d : ℝ) ≤ A) (hc : closeC x A B) (hf : farC x A B)
    (hn : near B len rte) (he : uses len rte e a) :
    (rho e.1 x ≤ 4*A → rho a.1 e.1 ≤ rad d) ∧
      rho a.1 e.1 ≤ (rad d : ℝ) + rho a.1 x := by
  have ar : 1 ≤ (rad d : ℝ) := by
    unfold rad;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) d]
  have done (h : rho a.1 e.1 ≤ (rad d : ℝ)) :=
    And.intro (fun _ : rho e.1 x ≤ 4*A => h) (le_add_of_le_of_nonneg h (pos a.1 x))
  rcases nearUse hd hn he with hm|⟨z,hz,w,hw,heb,hab⟩
  · exact done (hm.trans ar)
  have h1 := tri a.1 z e.1
  rw [flip z e.1] at h1
  by_cases h : rho z x ≤ 11*A
  · apply done
    unfold rad;push_cast
    linarith [nearSize hc hz h hw]
  have hA := capLow d
  have hr := hf z hz (by linarith) w hw
  have h2 := farSmall hd (r := rho z x) (by linarith)
  constructor
  · intro he
    linarith [tri z e.1 x,flip z e.1]
  · linarith [tri z a.1 x,flip z a.1]

set_option maxHeartbeats 1200000 in
lemma useBound (hd : 3 ≤ d) (ha : (cap d : ℝ) ≤ A) (hc : closeC x A B) (hf : farC x A B)
    (hn : near B len rte) (he : uses len rte e a) (hy : rho y x ≤ A) :
    (rho e.1 x ≤ 4*A → 1+rho e.1 y ≤ cst d * (1+rho a.1 y)) ∧
    (4*A < rho e.1 x → 1+rho e.1 x ≤ cst d * (1+rho a.1 y)) := by
  obtain ⟨h1,h2⟩ := useDist hd ha hc hf hn he
  have hm : 2*(rad d : ℝ)+5 ≤ cst d := by
    apply le_trans _ (cstLow d)
    unfold rad cap
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  have h3 : 2*(rad d : ℝ)+5+4*rho a.1 y ≤ cst d*(1+rho a.1 y) := by
    nlinarith [pos a.1 y,Nat.cast_nonneg (α:=ℝ) (rad d)]
  constructor
  · intro ht
    linarith [h1 ht,tri e.1 a.1 y,flip e.1 a.1,pos a.1 y,Nat.cast_nonneg (α:=ℝ) (rad d)]
  · intro ht
    linarith [tri e.1 a.1 x,tri a.1 y x,flip e.1 a.1]

set_option maxHeartbeats 1200000 in
lemma deterministic (hd : 3 ≤ d) : (∃ M:ℕ,∃ C A₀:ℝ,20*d+20 < M ∧ 1 ≤ C ∧ C ≤ A₀ ∧
 ∀ B:Finset (X d),
 (∀ z∈B,(thick (cluster B z)).Nonempty ∧ (filled (thick (cluster B z))).Finite ∧
   (∀ u∈filled (thick (cluster B z)),∀ v∈filled (thick (cluster B z)),
      nnPath (filled (thick (cluster B z))) u v) ∧
   (∀ u∉filled (thick (cluster B z)),∀ v∉filled (thick (cluster B z)),
      nnPath ((filled (thick (cluster B z)))ᶜ) u v) ∧
   ∀ u∈filled (thick (cluster B z)),∀ i:Fin d,
      (∃ v∈thick (cluster B z),v i ≤ u i) ∧ (∃ v∈thick (cluster B z),u i ≤ v i)) ∧
 (∀ H∈fam B,∀ K∈fam B,Disjoint H K ∨ H⊆K ∨ K⊆H) ∧
 ∃ (rep:{H // H∈large B} → (X d)) (ψ:(X d) → (X d)) (n:(E d) → ℕ) (r:(E d) → ℕ → (X d)),
 (∀ H,rep H∈bd H.val) ∧
 (∀ y:(X d),∀ H:{H // H∈large B},y∈H.val → ψ y=rep H) ∧
 (∀ y:(X d),(∀ H∈large B,y∉H) → ψ y=y) ∧
 (∀ H∈large B,∀ u∈bd H,∀ v∈bd H,
   Relation.ReflTransGen (fun s t:(X d) => s∈bd H ∧ t∈bd H ∧ rho s t ≤ 1) u v) ∧
 (∀ e:(E d),r e 0=ψ e.1 ∧ r e (n e)=ψ (tip e) ∧
   (∀ k ≤ n e,r e k∉B) ∧ (∀ k < n e,NN (r e k) (r e (k+1))) ∧
   Set.InjOn (r e) (Set.Iic (n e))) ∧ near B n r ∧
 (∀ e:(E d),Set.Finite {a:(E d) | uses n r e a}) ∧
 ∀ (x:(X d)) (A:ℝ),A₀ ≤ A →
 (∀ z:(X d),rho z x ≤ 11*A → (B.filter (fun w => rho w z ≤ M)).card < 2*d) →
 (∀ z∈B,10*A < rho z x → ∀ w∈cluster B z,rho w z ≤ (1+rho z x)^((1:ℝ)/(100*d))) →
 (∀ y∉B,rho y x ≤ A → ∃ l:ℕ,∃ f:ℕ → (X d),
   f 0=y ∧ f l=ψ y ∧ (l:ℝ) ≤ C ∧
   (∀ k ≤ l,f k∉B ∧ rho (f k) y ≤ C) ∧ ∀ k < l,NN (f k) (f (k+1))) ∧
 (∀ e:(E d),rho e.1 x ≤ 4*A → (Nat.card {a:(E d) // uses n r e a}:ℝ) ≤ C) ∧
 ∀ (e a:(E d)) (y:(X d)),uses n r e a → rho y x ≤ A →
   (rho e.1 x ≤ 4*A → 1+rho e.1 y ≤ C*(1+rho a.1 y)) ∧
   (4*A < rho e.1 x → 1+rho e.1 x ≤ C*(1+rho a.1 y))) := by
  refine ⟨cap d,cst d,cst d,by unfold cap;omega,by linarith [cstLow d,capLow d],le_rfl,?_⟩
  intro B
  obtain ⟨rep,ψ,n,r,hr,hi,hf,he,hn⟩ := paths hd B
  refine ⟨?_,fun H hh K hk => laminar hh hk, rep,ψ,n,r,hr,hi,hf,?_,he,hn,finiteUses hd hn,?_⟩
  · intro z hz
    exact ⟨thickNE hz,finiteFill hd (thickFin _ _),fillJoin hz,joinsOut hd (thickFin _ _),fun u hu => coords hd hu⟩
  · intro H hH u hu v hv
    obtain ⟨z,hz,rfl⟩ := hH.1
    exact boundaryWalk hd (finiteFill hd (thickFin _ _)) (fillJoin hz) (joinsOut hd (thickFin _ _)) hu hv
  intro x A hA hc hf'
  have ha := (cstLow d).trans hA
  refine ⟨?_,?_,fun e a y h hy => useBound hd ha hc hf' hn h hy⟩
  · intro y hy hx
    by_cases H : ∃ K ∈ large B,y ∈ K
    · obtain ⟨K,hk,hy'⟩ := H
      let k : MaxSet B := ⟨K,hk⟩
      rw [hi y k hy']
      exact walkLocal hd ha hc hy hx (bdAvoid hk.1 (hr k) (by rw [self];norm_num)) (closeDetour hd ha hc hf' hk.1 hy' hx (hr k))
    · push Not at H
      rw [hf _ H]
      exact ⟨0,fun _ => y,rfl,rfl,by push_cast;linarith [capLow d,cstLow d],fun _ _ => ⟨hy,by rw [self];linarith [capLow d,cstLow d]⟩,by simp⟩
  · intro e hx
    refine (countUses e.1 (rad d) (e := e) (len := n) (rte := r) (fun a h => (useDist hd ha hc hf' hn h).1 hx)).trans ?_
    unfold cst
    exact le_add_of_nonneg_left (by positivity)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {C₀ c₀ γ : ℝ}
def mass (d : ℕ) (C₀ c₀ γ : ℝ) (j : ℕ) :=
  (4*(j:ℝ)+31)^d * (C₀+1) * Real.exp (-c₀*(j:ℝ)^γ)
def score (d j : ℕ) : ℝ := (1+(4*(j:ℝ)+31)^d*d)^2

set_option maxHeartbeats 1200000 in
lemma massPos (d : ℕ) (hC : 0 < C₀) (c₀ γ : ℝ) (j : ℕ) :
    0 ≤ mass d C₀ c₀ γ j := by unfold mass; positivity

set_option maxHeartbeats 1200000 in
lemma scorePos (d j : ℕ) : 0 ≤ score d j := sq_nonneg _

set_option maxHeartbeats 1200000 in
lemma sumAff (k : ℕ) (hc : 0 < c₀) (hg : 0 < γ) :
    Summable (fun j : ℕ => (4*(j:ℝ)+31)^k * Real.exp (-c₀*(j:ℝ)^γ)) := by
  apply (summable_nat_add_iff 1).mp
  have lim : Tendsto (fun n:ℕ => ((n:ℝ)+1)^γ) atTop atTop :=
    (tendsto_rpow_atTop hg).comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨K,hk⟩ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (((k+2:ℕ):ℝ)/γ) c₀ hc).comp lim).bddAbove_range
  have sup (n:ℕ) : ((n:ℝ)+1)^(k+2)*Real.exp (-c₀*((n:ℝ)+1)^γ) ≤ K := by
    have w := hk (Set.mem_range_self n)
    simp only [Function.comp_apply] at w
    rw [← Real.rpow_mul (by positivity),mul_div_cancel₀ _ hg.ne',Real.rpow_natCast] at w
    exact w
  have summ : Summable (fun n:ℕ => 1/((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (summ.mul_left ((35:ℝ)^k*K))
  intro n
  push_cast
  simp only [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : (0:ℝ)<((n:ℝ)+1)^2)]
  have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 4*(n+1)+31)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 4*((n:ℝ)+1)+31 ≤ 35*(n+1)) k
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (by positivity)) ?_
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_left (sup n) (by positivity : (0:ℝ) ≤ 35^k) using 1
  rw [pow_add];ring

set_option maxHeartbeats 1200000 in
lemma sumMass (d : ℕ) (C₀ : ℝ) (hc : 0 < c₀) (hg : 0 < γ) :
    Summable (mass d C₀ c₀ γ) := by
  apply ((sumAff d hc hg).mul_right (C₀+1)).congr
  intro j
  unfold mass
  ring

set_option maxHeartbeats 1200000 in
lemma sumWeighted (d : ℕ) (hC : 0 < C₀) (hc : 0 < c₀) (hg : 0 < γ) :
    Summable (fun j => mass d C₀ c₀ γ j * score d j) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (massPos d hC c₀ γ j) (scorePos d j)) _
    ((sumMass (d+(d+d)) C₀ hc hg).mul_right ((1+(d:ℝ))^2))
  intro j
  have hp : 1 ≤ (4*(j:ℝ)+31)^d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have hm := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(4*(j:ℝ)+31)^d*d)
    (show 1+(4*(j:ℝ)+31)^d*d ≤ (4*(j:ℝ)+31)^d * (1+d) by linarith) 2
  refine (mul_le_mul_of_nonneg_left hm (massPos d hC c₀ γ j)).trans_eq ?_
  unfold mass
  rw [pow_add,pow_add]
  ring

set_option maxHeartbeats 1200000 in
lemma unionBound (S:ℕ → Set Ω) (f:ℕ → ℝ) (fn:∀ n,0 ≤ f n) (fs:Summable f)
    (le:∀ n,μ.real (S n) ≤ f n) : μ.real (⋃ n,S n) ≤ ∑' n,f n := by
  have w : μ (⋃ n,S n) ≤ ENNReal.ofReal (∑' n,f n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg fn fs]
    exact (measure_iUnion_le S).trans (ENNReal.tsum_le_tsum (fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (fn n)).mpr (le n)))
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (tsum_nonneg fn)).mp w


def tailHyp (μ : Measure Ω) (Q : Ω → Finset (X d)) (C₀ c₀ γ : ℝ) :=
  ∀ z : X d, ∀ h : ℝ, 1 ≤ h →
    μ.real {ω | z∈Q ω ∧ ∃ w∈cluster (Q ω) z,h ≤ rho w z} ≤ C₀*Real.exp (-c₀*h^γ)

def bad (Q : Ω → Finset (X d)) (y : X d) (j : ℕ) : Set Ω :=
  {ω | j=0 ∨ ∃ z ∈ cube y (j+7), z∈Q ω ∧ ∃ w∈cluster (Q ω) z, (j:ℝ) ≤ rho w z}

variable {Q : Ω → Finset (X d)}

set_option maxHeartbeats 1200000 in
lemma measBad (hq : ∀ F, MeasurableSet {ω | Q ω = F}) (y : X d) (j : ℕ) :
    MeasurableSet (bad Q y j) := by
  let P := fun F : Finset (X d) =>
    j=0 ∨ ∃ z ∈ cube y (j+7), z∈F ∧ ∃ w∈cluster F z, (j:ℝ) ≤ rho w z
  have h : bad Q y j = ⋃ F : Finset (X d), {ω | Q ω = F ∧ P F} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq,exists_eq_left']
    rfl
  rw [h]
  apply MeasurableSet.iUnion
  intro F
  by_cases hF : P F
  · simpa [hF] using hq F
  · simp [hF]

set_option maxHeartbeats 1200000 in
lemma badBound (hC : 0 < C₀) (hg : 0 < γ) (ht : tailHyp μ Q C₀ c₀ γ)
    (y : X d) (j : ℕ) : μ.real (bad Q y j) ≤ mass d C₀ c₀ γ j := by
  by_cases hj : j = 0
  · subst j
    refine measureReal_le_one.trans ?_
    unfold mass
    rw [Nat.cast_zero, Real.zero_rpow hg.ne',mul_zero,mul_zero,Real.exp_zero,mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  let S := fun z : X d => {ω | z∈Q ω ∧ ∃ w∈cluster (Q ω) z, (j:ℝ) ≤ rho w z}
  have h : bad Q y j ⊆ ⋃ z∈cube y (j+7), S z := by
    rintro ω (h|⟨z,hz,h⟩)
    · exact (hj h).elim
    exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hz,h⟩⟩
  refine (measureReal_mono (μ:=μ) h (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (s:=cube y (j+7)) (fun z _ => ht z j (by exact_mod_cast (show 1 ≤ j by omega)))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,cardCube]
  unfold mass
  push_cast
  rw [← mul_assoc]
  gcongr ?_ ^ d * ?_ * _
  · linarith [Nat.cast_nonneg (α:=ℝ) j]
  · linarith

set_option maxHeartbeats 1200000 in
lemma inBad {ω : Ω} (hz : z ∈ Q ω) (hw : w ∈ cluster (Q ω) z)
    (he : rho y z ≤ rho w z+6) : ω ∈ bad Q y ⌊rho w z⌋₊ := by
  refine Or.inr ⟨z,cover ?_,hz,w,hw,Nat.floor_le (pos w z)⟩
  rw [flip]
  push_cast
  linarith [Nat.lt_floor_add_one (rho w z)]

def speed (c₀ γ : ℝ) := c₀/2 * (1/4:ℝ)^γ
def bulk (d : ℕ) (C₀ c₀ γ : ℝ) :=
  Real.exp (speed c₀ γ * (20:ℝ)^γ) + ∑' j,mass d C₀ (c₀/2) γ j

set_option maxHeartbeats 1200000 in
lemma speedPos (hc : 0 < c₀) (γ : ℝ) : 0 < speed c₀ γ := by
  unfold speed;positivity

set_option maxHeartbeats 1200000 in
lemma tailResult (hd : 3 ≤ d) (hC : 0 < C₀) (hc : 0 < c₀) (hg : 0 < γ)
    (ht : tailHyp μ Q C₀ c₀ γ) (y : X d) (u : ℝ) (hu : 1 ≤ u) :
    μ.real {ω | ∃ H∈large (Q ω),y∈H ∧ u ≤ diam H} ≤
      bulk d C₀ c₀ γ * Real.exp (-speed c₀ γ*u^γ) := by
  have hm := massPos d hC (c₀/2) γ
  have hnn : 0 ≤ ∑' j,mass d C₀ (c₀/2) γ j := tsum_nonneg hm
  by_cases hs : u ≤ 20
  · refine measureReal_le_one.trans ?_
    unfold bulk
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn) (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.one_le_exp_iff]
    have hs' := Real.rpow_le_rpow (show 0 ≤ u by linarith) hs hg.le
    nlinarith [speedPos hc γ]
  let V : ℕ → Set Ω := fun j => if u/4 ≤ (j:ℝ) then bad Q y j else ∅
  have sub : {ω | ∃ H∈large (Q ω),y∈H ∧ u ≤ diam H} ⊆ ⋃ j,V j := by
    rintro ω ⟨H,hH,hy,hD⟩
    obtain ⟨z,hz,rfl⟩ := hH.1
    obtain ⟨w,hw,hwD,hwc⟩ := diamBound hd hz
    have h : u/4 ≤ (⌊rho w z⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (rho w z)]
    refine Set.mem_iUnion.mpr ⟨⌊rho w z⌋₊,?_⟩
    dsimp only [V]
    rw [if_pos h]
    exact inBad hz hw (by linarith [hwc y hy])
  let v := Real.exp (-speed c₀ γ*u^γ)
  have hv : 0 < v := Real.exp_pos _
  have hvj (j : ℕ) : μ.real (V j) ≤ mass d C₀ (c₀/2) γ j * v := by
    dsimp only [V]
    split
    next hj =>
      refine (badBound hC hg ht y j).trans ?_
      have ha := Real.rpow_le_rpow (by linarith : (0:ℝ) ≤ (1/4)*u)
        (show (1/4:ℝ)*u ≤ j by linarith) hg.le
      rw [Real.mul_rpow (by norm_num) (by linarith)] at ha
      unfold mass v speed
      rw [mul_assoc ((4*(j:ℝ)+31)^d * (C₀+1)),← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left ha hc.le]
    next =>
      rw [measureReal_empty]
      exact mul_nonneg (hm j) hv.le
  refine (measureReal_mono (μ:=μ) sub (measure_ne_top _ _)).trans ((unionBound V (fun j => mass d C₀ (c₀/2) γ j*v)
    (fun j => mul_nonneg (hm j) hv.le) ((sumMass d C₀ (half_pos hc) hg).mul_right v) hvj).trans ?_)
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le) hv.le

def toll (Q : Ω → Finset (X d)) (y : X d) (j : ℕ) : Ω → ℝ :=
  (bad Q y j).indicator (fun _ => score d j)

set_option maxHeartbeats 1200000 in
lemma tollPos (Q : Ω → Finset (X d)) (y : X d) (j : ℕ) (ω : Ω) :
    0 ≤ toll Q y j ω := Set.indicator_nonneg (fun _ _ => scorePos d j) _

set_option maxHeartbeats 1200000 in
lemma sumToll (Q : Ω → Finset (X d)) (y : X d) (ω : Ω) :
    Summable (fun j => toll Q y j ω) := by
  let V := (Q ω) ×ˢ (Q ω)
  obtain ⟨K,hK⟩ := (V.finite_toSet.image (fun p : X d × X d => rho p.1 p.2)).bddAbove
  apply summable_of_ne_finset_zero (s := Finset.range (⌈K⌉₊ + 1))
  intro j hj
  rw [Finset.mem_range] at hj
  unfold toll
  apply Set.indicator_of_notMem
  rintro (h|⟨z,_,hz,w,hw,h⟩)
  · omega
  have hh : rho w z ≤ K := hK ⟨(w,z),Finset.mem_product.mpr ⟨hw.1,hz⟩,rfl⟩
  have : j ≤ ⌈K⌉₊ := by exact_mod_cast (h.trans (hh.trans (Nat.le_ceil K)))
  omega

set_option maxHeartbeats 1200000 in
lemma tollIntegral (hC : 0 < C₀) (hc : 0 < c₀) (hg : 0 < γ) (ht : tailHyp μ Q C₀ c₀ γ)
    (hq : ∀ F, MeasurableSet {ω | Q ω = F}) (y : X d) :
    Integrable (fun ω => ∑' j,toll Q y j ω) μ ∧
    (∫ ω, ∑' j,toll Q y j ω ∂μ) ≤ ∑' j,mass d C₀ c₀ γ j * score d j := by
  have hint (j : ℕ) : Integrable (toll Q y j) μ :=
    (integrable_const _).indicator (measBad hq y j)
  have val (j : ℕ) : (∫ ω,toll Q y j ω ∂μ) = μ.real (bad Q y j) * score d j := by
    unfold toll
    rw [integral_indicator (measBad hq y j),setIntegral_const,smul_eq_mul]
  have nn (j : ℕ) : 0 ≤ ∫ ω, toll Q y j ω ∂μ :=
    integral_nonneg (tollPos Q y j)
  have le (j : ℕ) : (∫ ω,toll Q y j ω ∂μ) ≤ mass d C₀ c₀ γ j * score d j := by
    rw [val]
    exact mul_le_mul_of_nonneg_right (badBound hC hg ht y j) (scorePos _ _)
  have hs := sumWeighted d hC hc hg
  have hsum : Summable (fun j => ∫ ω,toll Q y j ω ∂μ) :=
    Summable.of_nonneg_of_le nn le hs
  have he := integral_tsum_of_summable_integral_norm hint (by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (tollPos Q y _ _)] using hsum)
  rw [← he]
  refine ⟨?_,hsum.tsum_le_tsum le hs⟩
  by_contra h
  have hh := hsum.le_tsum 0 (fun j _ => nn j)
  rw [he, integral_undef h,val,show bad Q y 0 = Set.univ from
    Set.eq_univ_of_forall (fun _ => .inl rfl),probReal_univ,one_mul] at hh
  exact (not_lt.mpr hh) (show 0 < score d 0 by unfold score;positivity)

variable {N : Ω → E d → ℕ} {R : Ω → E d → ℕ → X d}

set_option maxHeartbeats 1200000 in
lemma measLoad (hd : 3 ≤ d) (hm : ∀ e a,MeasurableSet {ω | uses (N ω) (R ω) e a})
    (hn : ∀ ω, near (Q ω) (N ω) (R ω)) (e : E d) :
    Measurable (fun ω => loadE (N ω) (R ω) e) := by
  let f := fun (a : E d) (ω : Ω) => if uses (N ω) (R ω) e a then (1:ℝ) else 0
  have eq : (fun ω => loadE (N ω) (R ω) e) = fun ω => ∑' a,f a ω := by
    funext ω
    have hf := finiteUses hd (hn ω) e
    change (Nat.card (useSet (N ω) (R ω) e) : ℝ) = _
    rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ hf,tsum_eq_sum (s:=hf.toFinset)]
    · have eq' : ∑ a ∈ hf.toFinset,f a ω = ∑ _a ∈ hf.toFinset,(1:ℝ) :=
        Finset.sum_congr rfl (fun a ha => if_pos (hf.mem_toFinset.mp ha))
      rw [eq',Finset.sum_const,nsmul_eq_mul,mul_one]
    · intro a ha
      exact if_neg (fun h => ha (hf.mem_toFinset.mpr h))
  rw [eq]
  apply Measurable.tsum
  intro a
  exact Measurable.ite (hm e a) measurable_const measurable_const

set_option maxHeartbeats 1200000 in
lemma loadBound (hd : 3 ≤ d) (hn : ∀ ω, near (Q ω) (N ω) (R ω)) (ω : Ω) (e : E d) :
    (1+loadE (N ω) (R ω) e)^2 ≤ ∑' j,toll Q e.1 j ω := by
  have hf := finiteUses hd (hn ω) e
  have enoughBound (j : ℕ) (hb : ω ∈ bad Q e.1 j)
      (ha : ∀ a,uses (N ω) (R ω) e a → rho a.1 e.1 ≤ ↑(2*j+15:ℕ)) :
      (1+loadE (N ω) (R ω) e)^2 ≤ ∑' j,toll Q e.1 j ω := by
    refine le_trans ?_ ((sumToll Q e.1 ω).le_tsum j (fun i _ => tollPos _ _ _ _))
    rw [toll,Set.indicator_of_mem hb,score]
    have cnt := countUses e.1 (2*j+15) ha
    push_cast at cnt
    rw [show (2:ℝ)*(2*j+15)+1=4*j+31 by ring] at cnt
    exact pow_le_pow_left₀ (by unfold loadE;positivity) (add_le_add_right cnt 1) _
  by_cases hh : hf.toFinset.Nonempty
  · obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image _ (fun a => rho a.1 e.1) hh
    have he := hf.mem_toFinset.mp ha
    rcases nearUse hd (hn ω) he with hu | ⟨z,hz,w,hw,h1,h2⟩
    · apply enoughBound 0 (Or.inl rfl)
      intro b hb
      exact (hmax b (hf.mem_toFinset.mpr hb)).trans (hu.trans (by norm_num))
    · apply enoughBound _ (inBad hz hw h1)
      intro b hb
      apply (hmax b (hf.mem_toFinset.mpr hb)).trans
      push_cast
      linarith [Nat.lt_floor_add_one (rho w z),tri a.1 z e.1,flip z e.1]
  · apply enoughBound 0 (Or.inl rfl)
    intro a ha
    exact (hh ⟨a,hf.mem_toFinset.mpr ha⟩).elim

set_option maxHeartbeats 1200000 in
lemma probabilistic (hd : 3 ≤ d) :
  ∀ C₀ c₀ γ:ℝ,0 < C₀ → 0 < c₀ → 0 < γ → ∃ C c γ':ℝ,
 0 < C ∧ 0 < c ∧ 0 < γ' ∧
 ∀ (Ω:Type) [MeasurableSpace Ω] (μ:MeasureTheory.Measure Ω)
 [MeasureTheory.IsProbabilityMeasure μ] (B:Ω → Finset (X d))
 (n:Ω → (E d) → ℕ) (r:Ω → (E d) → ℕ → (X d)),
 (∀ F:Finset (X d),MeasurableSet {ω | B ω=F}) →
 (∀ e a:(E d),MeasurableSet {ω | uses (n ω) (r ω) e a}) →
 (∀ z:(X d),∀ h:ℝ,1 ≤ h →
   (μ {ω | z∈B ω ∧ ∃ w∈cluster (B ω) z,h ≤ rho w z}).toReal ≤ C₀*Real.exp (-c₀*h^γ)) →
 (∀ ω,near (B ω) (n ω) (r ω)) →
 (∀ ω e,Set.InjOn (r ω e) (Set.Iic (n ω e))) →
 (∀ ω e,∀ k < n ω e,NN (r ω e k) (r ω e (k+1))) →
 (∀ ω e,r ω e 0=e.1 ∨ ∃ H∈large (B ω),e.1∈H) →
 (∀ ω e,r ω e (n ω e)=tip e ∨ ∃ H∈large (B ω),tip e∈H) →
 (∀ z:(X d),∀ u:ℝ,1 ≤ u →
   (μ {ω | ∃ H∈large (B ω),z∈H ∧ u ≤ diam H}).toReal ≤ C*Real.exp (-c*u^γ')) ∧
 ∀ e:(E d),(∀ ω,Set.Finite {a:(E d) | uses (n ω) (r ω) e a}) ∧
   MeasureTheory.Integrable
     (fun ω => (1+(Nat.card {a:(E d) // uses (n ω) (r ω) e a}:ℝ))^2) μ ∧
   (∫ ω,(1+(Nat.card {a:(E d) // uses (n ω) (r ω) e a}:ℝ))^2 ∂μ) ≤ C := by
  intro C₀ c₀ γ hC hc hg
  let S := ∑' j,mass d C₀ c₀ γ j * score d j
  let K := max 1 (max (bulk d C₀ c₀ γ) S)
  have hK : (1:ℝ) ≤ K := le_max_left _ _
  refine ⟨K,speed c₀ γ,γ,by linarith,speedPos hc γ,hg,?_⟩
  intro Ω _ μ _ B n r hq hm ht hn _ _ _ _
  constructor
  · intro y u hu
    have le : bulk d C₀ c₀ γ ≤ K := (le_max_left _ S).trans (le_max_right _ _)
    exact (tailResult (μ:=μ) (Q:=B) hd hC hc hg ht y u hu).trans
      (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le)
  intro e
  obtain ⟨hint,hle⟩ := tollIntegral (μ:=μ) (Q:=B) hC hc hg ht hq e.1
  let f := fun ω => (1+loadE (n ω) (r ω) e)^2
  have hf : Measurable f := (measurable_const.add (measLoad (Q:=B) (N:=n) (R:=r) hd hm hn e)).pow_const 2
  have hd' (ω) : f ω ≤ ∑' j,toll B e.1 j ω := loadBound hd hn ω e
  have fi : Integrable f μ := hint.mono' hf.aestronglyMeasurable (Eventually.of_forall
    (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f ω from sq_nonneg _)];exact hd' ω))
  exact ⟨fun ω => finiteUses hd (hn ω) e,fi,
    (integral_mono fi hint hd').trans (hle.trans ((le_max_right _ S).trans (le_max_right _ _)))⟩

end Obst
open Obst
set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.TothFilledObstaclesAndDetourCongestion : (by
  classical
  exact (∀ d:ℕ,3 ≤ d →
 let X:=Fin d → ℤ
 let E:=X×Fin d
 let ρ:=fun x y:X => ‖fun i => (x i:ℝ)-(y i:ℝ)‖
 let nn:=fun x y:X => ∑ i,(x i-y i).natAbs=1
 let edgeTip:=fun e:E => Function.update e.1 e.2 (e.1 e.2+1)
 let conn:=fun S:Set X => Relation.ReflTransGen (fun u v:X => u∈S ∧ v∈S ∧ nn u v)
 let comp:=fun (B:Finset X) (z:X) => {w:X | w∈B ∧
   Relation.ReflTransGen (fun u v:X => u∈B ∧ v∈B ∧ ρ u v ≤ 8) z w}
 let D:=fun S:Set X => {y:X | ∃ z∈S,ρ y z ≤ 4}
 let fill:=fun S:Set X => S ∪ {z:X | z∉S ∧ Set.Finite {w:X | w∉S ∧ conn Sᶜ z w}}
 let fam:=fun B:Finset X => {H:Set X | ∃ z∈B,H=fill (D (comp B z))}
 let maximal:=fun B:Finset X => {H∈fam B | ∀ K∈fam B,H⊆K → K⊆H}
 let boundary:=fun H:Set X => {z:X | z∉H ∧ ∃ y∈H,nn z y}
 let diam:=fun H:Set X => sSup {r:ℝ | ∃ u∈H,∃ v∈H,r=ρ u v}
 let uses:=fun (n:E → ℕ) (r:E → ℕ → X) (e a:E) => ∃ k < n a,
   (r a k=e.1 ∧ r a (k+1)=edgeTip e) ∨ (r a k=edgeTip e ∧ r a (k+1)=e.1)
 let routeNear:=fun (B:Finset X) (n:E → ℕ) (r:E → ℕ → X) => ∀ a:E,∀ k ≤ n a,r a k=a.1 ∨ r a k=edgeTip a ∨
     ∃ H∈maximal B,(a.1∈H ∨ edgeTip a∈H) ∧ ∃ z∈H,ρ (r a k) z ≤ 2
 (∃ M:ℕ,∃ C A₀:ℝ,20*d+20 < M ∧ 1 ≤ C ∧ C ≤ A₀ ∧
 ∀ B:Finset X,
 (∀ z∈B,(D (comp B z)).Nonempty ∧ (fill (D (comp B z))).Finite ∧
   (∀ u∈fill (D (comp B z)),∀ v∈fill (D (comp B z)),
      conn (fill (D (comp B z))) u v) ∧
   (∀ u∉fill (D (comp B z)),∀ v∉fill (D (comp B z)),
      conn ((fill (D (comp B z)))ᶜ) u v) ∧
   ∀ u∈fill (D (comp B z)),∀ i:Fin d,
      (∃ v∈D (comp B z),v i ≤ u i) ∧ (∃ v∈D (comp B z),u i ≤ v i)) ∧
 (∀ H∈fam B,∀ K∈fam B,Disjoint H K ∨ H⊆K ∨ K⊆H) ∧
 ∃ (rep:{H // H∈maximal B} → X) (ψ:X → X) (n:E → ℕ) (r:E → ℕ → X),
 (∀ H,rep H∈boundary H.val) ∧
 (∀ y:X,∀ H:{H // H∈maximal B},y∈H.val → ψ y=rep H) ∧
 (∀ y:X,(∀ H∈maximal B,y∉H) → ψ y=y) ∧
 (∀ H∈maximal B,∀ u∈boundary H,∀ v∈boundary H,
   Relation.ReflTransGen (fun s t:X => s∈boundary H ∧ t∈boundary H ∧ ρ s t ≤ 1) u v) ∧
 (∀ e:E,r e 0=ψ e.1 ∧ r e (n e)=ψ (edgeTip e) ∧
   (∀ k ≤ n e,r e k∉B) ∧ (∀ k < n e,nn (r e k) (r e (k+1))) ∧
   Set.InjOn (r e) (Set.Iic (n e))) ∧ routeNear B n r ∧
 (∀ e:E,Set.Finite {a:E | uses n r e a}) ∧
 ∀ (x:X) (A:ℝ),A₀ ≤ A →
 (∀ z:X,ρ z x ≤ 11*A → (B.filter (fun w => ρ w z ≤ M)).card < 2*d) →
 (∀ z∈B,10*A < ρ z x → ∀ w∈comp B z,ρ w z ≤ (1+ρ z x)^((1:ℝ)/(100*d))) →
 (∀ y∉B,ρ y x ≤ A → ∃ l:ℕ,∃ f:ℕ → X,
   f 0=y ∧ f l=ψ y ∧ (l:ℝ) ≤ C ∧
   (∀ k ≤ l,f k∉B ∧ ρ (f k) y ≤ C) ∧ ∀ k < l,nn (f k) (f (k+1))) ∧
 (∀ e:E,ρ e.1 x ≤ 4*A → (Nat.card {a:E // uses n r e a}:ℝ) ≤ C) ∧
 ∀ (e a:E) (y:X),uses n r e a → ρ y x ≤ A →
   (ρ e.1 x ≤ 4*A → 1+ρ e.1 y ≤ C*(1+ρ a.1 y)) ∧
   (4*A < ρ e.1 x → 1+ρ e.1 x ≤ C*(1+ρ a.1 y))) ∧
 ∀ C₀ c₀ γ:ℝ,0 < C₀ → 0 < c₀ → 0 < γ → ∃ C c γ':ℝ,
 0 < C ∧ 0 < c ∧ 0 < γ' ∧
 ∀ (Ω:Type) [MeasurableSpace Ω] (μ:MeasureTheory.Measure Ω)
 [MeasureTheory.IsProbabilityMeasure μ] (B:Ω → Finset X)
 (n:Ω → E → ℕ) (r:Ω → E → ℕ → X),
 (∀ F:Finset X,MeasurableSet {ω | B ω=F}) →
 (∀ e a:E,MeasurableSet {ω | uses (n ω) (r ω) e a}) →
 (∀ z:X,∀ h:ℝ,1 ≤ h →
   (μ {ω | z∈B ω ∧ ∃ w∈comp (B ω) z,h ≤ ρ w z}).toReal ≤ C₀*Real.exp (-c₀*h^γ)) →
 (∀ ω,routeNear (B ω) (n ω) (r ω)) →
 (∀ ω e,Set.InjOn (r ω e) (Set.Iic (n ω e))) →
 (∀ ω e,∀ k < n ω e,nn (r ω e k) (r ω e (k+1))) →
 (∀ ω e,r ω e 0=e.1 ∨ ∃ H∈maximal (B ω),e.1∈H) →
 (∀ ω e,r ω e (n ω e)=edgeTip e ∨ ∃ H∈maximal (B ω),edgeTip e∈H) →
 (∀ z:X,∀ u:ℝ,1 ≤ u →
   (μ {ω | ∃ H∈maximal (B ω),z∈H ∧ u ≤ diam H}).toReal ≤ C*Real.exp (-c*u^γ')) ∧
 ∀ e:E,(∀ ω,Set.Finite {a:E | uses (n ω) (r ω) e a}) ∧
   MeasureTheory.Integrable
     (fun ω => (1+(Nat.card {a:E // uses (n ω) (r ω) e a}:ℝ))^2) μ ∧
   (∫ ω,(1+(Nat.card {a:E // uses (n ω) (r ω) e a}:ℝ))^2 ∂μ) ≤ C)) := by
  classical
  intro d hd
  exact ⟨deterministic hd,probabilistic hd⟩

