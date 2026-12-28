import Mathlib

open Set Filter Topology MeasureTheory
namespace LatticeNash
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
lemma Walk.connect (w:Walk S x y n) (B:Finset (X d)) (h:∀ u∈S,u∉B) :
    Relation.ReflTransGen (fun a b:X d => a∉B ∧ b∉B ∧ NN a b) x y := by
  induction w with
  | stay => exact .refl
  | edge s t e => exact .single ⟨h _ s,h _ t,adNN e⟩
  | append _ _ ih jh => exact ih.trans jh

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

def big (d:ℕ) := (20*d+20)+2*d

set_option maxHeartbeats 1200000 in
lemma reach (hd:3≤d) (B:Finset (X d)) (hc:B.card < 2*d) (x:X d) (hx:x∉B) (y:X d) (hy:y∉B) :
    Relation.ReflTransGen (fun a b:X d => a∉B ∧ b∉B ∧ NN a b) x y ∧
    (rho y x ≤ 20*d+20 → ∃ n:ℕ, ∃ f:ℕ → X d, f 0=x ∧ f n=y ∧
      (∀ k ≤ n,f k∉B ∧ rho (f k) x ≤ big d) ∧ ∀ k < n,NN (f k) (f (k+1))) := by
  have here (R:ℕ) : x∈cube x R := cover (by rw [self];positivity)
  constructor
  · obtain ⟨n,_,w⟩ := route hd B hc x _ (here _) hx (cover (Nat.le_ceil (rho y x))) hy
    exact w.connect _ (fun _ e => e.2)
  · intro h
    obtain ⟨n,_,w⟩ := route hd B hc x (20*d+20) (here _) hx (cover (by push_cast;exact h)) hy
    obtain ⟨f,f0,fn,fv,fe⟩ := w.record
    exact ⟨n,f,f0,fn,fun k hk => ⟨(fv k hk).2,unbox (fv k hk).1⟩,fun k hk => adNN (fe k hk)⟩


noncomputable def en (B:Finset (X d)) (v:X d → ℝ) (p:X d × Fin d) : ℝ :=
  if p.1∉B ∧ step p.1 p.2∉B then (v (step p.1 p.2)-v p.1)^2 else 0
noncomputable def energy (B:Finset (X d)) (v:X d → ℝ) := ∑' p,en B v p
noncomputable def grid (B:Finset (X d)) (v:X d → ℝ) (x:X d) := ∑ i,en B v (x,i)
noncomputable def L (v:X d → ℝ) := ∑' x,|v x|
noncomputable def Q (v:X d → ℝ) := ∑' x,|v x|^2
variable {v : X d → ℝ}

set_option maxHeartbeats 1200000 in
lemma addStep (x y:X d) (i:Fin d) : x+step y i=step (x+y) i := by
  funext j
  by_cases h:j=i
  · subst j;simp [step,add_assoc]
  · simp [step,h]

set_option maxHeartbeats 1200000 in
lemma enPos (B:Finset (X d)) (v:X d → ℝ) (p) : 0 ≤ en B v p := by
  unfold en;split <;> positivity

set_option maxHeartbeats 1200000 in
lemma gridPos (B:Finset (X d)) (v:X d → ℝ) (z) : 0 ≤ grid B v z :=
  Finset.sum_nonneg (fun i _ => enPos B v _)

set_option maxHeartbeats 1200000 in
lemma epos (B:Finset (X d)) (v:X d → ℝ) : 0 ≤ energy B v := tsum_nonneg (enPos B v)

set_option maxHeartbeats 1200000 in
lemma lpos (v:X d → ℝ) : 0 ≤ L v := tsum_nonneg (fun _ => abs_nonneg _)

set_option maxHeartbeats 1200000 in
lemma qpos (v:X d → ℝ) : 0 ≤ Q v := tsum_nonneg (fun _ => sq_nonneg _)

set_option maxHeartbeats 1200000 in
lemma enSum (B:Finset (X d)) (hv:(Function.support v).Finite) : Summable (en B v) := by
  let T := Function.support v ×ˢ (Set.univ : Set (Fin d))
  let F : X d × Fin d → X d × Fin d := fun p => (step p.1 p.2,p.2)
  have inj : Function.Injective F := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    change (step x i,i)=(step y j,j) at h
    obtain ⟨s,rfl⟩ := Prod.mk.inj h
    have r (u:X d) : step u i = u+step 0 i := by rw [addStep,add_zero]
    rw [r x,r y] at s
    rw [add_right_cancel s]
  have ht : T.Finite := hv.prod (Set.finite_univ)
  apply summable_of_hasFiniteSupport
  apply (ht.union (ht.preimage inj.injOn)).subset
  rintro ⟨a,i⟩ h
  by_cases p:v a=0
  · right
    refine ⟨?_,Set.mem_univ _⟩
    change v (step a i) ≠ 0
    intro q
    exact h (by simp [en,p,q])
  · exact Or.inl ⟨p,Set.mem_univ _⟩

set_option maxHeartbeats 1200000 in
lemma gridSum (B:Finset (X d)) (hv:(Function.support v).Finite) : Summable (grid B v) := by
  unfold grid
  simpa only [tsum_fintype] using (enSum B hv).prod

set_option maxHeartbeats 1200000 in
lemma gridEq (B:Finset (X d)) (hv:(Function.support v).Finite) : ∑' x,grid B v x = energy B v := by
  simpa only [tsum_fintype,grid,energy] using (enSum B hv).tsum_prod.symm

set_option maxHeartbeats 1200000 in
lemma abSum (hv:(Function.support v).Finite) : Summable (fun z => |v z|) := by
  apply summable_of_hasFiniteSupport
  exact hv.subset (fun z hz h => hz (by simp only [h,abs_zero]))

set_option maxHeartbeats 1200000 in
lemma sqSum (hv:(Function.support v).Finite) : Summable (fun z => |v z|^2) := by
  apply summable_of_hasFiniteSupport
  exact hv.subset (fun z hz h => hz (by simp [show v z=0 from h]))

noncomputable def tot (m:ℕ) (g:X d → ℝ) (x:X d) := ∑ a∈cube 0 m,g (x+a)
noncomputable def size (d m:ℕ) : ℝ := ((2*m+1:ℕ)^d:ℕ)

set_option maxHeartbeats 1200000 in
lemma totPos (m:ℕ) {g:X d → ℝ} (hg:∀ x,0 ≤ g x) (x) : 0 ≤ tot m g x :=
  Finset.sum_nonneg (fun _ _ => hg _)

set_option maxHeartbeats 1200000 in
lemma inTot {g:X d → ℝ} (hg:∀ x,0 ≤ g x) (h:rho y x ≤ (m:ℝ)) : g y ≤ tot m g x := by
  have e : rho (y-x) 0=rho y x := by simp [rho]
  have a := Finset.single_le_sum (s:=cube (0:X d) m) (f:=fun t => g (x+t))
    (fun _ _ => hg _) (cover (show rho (y-x) 0 ≤ (m:ℝ) by rwa [e]))
  unfold tot
  simpa only [show x+(y-x)=y by abel] using a

set_option maxHeartbeats 1200000 in
lemma totSum (m:ℕ) {g:X d → ℝ} (hg:Summable g) : Summable (tot m g) :=
  summable_sum (s:=cube (0:X d) m) (f:=fun a x => g (x+a))
    (fun a _ => hg.comp_injective (Equiv.addRight a).injective)

set_option maxHeartbeats 1200000 in
lemma totEq (m:ℕ) {g:X d → ℝ} (hg:Summable g) : ∑' x,tot m g x=size d m * ∑' x,g x := by
  unfold tot
  rw [Summable.tsum_finsetSum (f:=fun a x => g (x+a)) (fun a _ =>
    hg.comp_injective (Equiv.addRight a).injective)]
  have e (a:X d) : ∑' x,g (x+a)=∑' x,g x := (Equiv.addRight a).tsum_eq g
  simp only [e,Finset.sum_const,nsmul_eq_mul,cardCube,size]

set_option maxHeartbeats 1200000 in
lemma chain (g:ℕ → ℝ) (n:ℕ) :
    (g n-g 0)^2 ≤ n*∑ k∈Finset.range n,(g (k+1)-g k)^2 := by
  simpa only [Finset.sum_range_sub,Finset.card_range] using
    (sq_sum_le_card_mul_sum_sq (s:=Finset.range n) (f:=fun k => g (k+1)-g k))

set_option maxHeartbeats 1200000 in
lemma enLeG (B:Finset (X d)) (v:X d → ℝ) (x:X d) (i:Fin d) : en B v (x,i) ≤ grid B v x :=
  Finset.single_le_sum (f:=fun j => en B v (x,j)) (fun _ _ => enPos B v _) (Finset.mem_univ i)


set_option maxHeartbeats 1200000 in
lemma edgeLt (B:Finset (X d)) (v:X d → ℝ) (hx:x∉B) (hy:y∉B) (a:Adj x y) :
    (v y-v x)^2 ≤ grid B v x ∨ (v y-v x)^2 ≤ grid B v y := by
  obtain ⟨i,h|h⟩ := a
  · left;subst y;simpa only [en,if_pos (And.intro hx hy)] using enLeG B v x i
  · right;subst x;rw [sub_sq_comm];simpa only [en,if_pos (And.intro hy hx)] using enLeG B v y i

set_option maxHeartbeats 1200000 in
lemma cost (hd:3≤d) (B:Finset (X d)) (v:X d → ℝ) (z:X d)
    (h:(B.filter (fun y => rho y z ≤ big d)).card < 2*d)
    (hx:x∉B) (hy:y∉B) (px:rho x z ≤ 2) (py:rho y z ≤ 2) :
    (v y-v x)^2 ≤ (bound d (20*d+20):ℝ)^2*tot (big d) (grid B v) z := by
  let U := B.filter (fun y => rho y z ≤ big d)
  have l : (2:ℝ) ≤ ((20*d+20:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ 20*d+20 by omega)
  obtain ⟨n,hn,w⟩ := route hd U h z (20*d+20) (cover (px.trans l))
    (fun p => hx (Finset.mem_filter.mp p).1) (cover (py.trans l))
    (fun p => hy (Finset.mem_filter.mp p).1)
  obtain ⟨f,f0,fn,fv,fe⟩ := w.record
  let T := tot (big d) (grid B v) z
  have nn : 0 ≤ T := totPos _ (gridPos _ _) _
  have safe (k) (hk:k ≤ n) : f k ∉ B ∧ grid B v (f k) ≤ T := by
    have r : rho (f k) z ≤ (big d:ℝ) := unbox (fv k hk).1
    exact ⟨fun mem => (fv k hk).2 (Finset.mem_filter.mpr ⟨mem,r⟩),inTot (gridPos _ _) r⟩
  have st (k) (hk:k∈Finset.range n) : (v (f (k+1))-v (f k))^2 ≤ T := by
    have hk := Finset.mem_range.mp hk
    have a := safe k hk.le
    have b := safe (k+1) hk
    exact (edgeLt B v a.1 b.1 (fe k hk)).elim (fun p => p.trans a.2) (fun p => p.trans b.2)
  have est := chain (fun k => v (f k)) n
  rw [fn,f0] at est
  apply est.trans
  have l2 : (n:ℝ) ≤ bound d (20*d+20) := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ) * ∑ _k∈Finset.range n,T :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum st) (by positivity)
    _ = (n:ℝ)^2*T := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) nn

set_option maxHeartbeats 1200000 in
lemma mapOutside (B:Finset (X d)) (x:X d) (A:ℝ) (ha:1≤A)
    (hs:∀ z:X d,rho z x ≤ 11*A → (B.filter (fun y => rho y z ≤ big d)).card < 2*d) :
    ∃ u:X d → X d,(∀ z,rho (u z) z ≤ 1) ∧ (∀ z∉B,u z=z) ∧
      (∀ z,rho z x ≤ A+3 → u z∉B) ∧ (∀ z∈B,rho z x ≤ A+3 → NN z (u z)) := by
  have f (z:X d) : ∃ y,rho y z ≤ 1 ∧ (z∉B → y=z) ∧
      (rho z x ≤ A+3 → y∉B) ∧ (z∈B → rho z x ≤ A+3 → NN z y) := by
    by_cases c:z∈B ∧ rho z x ≤ A+3
    · obtain ⟨y,hy,a,l⟩ := neighbor _ (hs z (by linarith [c.2])) z
      refine ⟨y,l,fun p => (p c.1).elim,fun _ yb => hy (Finset.mem_filter.mpr ⟨yb,?_⟩),
        fun _ _ => adNN a⟩
      exact l.trans (by exact_mod_cast (show 1≤big d by unfold big;omega))
    · exact ⟨z,by rw [self];norm_num,fun _ => rfl,fun p q => c ⟨q,p⟩,fun p q => (c ⟨p,q⟩).elim⟩
  choose u a b c e using f
  exact ⟨u,a,b,c,e⟩

noncomputable def loss (d:ℕ) := (d:ℝ)*(bound d (20*d+20):ℝ)^2*size d (big d)
set_option maxHeartbeats 1200000 in
lemma lossPos (d:ℕ) : 0 ≤ loss d := by unfold loss size;positivity

set_option maxHeartbeats 1200000 in
lemma extend (hd:3≤d) (B:Finset (X d)) (x:X d) (A:ℝ) (ha:1≤A)
    (hs:∀ z:X d,rho z x ≤ 11*A → (B.filter (fun y => rho y z ≤ big d)).card < 2*d)
    (hv:(Function.support v).Finite) (hb:∀ z∈B,v z=0) (h0:∀ z,A<rho z x → v z=0) :
    ∃ w:X d → ℝ,(Function.support w).Finite ∧
      (∀ z∉B,w z=v z) ∧ (∀ z,A+4 < rho z x → w z=0) ∧
      (∀ z∈B,rho z x ≤ A+3 → ∃ y∉B,NN z y ∧ w z=v y) ∧
      Q v ≤ Q w ∧ L w ≤ size d (big d)*L v ∧ energy ∅ w ≤ loss d*energy B v := by
  obtain ⟨u,near,fixed,safe,adj⟩ := mapOutside B x A ha hs
  let w : X d → ℝ := fun z => v (u z)
  have fixw (z) (nz:z∉B) : w z=v z := congrArg v (fixed z nz)
  have zero (z) (h:A+1<rho z x) : w z=0 := by
    apply h0
    linarith [tri z (u z) x,near z,flip z (u z)]
  have hw : (Function.support w).Finite := by
    apply (cube x ⌈A+1⌉₊).finite_toSet.subset
    intro y hy
    exact cover ((le_of_not_gt (fun h => hy (zero y h))).trans (Nat.le_ceil _))
  refine ⟨w,hw,fixw,fun z h => zero z (by linarith),
    fun z hz h => ⟨u z,safe z h,adj z hz h,rfl⟩,?_,?_,?_⟩
  · apply (sqSum hv).tsum_le_tsum _ (sqSum hw)
    intro z
    by_cases p:z∈B
    · rw [hb z p,abs_zero];norm_num;positivity
    · rw [fixw z p]
  · have f (z) : |w z| ≤ tot (big d) (fun y => |v y|) z :=
      inTot (g:=fun y => |v y|) (fun _ => abs_nonneg _) ((near z).trans
        (by exact_mod_cast (show 1≤big d by unfold big;omega)))
    have est := (abSum hw).tsum_le_tsum f (totSum _ (abSum hv))
    rw [totEq _ (abSum hv)] at est
    exact est
  · let c := (bound d (20*d+20):ℝ)^2
    let g := tot (big d) (grid B v)
    have ind (z:X d) (i:Fin d) : en ∅ w (z,i) ≤ c*g z := by
      simp only [en,Finset.notMem_empty, and_self,if_true]
      by_cases h:rho z x ≤ A+2
      · apply cost hd B v z (hs z (by linarith)) (safe z (by linarith))
          (safe (step z i) (by linarith [tri (step z i) z x, oneStep z i]))
        · linarith [near z]
        · linarith [tri (u (step z i)) (step z i) z,near (step z i),oneStep z i]
      · rw [zero z (by linarith),zero (step z i)
          (by linarith [tri z (step z i) x,flip z (step z i),oneStep z i]),sub_zero,zero_pow (by decide : 2≠0)]
        exact mul_nonneg (sq_nonneg _) (totPos _ (gridPos _ _) _)
    have all (z:X d) : grid ∅ w z ≤ ((d:ℝ)*c)*g z := by
      have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ind z i)
      unfold grid
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using h
    have est := (gridSum ∅ hw).tsum_le_tsum all
      ((totSum _ (gridSum B hv)).mul_left ((d:ℝ)*c))
    unfold g at est
    rw [gridEq _ hw,tsum_mul_left,totEq _ (gridSum B hv),gridEq _ hv,← mul_assoc] at est
    exact est


set_option maxHeartbeats 1200000 in
lemma shifted (x:X d) (hv:(Function.support v).Finite) :
    Summable (fun z => grid ∅ v (z+x)) :=
  (gridSum ∅ hv).comp_injective (Equiv.addRight x).injective

set_option maxHeartbeats 1200000 in
lemma shiftEq (x:X d) (hv:(Function.support v).Finite) :
    ∑' z,grid ∅ v (z+x)=energy ∅ v :=
  ((Equiv.addRight x).tsum_eq (grid ∅ v)).trans (gridEq ∅ hv)

set_option maxHeartbeats 1200000 in
lemma shiftCost (z:X d) (v:X d → ℝ) (h:Adj x y) :
    (v (z+y)-v (z+x))^2 ≤ grid ∅ v (z+x)+grid ∅ v (z+y) := by
  have a : Adj (z+x) (z+y) := by
    obtain ⟨i,h|h⟩ := h
    · exact ⟨i,Or.inl (by rw [← addStep,h])⟩
    · exact ⟨i,Or.inr (by rw [← addStep,h])⟩
  rcases edgeLt ∅ v (Finset.notMem_empty _) (Finset.notMem_empty _) a with e|e
  · exact e.trans (le_add_of_nonneg_right (gridPos _ _ _))
  · exact e.trans (le_add_of_nonneg_left (gridPos _ _ _))

noncomputable def cor (v:X d → ℝ) (a:X d) (z:X d) := |v z| * |v (z+a)|

set_option maxHeartbeats 1200000 in
lemma corSum (a:X d) (hv:(Function.support v).Finite) : Summable (cor v a) := by
  apply summable_of_hasFiniteSupport
  exact hv.subset (fun z hz h => hz (by simp [cor,show v z=0 from h]))

set_option maxHeartbeats 1200000 in
lemma compare (hd:3≤d) (hv:(Function.support v).Finite) {a:X d} {R:ℕ} (ha:a∈cube 0 R) :
    Q v ≤ 2*(∑' z,cor v a z)+2*(bound d R:ℝ)^2*energy ∅ v := by
  obtain ⟨n,hn,w⟩ := route hd ∅ (by simp;omega) 0 R
    (x:=0) (cover (by rw [self];positivity)) (Finset.notMem_empty _) ha (Finset.notMem_empty _)
  obtain ⟨f,f0,fn,_,fe⟩ := w.record
  let G (k:ℕ) (z:X d) := grid ∅ v (z+f k)+grid ∅ v (z+f (k+1))
  have gs (k) (_:k∈Finset.range n) : Summable (G k) :=
    (shifted _ hv).add (shifted _ hv)
  have eq (k) (hk:k∈Finset.range n) : ∑' z,G k z=2*energy ∅ v := by
    unfold G
    rw [(shifted _ hv).tsum_add (shifted _ hv),shiftEq _ hv,shiftEq _ hv,two_mul]
  have per (z:X d) : |v z|^2 ≤ 2*cor v a z+n*∑ k∈Finset.range n,G k z := by
    have c := chain (fun k => v (z+f k)) n
    rw [fn,f0,add_zero] at c
    have diff : (v (z+a)-v z)^2 ≤ (n:ℝ)*∑ k∈Finset.range n,G k z :=
      c.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        (fun k hk => shiftCost z v (fe k (Finset.mem_range.mp hk)))) (by positivity))
    unfold cor
    rw [sq_abs,← abs_mul]
    nlinarith [le_abs_self (v z*v (z+a)),sq_nonneg (v (z+a))]
  have h := (sqSum hv).tsum_le_tsum per (((corSum a hv).mul_left 2).add
    ((summable_sum gs).mul_left (n:ℝ)))
  rw [((corSum a hv).mul_left 2).tsum_add ((summable_sum gs).mul_left (n:ℝ)),
    tsum_mul_left,tsum_mul_left,Summable.tsum_finsetSum gs,Finset.sum_congr rfl eq,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  apply h.trans
  apply add_le_add_right
  rw [show (n:ℝ)*(n*(2*energy ∅ v))=2*(n:ℝ)^2*energy ∅ v by ring]
  have := epos ∅ v
  gcongr

set_option maxHeartbeats 1200000 in
lemma corBound (s:Finset (X d)) (hv:(Function.support v).Finite) :
    ∑ a∈s,∑' z,cor v a z ≤ L v^2 := by
  have cs (a) (_:a∈s) : Summable (cor v a) := corSum a hv
  rw [← Summable.tsum_finsetSum cs]
  have aux (z:X d) : ∑ a∈s,cor v a z ≤ |v z| * L v := by
    unfold cor
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have sa : Summable (fun a => |v (z+a)|) :=
      (abSum hv).comp_injective (Equiv.addLeft z).injective
    exact (sa.sum_le_tsum s (fun _ _ => abs_nonneg _)).trans_eq
      ((Equiv.addLeft z).tsum_eq (fun t => |v t|))
  have h := (summable_sum cs).tsum_le_tsum aux ((abSum hv).mul_right (L v))
  rw [tsum_mul_right] at h
  rw [sq]
  exact h

set_option maxHeartbeats 1200000 in
lemma qLe (hv:(Function.support v).Finite) : Q v ≤ L v^2 := by
  have h := (sqSum hv).tsum_le_tsum (fun z =>
    show |v z|^2 ≤ |v z| * L v from (sq _).trans_le
      (mul_le_mul_of_nonneg_left ((abSum hv).le_tsum z (fun _ _ => abs_nonneg _)) (abs_nonneg _)))
    ((abSum hv).mul_right (L v))
  rw [tsum_mul_right] at h
  rw [sq]
  exact h

set_option maxHeartbeats 1200000 in
lemma average (hd:3≤d) (hv:(Function.support v).Finite) (R:ℕ) :
    size d R * Q v ≤ 2*L v^2+size d R*(2*(bound d R:ℝ)^2*energy ∅ v) := by
  have a := Finset.sum_le_sum (s:=cube (0:X d) R) (fun _ ha => compare hd hv ha)
  rw [Finset.sum_const,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,cardCube] at a
  exact a.trans (add_le_add (mul_le_mul_of_nonneg_left (corBound _ hv) (by norm_num)) le_rfl)


set_option maxHeartbeats 1200000 in
lemma bd (d R:ℕ) (h:1≤R) : bound d R ≤ bound d 1 * R := by
  have a (r:ℕ) : bound d r=4*(1+2*d)*(r+2*d) := by unfold bound reachLen;ring
  rw [a,a,mul_assoc (4*(1+2*d))]
  exact Nat.mul_le_mul_left _ (by nlinarith)

noncomputable def K (d:ℕ) : ℝ := 16*(bound d 1:ℝ)^2*4^((2:ℝ)/d)

set_option maxHeartbeats 1200000 in
lemma uniform (hd:3≤d) (hv:(Function.support v).Finite) :
    Q v ^ ((1:ℝ)+2/(d:ℝ)) ≤ K d*energy ∅ v*L v^((4:ℝ)/d) := by
  have d0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have L0 := lpos v
  have E0 := epos ∅ v
  obtain h|h := (qpos v).eq_or_lt
  · rw [← h,Real.zero_rpow (by positivity)]
    unfold K;positivity
  let t := (4*L v^2/Q v)^((1:ℝ)/d)
  have t1 : 1 ≤ t := Real.one_le_rpow ((le_div_iff₀ h).mpr (by nlinarith [qLe hv])) (by positivity)
  have t0 : 0 ≤ t := by linarith
  have td : t^d=4*L v^2/Q v := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ d0.ne',Real.rpow_one]
  let R := ⌈t⌉₊
  have tr : t ≤ (R:ℝ) := Nat.le_ceil _
  have rt : (R:ℝ) ≤ 2*t := by have a : (R:ℝ)<t+1 := Nat.ceil_lt_add_one t0;linarith
  have ht : 1≤R := by exact_mod_cast t1.trans tr
  have bigN : 4*L v^2 ≤ size d R * Q v := by
    apply (div_le_iff₀ h).mp
    rw [← td]
    unfold size
    push_cast
    gcongr
    linarith
  have nn : 0 < size d R := by unfold size;positivity
  have r : Q v ≤ 4*(bound d R:ℝ)^2*energy ∅ v := by
    apply le_of_mul_le_mul_left _ nn
    linarith only [average hd hv R,bigN]
  have b : (bound d R:ℝ) ≤ (bound d 1:ℝ)*(2*t) :=
    (show (bound d R:ℝ) ≤ (bound d 1:ℝ)*R by exact_mod_cast bd d R ht).trans
      (mul_le_mul_of_nonneg_left rt (by positivity))
  have e : Q v ≤ 16*(bound d 1:ℝ)^2*energy ∅ v*t^2 := by
    apply r.trans
    rw [show 16*(bound d 1:ℝ)^2*energy ∅ v*t^2=
      4*((bound d 1:ℝ)*(2*t))^2*energy ∅ v by ring]
    gcongr
  have f : t^2*Q v^((2:ℝ)/d)=4^((2:ℝ)/d)*L v^((4:ℝ)/d) := by
    have y : 0 < Q v^((2:ℝ)/d) := by positivity
    have p : t^2 = (4*L v^2/Q v)^((2:ℝ)/d) := by
      unfold t
      rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/d*(↑(2:ℕ))=2/d by push_cast;ring]
    rw [p,Real.div_rpow (by positivity) h.le,div_mul_cancel₀ _ y.ne',
      Real.mul_rpow (by norm_num : (0:ℝ)≤4) (sq_nonneg _),← Real.rpow_natCast_mul L0]
    congr 2
    push_cast;ring
  rw [Real.rpow_add h,Real.rpow_one]
  apply (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ Q v^((2:ℝ)/d))).trans
  rw [mul_assoc _ (t^2),f]
  unfold K
  exact le_of_eq (by ring)

end LatticeNash
open LatticeNash
set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.TothPuncturedLatticeNashExtension : (by
  classical
  exact (∀ d:ℕ,3 ≤ d → ∃ M:ℕ,∃ A₀ C:ℝ,
 20*d+20 < M ∧ 1 ≤ A₀ ∧ 0 < C ∧
 let X:=Fin d → ℤ
 let ρ:=fun x y:X => ‖fun i => (x i:ℝ)-(y i:ℝ)‖
 let nn:=fun x y:X => ∑ i,(x i-y i).natAbs=1
 let step:=fun (x:X) (i:Fin d) => Function.update x i (x i+1)
 let E:=fun (B:Finset X) (v:X → ℝ) => ∑' e:X×Fin d,
   if e.1∉B ∧ step e.1 e.2∉B then (v (step e.1 e.2)-v e.1)^2 else 0
 (∀ B:Finset X,B.card < 2*d → ∀ x∉B,∀ y∉B,
   Relation.ReflTransGen (fun a b:X => a∉B ∧ b∉B ∧ nn a b) x y ∧
   (ρ y x ≤ 20*d+20 → ∃ n:ℕ,∃ f:ℕ → X,
      f 0=x ∧ f n=y ∧ (∀ k ≤ n,f k∉B ∧ ρ (f k) x ≤ M) ∧
      ∀ k < n,nn (f k) (f (k+1)))) ∧
 ∀ (B:Finset X) (x:X) (A:ℝ) (v:X → ℝ),A₀ ≤ A →
 (∀ z:X,ρ z x ≤ 11*A → (B.filter (fun y => ρ y z ≤ M)).card < 2*d) →
 (Function.support v).Finite → (∀ z∈B,v z=0) → (∀ z:X,A < ρ z x → v z=0) →
 (∃ w:X → ℝ,(Function.support w).Finite ∧
   (∀ z∉B,w z=v z) ∧ (∀ z:X,A+4 < ρ z x → w z=0) ∧
   (∀ z∈B,ρ z x ≤ A+3 → ∃ y∉B,nn z y ∧ w z=v y) ∧
   (∑' z:X,|v z|^2) ≤ ∑' z:X,|w z|^2 ∧
   (∑' z:X,|w z|) ≤ C*(∑' z:X,|v z|) ∧ E ∅ w ≤ C*E B v) ∧
 (∑' z:X,|v z|^2)^((1:ℝ)+2/(d:ℝ)) ≤ C*E B v*(∑' z:X,|v z|)^((4:ℝ)/(d:ℝ)))) := by
  classical
  intro d hd
  let U := size d (big d)
  let V := K d*loss d*U^((4:ℝ)/d)
  let C := max 1 (max U (max (loss d) V))
  have c1 : 1 ≤ C := le_max_left _ _
  have c2 : U ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have c3 : max (loss d) V ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have su : 0 ≤ U := by unfold U size;positivity
  have sk : 0 ≤ K d := by unfold K;positivity
  refine ⟨big d,1,C,by unfold big;omega,le_rfl,by linarith,?_⟩
  intro X ρ nn advance E
  refine ⟨reach hd,?_⟩
  intro B x A v ha hs hv hb h0
  obtain ⟨w,hw,hw1,hw2,hw3,q,l,e⟩ := extend hd B x A ha hs hv hb h0
  have ev := epos B v
  have ew := epos ∅ w
  have lv := lpos v
  have lw := lpos w
  refine ⟨⟨w,hw,hw1,hw2,hw3,q,l.trans (mul_le_mul_of_nonneg_right c2 lv),
    e.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans c3) ev)⟩,?_⟩
  apply (Real.rpow_le_rpow (qpos v) q (by positivity : 0 ≤ (1:ℝ)+2/d)).trans
  apply (uniform hd hw).trans
  calc
    _ ≤ K d * (loss d*energy B v) * (U*L v)^((4:ℝ)/d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left e sk)
        (Real.rpow_le_rpow lw l (by positivity)) (by positivity) (mul_nonneg sk (mul_nonneg (lossPos d) ev))
    _ = V * energy B v * L v^((4:ℝ)/d) := by rw [Real.mul_rpow su lv];unfold V;ring
    _ ≤ C * energy B v * L v^((4:ℝ)/d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans c3) ev) (by positivity)
