import Conjectures.LanglandsBridges.CasimirResidueInsertionDecomposition.Flags
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/- Kernel -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
variable {B : Coeff n E W} {R : Part n} {s : Finset (Fin n)}
set_option maxHeartbeats 1500000 in
theorem range_cas (h : Data B) {i j : Fin n} (hi : i∈s) (hj : j∈s) :
    LinearMap.range (B i j) ≤ LinearMap.range (cas B s) := by
  rintro _ ⟨x,rfl⟩
  have hx : x∈LinearMap.ker (cas B s) ⊔ LinearMap.range (cas B s) := by
    rw [(h.split s).1.sup_eq_top];exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,((h.split s).2 a).mp ha i hi j hj,zero_add]
  exact commute_range (by rw [←omega_top h];exact (omega_pair h trivial (iff_of_true hi hj)).symm) hb
set_option maxHeartbeats 1500000 in
noncomputable def post (c : Module.End E W) : Module.End E (T n r W) where
  toFun x f := c (x f)
  map_add' x y := by funext f;exact map_add c _ _
  map_smul' a x := by funext f;exact map_smul c _ _
set_option maxHeartbeats 1500000 in
theorem post_eval (c : Module.End E W) (x : T n r W) (f : Word n r) : post c x f=c (x f) := rfl
set_option maxHeartbeats 1500000 in
theorem finite_split [FiniteDimensional E W] (h : Data B) (s : Finset (Fin n))
    (M : Submodule E (T n r W)) (hm : ∀ x∈M,post (cas B s) x∈M) {x} (hx : x∈M) :
    ∃ a∈M, ∃ b∈M, post (cas B s) a=0 ∧ a+post (cas B s) b=x := by
  let c : Module.End E M := (post (cas B s)).restrict hm
  have hdis : Disjoint (LinearMap.ker c) (LinearMap.range c) := by
    apply Submodule.disjoint_def.mpr
    rintro _ hk ⟨y,rfl⟩
    apply Subtype.ext;funext f
    exact Submodule.disjoint_def.mp (h.split s).1.disjoint _
      (LinearMap.mem_ker.mpr (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hk)) f))
      ⟨(y.val f),rfl⟩
  have htop : LinearMap.ker c ⊔ LinearMap.range c=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hl := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker c) (LinearMap.range c)
    rw [hdis.eq_bot,Submodule.finrank_eq_zero.mpr rfl,Nat.add_zero,add_comm,
      LinearMap.finrank_range_add_finrank_ker] at hl
    exact hl
  have hmem : (⟨x,hx⟩:M)∈LinearMap.ker c ⊔ LinearMap.range c := by
    rw [htop];exact Submodule.mem_top
  obtain ⟨a,ha,_,⟨b,rfl⟩,he⟩ := Submodule.mem_sup.mp hmem
  exact ⟨a,a.property,b,b.property,congrArg Subtype.val (LinearMap.mem_ker.mp ha),
    congrArg Subtype.val he⟩
end LiuCas
end

/- Cut -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
variable {B : Coeff n E W} {R : Part n}
set_option maxHeartbeats 1500000 in
theorem adm_support {x : T n r W} (hx : x∈adm B R r) {f : Word n r} (hf : x f≠0) :
    conn f r≤R ∧ rk (conn f r)=r := by
  obtain ⟨⟨y,hy,rfl⟩,hr⟩ := hx;clear hr
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l,w,hl,rfl⟩ := hy
    rw [read_term,term] at hf
    have hm : mon E l f≠0 := by intro he;rw [he,zero_smul] at hf;contradiction
    exact ⟨by rw [mon_part hm];exact (inside_part l).mp hl,mon_rk hm _ le_rfl⟩
  | zero => simp at hf
  | add x y _ _ hx hy =>
    by_cases h : read E x f=0
    · rw [map_add,Pi.add_apply,h,zero_add] at hf;exact hy hf
    exact hx h
  | smul a x _ hx =>
    apply hx;intro he;apply hf;rw [map_smul,Pi.smul_apply,he,smul_zero]
set_option maxHeartbeats 1500000 in
theorem adm_zero {x : T n r W} (hx : x∈adm B R r) (ht : rk R<r) : x=0 := by
  funext f;by_contra h
  obtain ⟨hl,he⟩ := adm_support hx (f:=f) h
  have hm : rk (conn f r)≤rk R := Finset.card_le_card (active_mono hl)
  omega
set_option maxHeartbeats 1500000 in
noncomputable def cut (E : Type) [Field E] [Module E W] (S : Part n) : Module.End E (T n r W) where
  toFun x f := if conn f r=S then x f else 0
  map_add' x y := by funext f;simp only [Pi.add_apply];split <;> simp
  map_smul' a x := by funext f;simp only [Pi.smul_apply,RingHom.id_apply];split <;> simp
set_option maxHeartbeats 1500000 in
theorem cut_eval (S : Part n) (x : T n r W) (f : Word n r) :
    cut E S x f=if conn f r=S then x f else 0 := rfl
set_option maxHeartbeats 1500000 in
theorem cut_term (S : Part n) (l : Word n r) (w : W) :
    cut E S (term E l w)=if conn l r=S then term E l w else 0 := by
  funext f;rw [cut_eval,ite_apply,Pi.zero_apply]
  by_cases e : mon E l f=0
  · simp [term,e]
  rw [mon_part e]
set_option maxHeartbeats 1500000 in
theorem cut_adm (S : Part n) {x : T n r W} (hx : x∈adm B R r) :
    cut E S x∈adm B S r := by
  constructor
  · have ho := (adm_K hx).1
    clear hx
    induction ho using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l,w,he⟩ := hx
      rw [funext he,cut_term];split
      · next e => exact ⟨_,internal_term E ((inside_part l).mpr e.le) w,read_term _ _⟩
      exact Submodule.zero_mem _
    | zero => rw [map_zero];exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul];exact Submodule.smul_mem _ _ hx
  · intro f i hi;rw [cut_eval];split
    · exact hx.2 f i hi
    exact Submodule.zero_mem _
set_option maxHeartbeats 1500000 in
theorem cut_sum (E : Type) [Field E] [Module E W] (x : T n r W) :
    (∑ S∈Finset.univ.image (fun f : Word n r => conn f r),cut E S x)=x := by
  funext f;rw [Finset.sum_apply]
  simp [cut_eval,Finset.mem_image_of_mem _ (Finset.mem_univ f)]
end LiuCas
end

/- Top -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [CharZero E] [AddCommGroup W] [Module E W]
variable {B : Coeff n E W} {R : Part n} {s : Finset (Fin n)}
variable {a : Equiv.Perm (Fin n)}
set_option maxHeartbeats 2000000 in
theorem top_cas (h : Data B) (hn : 1≤n) (hs : ∀ i∈s,∀ j∈s,R i j)
    (ht : ∀ i j,R i j → (i∈s ↔ j∈s)) (hr : rk R=r+1)
    (ih : adm B R r≤gens B R a r) {x : T n (r+1) W} (hx : x∈adm B R (r+1)) :
    post (cas B s) x∈gens B R a (r+1) := by
  have hz := adm_zero (omega_adm h hn hs ht hx) (by omega)
  have he : post (cas B s) x=raiseT (omegaOp B s) (delT E x) := by
    funext f;rw [post_eval,←anti h hn s (adm_K hx).1,hz,map_zero,Pi.zero_apply,zero_add]
  rw [he];exact gens_stable h hn hs ht (ih (del_adm hn hx))
set_option maxHeartbeats 2000000 in
def supported (B : Coeff n E W) (R : Part n) (u : Finset (Word n r)) : Submodule E (T n r W) :=
  { carrier := {x | x∈adm B R r ∧ ∀ f,f∉u → x f=0},
    zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => rfl⟩, add_mem' := fun ⟨h,a⟩ ⟨k,b⟩ => ⟨Submodule.add_mem _ h k,fun f hf => by
      rw [Pi.add_apply,a f hf,b f hf,zero_add]⟩,
    smul_mem' := fun c _ ⟨h,a⟩ => ⟨Submodule.smul_mem _ c h,fun f hf => by
      rw [Pi.smul_apply,a f hf,smul_zero]⟩ }
set_option maxHeartbeats 2000000 in
theorem top_gen [FiniteDimensional E W] (h : Data B) (hn : 1≤n)
    (hr : rk R=r+1) (ih : adm B R r≤gens B R a r) :
    adm B R (r+1)≤gens B R a (r+1) := by
  suffices ∀ u : Finset (Word n (r+1)), supported B R u≤gens B R a (r+1) by
    intro x hx; exact this Finset.univ ⟨hx,fun f hf => False.elim (hf (Finset.mem_univ f))⟩
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro x hx
    have he : x=0 := funext fun f => hx.2 f (by simp)
    rw [he];exact Submodule.zero_mem _
  | insert f u hf hu =>
    let s := block R (f 0).1
    have hs : ∀ i∈s,∀ j∈s,R i j := fun _ hi _ hj => R.trans (mem_block.mp hi) (R.symm (mem_block.mp hj))
    have ht : ∀ i j,R i j → (i∈s ↔ j∈s) := by
      intro i j hij;unfold s;rw [mem_block,mem_block]
      exact ⟨R.trans (R.symm hij),R.trans hij⟩
    have hm : ∀ x∈supported B R (insert f u),post (cas B s) x∈supported B R (insert f u) := by
      intro x hx
      refine ⟨gens_adm R h hn (top_cas h hn hs ht hr ih hx.1),?_⟩
      intro g hg;rw [post_eval,hx.2 g hg,map_zero]
    intro x hx
    obtain ⟨a,ha,b,hb,hk,rfl⟩ := finite_split h s _ hm hx
    apply Submodule.add_mem _ _ (top_cas h hn hs ht hr ih hb.1)
    apply hu
    refine ⟨ha.1,?_⟩
    intro g hg
    by_cases he : g=f
    · subst g
      by_contra hne
      have hl := (adm_support ha.1 hne).1
      have hi : (f 0).1∈s := mem_block.mpr (R.refl _)
      have hj : (f 0).2∈s := mem_block.mpr (R.symm (conn_le.mp hl 0 (by simp)))
      exact hne (Submodule.disjoint_def.mp (h.split s).1.disjoint _
        (LinearMap.mem_ker.mpr (congrFun hk f)) (range_cas h hi hj (ha.1.2 f 0 rfl)))
    exact ha.2 g (by simp [he,hg])
end LiuCas
end

/- Order -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {S R : Part n} {i j : Fin n}
set_option maxHeartbeats 1800000 in
theorem block_eq (h : S i j) : block S i=block S j := by
  ext k;rw [mem_block,mem_block];exact ⟨fun hk => S.trans hk h,fun hk => S.trans hk (S.symm h)⟩
set_option maxHeartbeats 1800000 in
noncomputable def key (S : Part n) (i : Fin n) :=
  (n-(block S i).card)*n+(least S i).val
set_option maxHeartbeats 1800000 in
theorem key_eq (h : S i j) : key S i=key S j := by
  unfold key;rw [block_eq h,least_eq h]
set_option maxHeartbeats 1800000 in
theorem key_card (h : key S i≤key S j) : (block S j).card≤(block S i).card := by
  by_contra! he
  have hb : (block S j).card≤n := by simpa using Finset.card_le_univ (block S j)
  have hl := Nat.mul_le_mul_right n (show n-(block S j).card+1≤n-(block S i).card by omega)
  rw [Nat.add_mul,one_mul] at hl
  unfold key at h;omega
set_option maxHeartbeats 1800000 in
theorem key_rel (h : key S i=key S j) : S i j := by
  have e := le_antisymm (key_card h.ge) (key_card h.le)
  unfold key at h;rw [e] at h
  have hl : least S i=least S j := Fin.ext (Nat.add_left_cancel h)
  exact S.trans (S.symm (least_rel _ _)) (hl.symm ▸ least_rel S j)
set_option maxHeartbeats 1800000 in
def Ordered (R S : Part n) (g : Equiv.Perm (Fin n)) :=
  ∀ i j, i<j → R (g i) (g j) → key S (g i)≤key S (g j)
set_option maxHeartbeats 1800000 in
theorem ordered_change {a g : Equiv.Perm (Fin n)} (hl : S≤R)
    (ha : Ordered R S a) (hg : slots S a g) : Ordered R S g := by
  intro i j hij he;rw [key_eq (hg i),key_eq (hg j)]
  exact ha _ _ hij (R.trans (R.symm (hl (hg i))) (R.trans he (hl (hg j))))
set_option maxHeartbeats 1800000 in
theorem ordered_exists (R S : Part n) (a : Equiv.Perm (Fin n)) :
    ∃ b,slots R a b ∧ Ordered R S b := by
  let u := Finset.univ.filter (slots R a)
  let w (b : Equiv.Perm (Fin n)) (i : Fin n) := i.val*key S (b i)
  have ha : a∈u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => R.refl _⟩
  obtain ⟨b,hb,hm⟩ := Finset.exists_max_image u (fun b => ∑ i,w b i) ⟨_,ha⟩
  have hs := (Finset.mem_filter.mp hb).2
  refine ⟨b,hs,?_⟩
  intro i j hij he
  by_contra! h
  let c := (Equiv.swap i j).trans b
  have hc : c∈u := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro k
    by_cases hi : k=i
    · subst k;simpa [c] using R.trans (R.symm he) (hs i)
    by_cases hj : k=j
    · subst k;simpa [c] using R.trans he (hs j)
    simpa [c,Equiv.swap_apply_of_ne_of_ne hi hj] using hs k
  have hw := hm c hc
  have hi : i∈(Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hj : j∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.ne.symm,Finset.mem_univ _⟩
  have hr : ∑ k∈(Finset.univ.erase i).erase j,w c k = ∑ k∈(Finset.univ.erase i).erase j,w b k := by
    apply Finset.sum_congr rfl;intro k hk
    obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hk
    simp [w,c,Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp h2).1 h1]
  rw [← Finset.add_sum_erase _ (w c) hi,← Finset.add_sum_erase _ (w c) hj,
    ← Finset.add_sum_erase _ (w b) hi,← Finset.add_sum_erase _ (w b) hj,hr] at hw
  simp [w,c] at hw
  have e := Nat.mul_pos (Nat.sub_pos_of_lt (show i.val<j.val from hij)) (Nat.sub_pos_of_lt h)
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub] at e;omega
end LiuCas
end

/- Score -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {S R U : Part n} {i j : Fin n}
set_option maxHeartbeats 1500000 in
noncomputable def score (S : Part n) := ∑ i : Fin n,(n+1)^(block S i).card
set_option maxHeartbeats 1500000 in
theorem score_bound (S : Part n) : score S≤n*(n+1)^n := by
  calc
    _ ≤ ∑ _ : Fin n,(n+1)^n := Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right
      (Nat.succ_pos _) (by simpa using Finset.card_le_univ (block S i))
    _ = _ := by simp
set_option maxHeartbeats 1500000 in
theorem score_lt (he : ∀ j,key S j<key S i → block S j=block U j)
    (hi : block S i ⊂ block U i) : score S<score U := by
  let s := Finset.univ.filter fun j => key S i≤key S j
  have hmem : i∈s := by simp [s]
  let f (P : Part n) (j : Fin n) := (n+1)^(block P j).card
  have hout : ∑ j∈Finset.univ \ s, f S j=∑ j∈Finset.univ \ s,f U j := by
    apply Finset.sum_congr rfl;intro j hj
    have hlt : key S j<key S i := by simpa [s] using hj
    unfold f;rw [he j hlt]
  unfold score
  change ∑ j,f S j<∑ j,f U j
  rw [← Finset.sum_sdiff (Finset.subset_univ s),← Finset.sum_sdiff (Finset.subset_univ s) (f:=f U),hout]
  apply Nat.add_lt_add_left
  calc
    _ ≤ ∑ _∈s, f S i := Finset.sum_le_sum fun j hj =>
      Nat.pow_le_pow_right (Nat.succ_pos _) (key_card (Finset.mem_filter.mp hj).2)
    _ = s.card*f S i := by simp
    _ < (n+1)*f S i := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le (by
      simpa using Finset.card_le_univ s)) (by unfold f;positivity)
    _ = (n+1)^((block S i).card+1) := by unfold f;rw [pow_succ']
    _ ≤ f U i := Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.card_lt_card hi)
    _ ≤ _ := Finset.single_le_sum (f:=f U) (fun _ _ => Nat.zero_le _) hmem
set_option maxHeartbeats 1500000 in
theorem score_rise (h : ¬U≤S)
    (ha : ∀ i, (∀ k l, U k l → ¬S k l → key S i≤key S k) → block S i⊆block U i) :
    score S<score U := by
  let t := Finset.univ.filter fun i => ∃ j,U i j ∧ ¬S i j
  have ht : t.Nonempty := by
    by_contra e;apply h;intro i j hij;by_contra hn
    exact e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hij,hn⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image t (key S) ht
  have hm' : ∀ k l,U k l → ¬S k l → key S i≤key S k :=
    fun k l h1 h2 => hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,h1,h2⟩)
  obtain ⟨j,hj,hne⟩ := (Finset.mem_filter.mp hi).2
  apply score_lt (i:=i)
  · intro k hk
    apply Finset.Subset.antisymm (ha k fun x y e f => hk.le.trans (hm' x y e f))
    intro l hl;apply mem_block.mpr;apply S.symm;by_contra he
    exact hk.not_ge (hm' k l (U.symm (mem_block.mp hl)) he)
  exact ⟨ha i hm',fun e => hne (S.symm (mem_block.mp (e (mem_block.mpr (U.symm hj)))))⟩
end LiuCas
end

/- Forest -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {S R U : Part n} {g : Equiv.Perm (Fin n)} {p z : Fin r → Fin n}
set_option maxHeartbeats 1700000 in
theorem rank_pull_le (S : Part n) (g : Equiv.Perm (Fin n)) : rk (pull g S)≤rk S := by
  let f (i : Fin n) := least (pull g S) (g.symm i)
  have hle : (Finset.univ \ active S).card ≤ (Finset.univ \ active (pull g S)).card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun i _ => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,least_free _ _⟩
    intro i hi j hj he
    have hm (k : Fin n) : S (g (f k)) k := by
      have e : S (g (f k)) (g (g.symm k)) := least_rel (pull g S) _
      simpa using e
    have he' : f i=f j := he
    have hk := hm i;rw [he'] at hk
    rw [←free_least (Finset.mem_sdiff.mp hi).2,←free_least (Finset.mem_sdiff.mp hj).2]
    exact least_eq (S.trans (S.symm hk) (hm j))
  simp only [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at hle
  have hb : (active (pull g S)).card≤n := by simpa using Finset.card_le_univ (active (pull g S))
  unfold rk;omega
set_option maxHeartbeats 1700000 in
def fullChoice (S : Part n) (g : Equiv.Perm (Fin n)) (p : Fin r → Fin n) :=
  ∀ i,i∈Set.range p ↔ ∃ j,j < i ∧ S (g j) (g i)
set_option maxHeartbeats 1700000 in
theorem full_of_choice (hr : rk S=r) (hp : StrictAnti p)
    (hz : ∀ i,z i<p i ∧ S (g (z i)) (g (p i))) : fullChoice S g p := by
  have he : Finset.univ.image p=active (pull g S) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi;obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
      exact mem_active.mpr ⟨z t,hz t⟩
    rw [Finset.card_image_of_injective _ hp.injective,Finset.card_univ,Fintype.card_fin,←hr]
    exact rank_pull_le _ _
  intro i;rw [←show i∈Finset.univ.image p ↔ i∈Set.range p by simp [Set.mem_range],he]
  exact mem_active
set_option maxHeartbeats 1700000 in
theorem climb (hz : ∀ t,z t<p t) (hp : fullChoice S g p)
    (hh : ∀ t,U (g (z t)) (g (p t)))
    (i : Fin n) (hl : ∀ t,S (g (p t)) i → S (g (z t)) (g (p t))) :
    block S i⊆block U i := by
  let P := pull g S
  have hm (j : Fin n) (hj : S (g j) i) : U (g (least P j)) (g j) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases he : j∈active P
      · obtain ⟨t,rfl⟩ := (hp j).mpr (mem_active.mp he)
        have hs := hl t hj
        have hlt := hz t
        rw [←least_eq (P:=P) (i:=z t) (j:=p t) hs]
        exact U.trans (ih _ hlt (S.trans hs hj)) (hh t)
      rw [free_least he]
  intro k hk
  have e : P (g.symm k) (g.symm i) := by
    change S (g (g.symm k)) (g (g.symm i));simpa using mem_block.mp hk
  have h1 := hm (g.symm k) (by simpa using mem_block.mp hk)
  have h2 := hm (g.symm i) (by simp)
  rw [least_eq e,Equiv.apply_symm_apply] at h1
  rw [Equiv.apply_symm_apply] at h2
  exact mem_block.mpr (U.trans (U.symm h1) h2)
end LiuCas
end

/- Tri -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {S R U : Part n} {g : Equiv.Perm (Fin n)} {p z : Fin r → Fin n}
variable {E W : Type} [Field E] [AddCommGroup W] [Module E W] {B : Coeff n E W}
set_option maxHeartbeats 1700000 in
theorem triangular (hp : fullChoice S g p) (hg : Ordered R S g)
    (hz : ∀ i,z i<p i ∧ R (g (z i)) (g (p i)))
    (hh : ∀ t,U (g (z t)) (g (p t))) (he : score U≤score S) : U≤S := by
  by_contra hn;apply he.not_gt;apply score_rise hn
  intro i hi
  apply climb (fun t => (hz t).1) hp hh i
  intro t ht;by_contra hne
  have h1 := hi _ _ (hh t) hne
  have h2 := hg _ _ (hz t).1 (hz t).2
  rw [← key_eq ht] at h1
  exact hne (key_rel (le_antisymm h2 h1))
set_option maxHeartbeats 1700000 in
theorem triangular_gen (B : Coeff n E W) (w : W) (hl : S≤R)
    (hp : fullChoice S g p) (hg : Ordered R S g)
    {f : Word n r} (he : score (conn f r)≤score S) : gen B R.r g p w f=gen B S.r g p w f := by
  apply Finset.sum_congr rfl;intro z _
  by_cases hz : ∀ i,z i<p i ∧ R (g (z i)) (g (p i))
  · rw [if_pos hz]
    by_cases hm : mon E (letters g p z) f=0
    · split
      · rfl
      change mon E (letters g p z) f • _=_
      rw [hm,zero_smul]
    have hh : ∀ t,conn f r (g (z t)) (g (p t)) := by
      intro t;rw [mon_part hm];exact conn_le.mp le_rfl t t.isLt
    rw [if_pos (show ∀ i,z i<p i ∧ S (g (z i)) (g (p i)) from
      fun i => ⟨(hz i).1,triangular hp hg hz hh he (hh i)⟩)]
  rw [if_neg hz,if_neg (fun h => hz fun i => ⟨(h i).1,hl (h i).2⟩)]
set_option maxHeartbeats 1700000 in
theorem gen_full (B : Coeff n E W) (w : W) (hr : rk S=r) (hp : StrictAnti p)
    (hne : gen B S.r g p w≠0) : fullChoice S g p := by
  by_contra e;apply hne;funext f
  apply Finset.sum_eq_zero;intro z _
  exact if_neg fun hz => e (full_of_choice (g:=g) (z:=z) hr hp hz)
set_option maxHeartbeats 1700000 in
theorem cut_reduce {a : Equiv.Perm (Fin n)} (q : Part n → Prop)
    (ih : ∀ U : Part n,U≤R → rk U=r → q U → adm B U r≤gens B R a r)
    {x : T n r W} (hx : x∈adm B R r) (hs : ∀ f,x f≠0 → q (conn f r)) : x∈gens B R a r := by
  rw [←cut_sum E x];apply Submodule.sum_mem;intro U _
  by_cases he : ∃ f,x f≠0 ∧ conn f r=U
  · obtain ⟨f,hf,rfl⟩ := he
    obtain ⟨h1,h2⟩ := adm_support hx hf
    exact ih _ h1 h2 (hs f hf) (cut_adm _ hx)
  have hz : cut E U x=0 := by
    funext f;rw [cut_eval];split
    · next hf => exact by_contra fun hn => he ⟨f,hn,hf⟩
    rfl
  rw [hz];exact Submodule.zero_mem _
end LiuCas
end

/- Generate -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {S R : Part n} {a : Equiv.Perm (Fin n)}
variable {E W : Type} [Field E] [CharZero E] [AddCommGroup W] [Module E W] {B : Coeff n E W}
set_option maxHeartbeats 1900000 in
theorem descend (h : Data B) (hn : 1≤n)
    (htu : ∀ U : Part n,rk U=r → ∀ b,adm B U r≤gens B U b r)
    (hl : S≤R) (hr : rk S=r)
    (ih : ∀ U : Part n,U≤R → rk U=r → score S<score U → adm B U r≤gens B R a r) :
    adm B S r≤gens B R a r := by
  obtain ⟨b,hb,ho⟩ := ordered_exists R S a
  apply le_trans (htu S hr b)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,p,w,hg,hp,rfl⟩
  by_cases he : gen B S.r g p w=0
  · rw [he];exact Submodule.zero_mem _
  have hfull := gen_full B w hr hp he
  have hgr : slots R a g := fun i => R.trans (hl (hg i)) (hb i)
  have hx : gen B R.r g p w∈gens B R a r := Submodule.subset_span ⟨g,p,w,hgr,hp,rfl⟩
  have hy : gen B S.r g p w∈gens B S b r := Submodule.subset_span ⟨g,p,w,hg,hp,rfl⟩
  have hz : gen B S.r g p w-gen B R.r g p w∈adm B R r :=
    Submodule.sub_mem _ (adm_mono B hl (gens_adm S h hn hy)) (gens_adm R h hn hx)
  have hd : gen B S.r g p w-gen B R.r g p w∈gens B R a r := by
    apply cut_reduce (fun U => score S<score U) ih hz
    intro f hf;by_contra! he'
    rw [Pi.sub_apply,triangular_gen B w hl hfull (ordered_change hl ho hg) he',sub_self] at hf
    contradiction
  simpa using Submodule.add_mem _ hd hx
set_option maxHeartbeats 1900000 in
theorem gen_zero (B : Coeff n E W) (R : Part n) (g : Equiv.Perm (Fin n)) (x : T n 0 W) :
    x∈gens B R g 0 := by
  let f : Word n 0 := Fin.elim0
  let p : Fin 0 → Fin n := Fin.elim0
  refine Submodule.subset_span ⟨g,p,x f,fun _ => R.refl _,fun i => Fin.elim0 i,?_⟩
  funext y
  have hy : y=f := funext fun i => Fin.elim0 i
  rw [hy];simp [gen,mon,mat]
set_option maxHeartbeats 1900000 in
theorem generate [FiniteDimensional E W] (h : Data B) (hn : 1≤n)
    (r : ℕ) (R : Part n) (a : Equiv.Perm (Fin n)) : adm B R r≤gens B R a r := by
  induction r generalizing R a with
  | zero => exact fun x _ => gen_zero _ _ _ _
  | succ r ihr =>
    have htu : ∀ U : Part n,rk U=r+1 → ∀ b,adm B U (r+1)≤gens B U b (r+1) :=
      fun U hr b => top_gen h hn hr (ihr U b)
    let d (S : Part n) := n*(n+1)^n-score S
    have aux (k : ℕ) : ∀ S : Part n,S≤R → rk S=r+1 → d S=k → adm B S (r+1)≤gens B R a (r+1) := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro S hl hr he
        apply descend h hn htu hl hr
        intro U hu hr' hs
        have hb := score_bound U
        apply ih (d U) _ U hu hr' rfl
        unfold d at *;omega
    intro x hx
    exact cut_reduce (fun _ => True) (fun S hl hr _ => aux _ S hl hr rfl) hx (fun _ _ => trivial)
end LiuCas
end

/- Span -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {S R : Part n} {a : Equiv.Perm (Fin n)}
variable {E W : Type} [Field E] [CharZero E] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
variable {B : Coeff n E W}
set_option maxHeartbeats 1700000 in
theorem span_eq (h : Data B) (hn : 1≤n) : adm B ⊤ r=span B r := by
  let a : Equiv.Perm (Fin n) := Equiv.refl _
  rw [show adm B ⊤ r=gens B ⊤ a r from le_antisymm (generate h hn _ _ _) (gens_adm _ h hn)]
  apply le_antisymm <;> apply Submodule.span_mono
  · rintro _ ⟨g,p,w,_,hp,rfl⟩;exact ⟨g,p,w,hp,rfl⟩
  rintro _ ⟨g,p,w,hp,rfl⟩;exact ⟨g,p,w,fun _ => trivial,hp,rfl⟩
set_option maxHeartbeats 1700000 in
theorem part_eq (h : Data B) (hn : 1≤n) (hr : rk S=r) : adm B S r≤part B r S := by
  apply le_trans (generate h hn r S (Equiv.refl _))
  apply Submodule.span_le.mpr
  rintro _ ⟨g,p,w,_,hp,rfl⟩
  by_cases he : gen B S.r g p w=0
  · rw [he];exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨g,p,w,hp,gen_full B w hr hp he,rfl⟩
set_option maxHeartbeats 1700000 in
theorem span_iSup (h : Data B) (hn : 1≤n) : span B r=⨆ S : Part n,part B r S := by
  rw [←span_eq h hn]
  apply le_antisymm
  · intro x hx;rw [←cut_sum E x];apply Submodule.sum_mem
    intro S _
    by_cases he : ∃ f,x f≠0 ∧ conn f r=S
    · obtain ⟨f,hf,rfl⟩ := he
      exact (le_iSup (part B r) (conn f r) : part B r _≤_) (part_eq h hn (adm_support hx hf).2 (cut_adm _ hx))
    have hz : cut E S x=0 := by
      funext f;rw [cut_eval];split
      · next hf => exact by_contra fun hn => he ⟨f,hn,hf⟩
      rfl
    rw [hz];exact Submodule.zero_mem _
  apply iSup_le;intro S
  apply Submodule.span_le.mpr
  rintro _ ⟨g,p,w,hp,_,rfl⟩
  exact adm_mono B (le_top (a:=S)) (gen_trunc S g h hn p w hp n (fun i => (p i).isLt) |>
    adm_mono B (trunc_le S g n))
set_option maxHeartbeats 1700000 in
theorem span_full (h : Data B) (hn : 1≤n) (r : ℕ) :
    K B r=(↑(span B r) : Set (T n r W)) ∧ (n≤r → K B r={0}) ∧ span B r=⨆ S : Part n,part B r S := by
  exact ⟨by rw [←adm_top,span_eq h hn],K_top B hn,span_iSup h hn⟩
end LiuCas
end

/- Seq -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
set_option maxHeartbeats 1500000 in
abbrev All (n : ℕ) (W : Type) := ∀ r : ℕ,T n r W
set_option maxHeartbeats 1500000 in
abbrev X (n : ℕ) (W : Type) := ∀ r : Fin n,T n r.val W
variable (B : Coeff n E W)
set_option maxHeartbeats 1500000 in
def parity (b : ℕ) := {x : X n W | ∀ r : Fin n,x r∈K B r.val ∧ (r.val % 2 ≠ b → x r=0)}
set_option maxHeartbeats 1500000 in
def Good (x : All n W) := ∀ r,x r∈adm B ⊤ r
set_option maxHeartbeats 1500000 in
def Pure (b : ℕ) (x : All n W) := ∀ r,r % 2 ≠ b → x r=0
set_option maxHeartbeats 1500000 in
def restrictX (x : All n W) : X n W := fun r => x r.val
set_option maxHeartbeats 1500000 in
def extendX (x : X n W) : All n W := fun r => if h : r<n then x ⟨r,h⟩ else 0
set_option maxHeartbeats 1500000 in
theorem restrict_extend (x : X n W) : restrictX (extendX x)=x := by
  funext r;simp [restrictX,extendX]
variable {B}
set_option maxHeartbeats 1500000 in
theorem extend_restrict (hn : 1≤n) {x : All n W} (hx : Good B x) :
    extendX (restrictX x)=x := by
  funext r;unfold extendX;split
  · rfl
  next he =>
    have hm := adm_K (hx r);rw [K_top B hn (le_of_not_gt he)] at hm;exact Eq.symm hm
set_option maxHeartbeats 1500000 in
theorem extend_good {b : ℕ} {x : X n W} (hx : x∈parity B b) : Good B (extendX x) := by
  intro r;unfold extendX;split
  · next he => rw [← SetLike.mem_coe,adm_top];exact (hx ⟨r,he⟩).1
  exact Submodule.zero_mem _
set_option maxHeartbeats 1500000 in
theorem extend_pure {b : ℕ} {x : X n W} (hx : x∈parity B b) : Pure b (extendX x) := by
  intro r hr;unfold extendX;split
  · next he => exact (hx ⟨r,he⟩).2 hr
  rfl
set_option maxHeartbeats 1500000 in
theorem restrict_parity {b : ℕ} {x : All n W} (hx : Good B x) (hp : Pure b x) :
    restrictX x∈parity B b := fun r => ⟨adm_K (hx _),hp _⟩
set_option maxHeartbeats 1500000 in
noncomputable def mix (B : Coeff n E W) (x : All n W) : All n W
  | 0 => delT E (x 1)
  | r+1 => raiseT (omegaOp B Finset.univ) (x r)+delT E (x (r+2))
set_option maxHeartbeats 1500000 in
theorem mix_good (h : Data B) (hn : 1≤n) {x : All n W} (hx : Good B x) : Good B (mix B x) := by
  intro r;cases r with
  | zero => exact del_adm hn (hx 1)
  | succ r => exact Submodule.add_mem _ (omega_adm h hn (fun _ _ _ _ => trivial)
      (fun _ _ _ => by simp) (hx r)) (del_adm hn (hx (r+2)))
set_option maxHeartbeats 1500000 in
theorem mix_pure (B : Coeff n E W) {b c : ℕ} (hb : b+c=1)
    {x : All n W} (hx : Pure b x) : Pure c (mix B x) := by
  intro r hr;cases r with
  | zero => rw [mix,hx 1 (by omega),map_zero]
  | succ r => rw [mix,hx r (by omega),hx (r+2) (by omega),map_zero,map_zero,zero_add]
set_option maxHeartbeats 1500000 in
theorem mix_sq (h : Data B) (hn : 1≤n) {x : All n W} (hx : Good B x) (r : ℕ) (f : Word n r) :
    mix B (mix B x) r f=cas B Finset.univ (x r f) := by
  match r with
  | 0 =>
    rw [mix,mix,map_add,delT_square hn (adm_K (hx 2)).1,add_zero]
    exact anti0 h hn _ (adm_K (hx 0)).1 f
  | 1 =>
    rw [mix,mix,mix,map_add,delT_square hn (adm_K (hx 3)).1,add_zero,add_comm,Pi.add_apply]
    exact anti h hn _ (adm_K (hx 1)).1 f
  | k+2 =>
    rw [mix,mix,mix,map_add,map_add,delT_square hn (adm_K (hx (k+4))).1,
      omega_square h hn _ (adm_K (hx k)).1,add_zero,zero_add,add_comm,Pi.add_apply]
    exact anti h hn _ (adm_K (hx (k+2))).1 f
end LiuCas
end

/- Phi -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W] {B : Coeff n E W}
set_option maxHeartbeats 1600000 in
def fixed (B : Coeff n E W) := {w : W | ∀ i j,B i j w=0}
set_option maxHeartbeats 1600000 in
def nilF (n : ℕ) : Word n 0 := Fin.elim0
set_option maxHeartbeats 1600000 in
noncomputable def proj (h : Data B) : Module.End E W :=
  Submodule.projection _ _ (h.split Finset.univ).1
set_option maxHeartbeats 1600000 in
theorem fixed_iff (h : Data B) (w : W) : w∈fixed B ↔ cas B Finset.univ w=0 := by
  rw [(h.split _).2];simp [fixed]
set_option maxHeartbeats 1600000 in
theorem proj_fixed (h : Data B) (w : W) : proj h w∈fixed B := by
  rw [fixed_iff h];exact (Submodule.projectionOnto _ _ (h.split Finset.univ).1 w).property
set_option maxHeartbeats 1600000 in
theorem proj_eq (h : Data B) {w : W} (hw : w∈fixed B) : proj h w=w :=
  Submodule.projection_apply_of_mem_left _ (LinearMap.mem_ker.mpr ((fixed_iff h w).mp hw))
set_option maxHeartbeats 1600000 in
theorem proj_range (h : Data B) {w : W} (hw : w∈LinearMap.range (cas B Finset.univ)) : proj h w=0 :=
  Submodule.projection_apply_of_mem_right _ hw
set_option maxHeartbeats 1600000 in
noncomputable def phi (h : Data B) : X n W →ₗ[E] W × X n W where
  toFun x := (proj h (extendX x 0 (nilF n)),restrictX (mix B (extendX x)))
  map_add' x y := by
    have he : extendX (x+y)=extendX x+extendX y := by funext r;simp [extendX];split <;> simp
    rw [he];apply Prod.ext
    · exact map_add (proj h) _ _
    · simp only [Prod.snd_add]
      funext r;rcases r with ⟨_|k,hk⟩ <;> simp [restrictX,mix,map_add] <;> abel
  map_smul' c x := by
    have he : extendX (c • x)=c • extendX x := by funext r;simp [extendX]
    rw [he];apply Prod.ext
    · exact map_smul (proj h) _ _
    · change restrictX (mix B (c • extendX x)) = c • restrictX (mix B (extendX x))
      funext r;rcases r with ⟨_|k,hk⟩ <;> simp [restrictX,mix,map_smul,smul_add]
set_option maxHeartbeats 1600000 in
theorem phi_eval (h : Data B) (x : X n W) :
    phi h x=(proj h (extendX x 0 (nilF n)),restrictX (mix B (extendX x))) := rfl
set_option maxHeartbeats 1600000 in
theorem phi_maps (h : Data B) (hn : 1≤n) :
    Set.MapsTo (phi h) (parity B 0) (Set.prod (fixed B) (parity B 1)) :=
  fun _ hx => ⟨proj_fixed h _,restrict_parity (mix_good h hn (extend_good hx))
    (mix_pure B rfl (extend_pure hx))⟩
set_option maxHeartbeats 1600000 in
theorem positive_zero (h : Data B) {x : T n (r+1) W} (hx : x∈adm B ⊤ (r+1))
    (he : ∀ f,cas B Finset.univ (x f)=0) : x=0 := by
  funext f;exact Submodule.disjoint_def.mp (h.split Finset.univ).1.disjoint _
    (LinearMap.mem_ker.mpr (he f)) (range_cas h (Finset.mem_univ _) (Finset.mem_univ _) (hx.2 f 0 rfl))
set_option maxHeartbeats 1600000 in
theorem phi_zero (h : Data B) (hn : 1≤n) {x : X n W} (hx : x∈parity B 0)
    (he : phi h x=0) : x=0 := by
  have hy := extend_good hx
  have hm : mix B (extendX x)=0 := by
    rw [←extend_restrict hn (mix_good h hn hy),show restrictX (mix B (extendX x))=0 from
      congrArg Prod.snd he]
    funext r;simp [extendX]
  have hc (r : ℕ) (f : Word n r) : cas B Finset.univ (extendX x r f)=0 := by
    rw [←mix_sq h hn hy,hm];cases r <;> simp [mix]
  have hz : extendX x=0 := by
    funext r;cases r with
    | zero =>
      funext f;rw [show f=nilF n from funext fun i => Fin.elim0 i]
      rw [←proj_eq h ((fixed_iff h _).mpr (hc 0 (nilF n)))]
      exact congrArg Prod.fst he
    | succ r => exact positive_zero h (hy _) (hc _)
  rw [← restrict_extend x,hz];rfl
end LiuCas
end

/- Bij -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W] {B : Coeff n E W}
set_option maxHeartbeats 1700000 in
theorem parity_sub {x y : X n W} {b : ℕ} (hx : x∈parity B b) (hy : y∈parity B b) :
    x-y∈parity B b := by
  intro i
  have h1 := (hx i).1;have h2 := (hy i).1
  rw [←adm_top] at h1 h2
  exact ⟨adm_K (Submodule.sub_mem _ h1 h2),fun h => by rw [Pi.sub_apply,(hx i).2 h,(hy i).2 h,sub_self]⟩
set_option maxHeartbeats 1700000 in
def inject0 (n : ℕ) (w : W) : All n W
  | 0 => fun _ => w
  | _+1 => 0
set_option maxHeartbeats 1700000 in
theorem phi_fixed (h : Data B) (hn : 1≤n) {w : W} (hw : w∈fixed B) :
    restrictX (inject0 n w)∈parity B 0 ∧ phi h (restrictX (inject0 n w))=(w,0) := by
  have he : inject0 n w 0=term E (nilF n) w := by funext f;simp [inject0,term,mon,mat]
  have hy : Good B (inject0 n w) := by
    intro r;cases r with
    | zero =>
      rw [he,←SetLike.mem_coe,adm_top]
      exact ⟨Submodule.subset_span ⟨_,_,fun _ => rfl⟩,fun _ i => Fin.elim0 i⟩
    | succ r => exact Submodule.zero_mem _
  have hm : mix B (inject0 n w)=0 := by
    funext r;match r with
    | 0 => simp [mix,inject0]
    | 1 =>
      rw [mix,he,inject0,map_zero,add_zero,omegaOp,raise_sum]
      apply Finset.sum_eq_zero;intro i _
      rw [raise_sum];apply Finset.sum_eq_zero;intro j _
      rw [raise_edge hn,hw i j];funext f;simp [term]
    | k+2 => simp [mix,inject0]
  refine ⟨restrict_parity hy ?_,?_⟩
  · intro r hr;cases r with
    | zero => contradiction
    | succ r => rfl
  rw [phi_eval,extend_restrict hn hy,hm,inject0,proj_eq h hw];rfl
end LiuCas
end

/- Surj -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
variable {B : Coeff n E W}
set_option maxHeartbeats 1800000 in
theorem lift_cas (h : Data B) (hn : 1≤n) {x : All n W} (hx : Good B x) (hp : Pure 1 x) :
    ∃ y : All n W,Good B y ∧ Pure 1 y ∧ mix B (mix B y)=x := by
  have aux (r : ℕ) : ∃ z∈adm B ⊤ r,(r % 2 ≠ 1 → z=0) ∧ post (cas B Finset.univ) z=x r := by
    by_cases he : r % 2 ≠ 1
    · exact ⟨0,Submodule.zero_mem _,fun _ => rfl,by rw [hp r he,map_zero]⟩
    cases r with
    | zero => exact False.elim (he (by decide))
    | succ k =>
      have hm : ∀ z∈adm B ⊤ (k+1),post (cas B Finset.univ) z∈adm B ⊤ (k+1) := by
        intro z hz
        have eq : post (cas B Finset.univ) z=
            delT E (raiseT (omegaOp B Finset.univ) z)+raiseT (omegaOp B Finset.univ) (delT E z) :=
          funext fun f => (anti h hn _ (adm_K hz).1 f).symm
        rw [eq]
        exact Submodule.add_mem _
          (del_adm hn (omega_adm h hn (fun _ _ _ _ => trivial) (fun _ _ _ => by simp) hz))
          (omega_adm h hn (fun _ _ _ _ => trivial) (fun _ _ _ => by simp) (del_adm hn hz))
      obtain ⟨a,ha,b,hb,hk,he'⟩ := finite_split h _ _ hm (hx (k+1))
      rw [positive_zero h ha (fun f => congrFun hk f),zero_add] at he'
      exact ⟨b,hb,fun e => False.elim (he e),he'⟩
  choose y hy using aux
  have hg : Good B y := fun r => (hy r).1
  exact ⟨y,hg,fun r => (hy r).2.1,funext fun r => funext fun f =>
    (mix_sq h hn hg _ _).trans (congrFun (hy r).2.2 f)⟩
set_option maxHeartbeats 1800000 in
theorem bij (h : Data B) (hn : 1≤n) :
    Set.BijOn (phi h) (parity B 0) (Set.prod (fixed B) (parity B 1)) := by
  refine ⟨phi_maps h hn,?_,?_⟩
  · intro x hx y hy he;apply sub_eq_zero.mp
    exact phi_zero h hn (parity_sub hx hy) (by rw [map_sub,he,sub_self])
  rintro ⟨w,x⟩ ⟨hw,hx⟩
  obtain ⟨y,hy,hp,he⟩ := lift_cas h hn (extend_good hx) (extend_pure hx)
  let z := restrictX (mix B y)
  have hz : z∈parity B 0 := restrict_parity (mix_good h hn hy) (mix_pure B rfl hp)
  have h1 : (phi h z).2=x := by
    unfold z;rw [phi_eval,extend_restrict hn (mix_good h hn hy),he,restrict_extend]
  have h2 : (phi h z).1-w∈fixed B := by
    intro i j;rw [map_sub,(phi_maps h hn hz).1 i j,hw i j,sub_self]
  obtain ⟨hv,hev⟩ := phi_fixed h hn h2
  refine ⟨_,parity_sub hz hv,?_⟩
  rw [map_sub,hev];apply Prod.ext
  · simp
  simp [h1]
end LiuCas
end

/- Act -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
variable (g : Equiv.Perm (Fin n)) (u : Module.End E W)
set_option maxHeartbeats 1600000 in
def rename (f : Word n r) : Word n r := fun i => (g (f i).1,g (f i).2)
set_option maxHeartbeats 1600000 in
def onWord (x : T n r W) : T n r W := fun f => u (x (rename g.symm f))
set_option maxHeartbeats 1600000 in
def act (x : X n W) : X n W := fun r => onWord g u (x r)
set_option maxHeartbeats 1600000 in
def onFlag : Module.End E (Raw n r W) where
  toFun x F := u (x (pull g ∘ F))
  map_add' _ _ := by funext F;exact map_add u _ _
  map_smul' _ _ := by funext F;exact map_smul u _ _
set_option maxHeartbeats 1600000 in
theorem rename_conn (f : Word n r) (s : ℕ) : conn (rename g.symm f) s=pull g (conn f s) := by
  apply le_antisymm
  · apply conn_le.mpr;intro i hi
    change conn f s (g (g.symm (f i).1)) (g (g.symm (f i).2))
    simpa using conn_le.mp (le_refl (conn f s)) i hi
  have he : conn f s≤pull g.symm (conn (rename g.symm f) s) :=
    conn_le.mpr fun i hi => conn_le.mp (le_refl (conn (rename g.symm f) s)) i hi
  intro i j hij
  have hm : conn (rename g.symm f) s (g.symm (g i)) (g.symm (g j)) := he hij
  simpa using hm
set_option maxHeartbeats 1600000 in
theorem act_read (x : Raw n r W) : onWord g u (read E x)=read E (onFlag g u x) := by
  funext f
  have he : sat (rename g.symm f)=pull g ∘ sat f := funext fun i => rename_conn g f _
  change u (x (sat (rename g.symm f)))=u (x (pull g ∘ sat f));rw [he]
set_option maxHeartbeats 1600000 in
theorem act_forms {x : Raw n r W} (hx : x∈forms E W n r) : onFlag g u x∈forms E W n r := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l,w,rfl⟩ := hy
    refine Submodule.subset_span ⟨rename g l,u w,?_⟩
    funext F;change u (vol E l (pull g ∘ F) • w)=vol E (rename g l) F • u w
    have he : full E l (pull g ∘ F)=full E (rename g l) F := by
      ext i j;simp [full,bit,rename];rfl
    rw [map_smul,vol,vol,he]
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul];exact Submodule.smul_mem _ _ hx
set_option maxHeartbeats 1600000 in
theorem act_del (hn : 1≤n) {x : T n (r+1) W} (hx : x∈os E W n (r+1)) :
    delT E (onWord g u x)=onWord g u (delT E x) := by
  rw [←forms_os] at hx;obtain ⟨y,hy,rfl⟩ := hx
  rw [act_read,del_read hn (act_forms g u hy),del_read hn hy,act_read]
  congr 1;funext F
  have he : pull g ∘ capF F=capF (pull g ∘ F) := by
    funext i;cases i using Fin.lastCases <;> simp [capF]
    rfl
  change (-1:E)^r • u (y (pull g ∘ capF F))=u ((-1:E)^r • y (capF (pull g ∘ F)))
  rw [he,map_smul]
end LiuCas
end

/- Natural -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W] {B : Coeff n E W}
variable {g : Equiv.Perm (Fin n)} {u : Module.End E W}
set_option maxHeartbeats 1700000 in
def Inter (B : Coeff n E W) (g : Equiv.Perm (Fin n)) (u : Module.End E W) :=
  ∀ i j,u*B i j=B (g i) (g j)*u
set_option maxHeartbeats 1700000 in
theorem act_omega (h : Data B) (hu : Inter B g u) (P : Part n) (w : W) :
    omegaOp B Finset.univ P (u w)=u (omegaOp B Finset.univ (pull g P) w) := by
  rw [omega_eval h,omega_eval h,LinearMap.sum_apply,LinearMap.sum_apply,map_sum,←Equiv.sum_comp g]
  apply Finset.sum_congr rfl;intro i _
  rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum,←Equiv.sum_comp g]
  apply Finset.sum_congr rfl;intro j _
  by_cases he : P (g i) (g j)
  · rw [if_pos he,if_pos (show pull g P i j from he)]
    exact (LinearMap.congr_fun (hu i j) w).symm
  rw [if_neg he,if_neg (show ¬pull g P i j from he)];simp
set_option maxHeartbeats 1700000 in
theorem act_proj (h : Data B) (hu : Inter B g u) (w : W) : proj h (u w)=u (proj h w) := by
  have hc (x : W) : cas B Finset.univ (u x)=u (cas B Finset.univ x) := by
    rw [←omega_top h];exact act_omega h hu ⊤ x
  have hw : w∈LinearMap.ker (cas B Finset.univ) ⊔ LinearMap.range (cas B Finset.univ) := by
    rw [(h.split _).1.sup_eq_top];exact Submodule.mem_top
  obtain ⟨a,ha,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  have he : u a∈fixed B := by rw [fixed_iff h,hc,LinearMap.mem_ker.mp ha,map_zero]
  rw [map_add,map_add,map_add,proj_eq h he,proj_eq h ((fixed_iff h _).mpr ha),
    proj_range h ⟨u b,hc b⟩,proj_range h ⟨b,rfl⟩,add_zero,add_zero]
set_option maxHeartbeats 1700000 in
theorem act_raise (h : Data B) (hn : 1≤n) (hu : Inter B g u) {x : T n r W} (hx : x∈os E W n r) :
    raiseT (omegaOp B Finset.univ) (onWord g u x)=onWord g u (raiseT (omegaOp B Finset.univ) x) := by
  rw [←forms_os] at hx;obtain ⟨y,hy,rfl⟩ := hx
  rw [act_read,raise_read hn _ (act_forms g u hy),raise_read hn _ hy,act_read]
  congr 1;funext F
  change wedge _ _ F=u (wedge _ y (pull g ∘ F))
  rw [wedge_apply,wedge_apply,map_sum];apply Finset.sum_congr rfl
  intro i _;rw [map_smul];exact congrArg (fun w => (-1:E)^i.val • w)
    (act_omega h hu (F i) (y (pull g ∘ dropF F i)))
set_option maxHeartbeats 1700000 in
theorem natural (h : Data B) (hn : 1≤n) (hu : Inter B g u) {x : X n W} (hx : x∈parity B 0) :
    phi h (act g u x)=(u (phi h x).1,act g u (phi h x).2) := by
  have he (r : ℕ) : extendX (act g u x) r=onWord g u (extendX x r) := by
    unfold extendX;split
    · rfl
    funext f;simp [onWord]
  rw [phi_eval,phi_eval];apply Prod.ext
  · simp only [he,onWord,act_proj h hu]
    rw [show rename g.symm (nilF n)=nilF n from funext fun i => Fin.elim0 i]
  funext i
  have ho (r : ℕ) := (adm_K (extend_good hx r)).1
  rcases i with ⟨_|r,hi⟩
  · change delT E (extendX (act g u x) 1)=onWord g u (delT E (extendX x 1))
    rw [he,act_del g u hn (ho 1)]
  · change mix B (extendX (act g u x)) (r+1)=onWord g u (mix B (extendX x) (r+1))
    rw [mix,mix,he,he,act_raise h hn hu (ho r),act_del g u hn (ho (r+2))]
    funext f;simp [onWord]
end LiuCas
end
