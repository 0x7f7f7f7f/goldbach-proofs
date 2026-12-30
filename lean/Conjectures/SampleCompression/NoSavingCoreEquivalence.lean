import Mathlib

namespace G2SCShatteredPair

open Finset
open scoped Classical

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Row (X : Type) := X → Bool
abbrev Learner (X : Type) := Sample X → Row X

def VC (X : Type) (H : Set (Row X)) (d : ℕ) : Prop :=
  ∀ D : Finset X, (∀ f : Row X, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d

variable {X : Type} {H : Set (Row X)} {S K B : Sample X}

def Hits (h : Row X) (p : X × Bool) : Prop := h p.1 = p.2

def Fits (h : Row X) (D : Sample X) : Prop :=
  ∀ x b, (x,b) ∈ D → h x = b

def Realized (G : Set (Row X)) (D : Sample X) : Prop :=
  ∃ h ∈ G, Fits h D

def Consistent (G : Set (Row X)) (L : Learner X) : Prop :=
  ∀ U, Realized G U → L U ∈ G ∧ Fits (L U) U

def Private (G : Set (Row X)) (A D : Sample X) : Prop :=
  ∀ p ∈ D, ∃ h ∈ G, Fits h A ∧ (∀ q ∈ D, q ≠ p → Hits h q) ∧ ¬ Hits h p

def Forces (G : Set (Row X)) (A D : Sample X) : Prop :=
  ∀ h ∈ G, Fits h A → Fits h D

lemma restrict {h : Row X} (hs : Fits h S) (hu : K ⊆ S) : Fits h K :=
  fun x b hx => hs x b (hu hx)

lemma hit {h : Row X} {p : X × Bool} (hs : Fits h S) (hp : p ∈ S) : Hits h p :=
  hs _ _ hp

theorem extract (G : Set (Row X)) (A D : Sample X) :
    ∃ W ⊆ D, Private G A W ∧ Forces G (A ∪ W) D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases ok : Private G A D
    · exact ⟨D, Subset.rfl, ok, fun _ _ h => restrict h subset_union_right⟩
    unfold Private at ok
    push Not at ok
    obtain ⟨p,hp,forced⟩ := ok
    obtain ⟨W,hw,pr,sub⟩ := ih (D.erase p) (erase_ssubset hp)
    refine ⟨W, hw.trans (erase_subset _ _), pr, ?_⟩
    intro h hg hfit x b hx
    have he := sub h hg hfit
    by_cases e : (x,b) = p
    · subst p
      exact forced h hg (restrict hfit subset_union_left)
        (fun q hq ne => hit he (mem_erase.mpr ⟨ne,hq⟩))
    · exact he x b (mem_erase.mpr ⟨e,hx⟩)

def score (L : Learner X) (A : Sample X) (w : Sample X → ℝ) (p : X × Bool) :=
  ∑ U ∈ A.powerset, if L U p.1 = p.2 then w U else 0

def Law (A : Sample X) (w : Sample X → ℝ) : Prop :=
  (∀ U ∈ A.powerset, 0 ≤ w U) ∧ (∑ U ∈ A.powerset, w U) = 1

def StarTest (G : Set (Row X)) (L : Learner X) (A D : Sample X)
    (w : Sample X → ℝ) (r : ℕ) : Prop :=
  ∀ W ⊆ D, Private G A W → r < W.card →
    ∃ p ∈ W, (3:ℝ)/4 ≤ score L A w p

def PrivateStarGoal : Prop :=
  ∃ a b : ℕ, ∀ (Y : Type), Finite Y → ∀ (G : Set (Row Y)) (d : ℕ),
    0 < d → VC Y G d →
    ∃ L : Learner Y, Consistent G L ∧
      ∀ D, Realized G D → ∃ A ⊆ D, A.card ≤ a*d ∧
        ∃ w, Law A w ∧ StarTest G L A D w (b*d)

end G2SCShatteredPair

namespace G2SCShatteredPair

open Finset
open scoped Classical

variable {X : Type} {H : Set (Row X)} {K F S : Sample X}
  {L : Learner X} {w : Sample X → ℝ} {r : ℕ}

def Unforced (G : Set (Row X)) (A : Sample X) (p : X × Bool) : Prop :=
  ∃ h ∈ G, Fits h A ∧ ¬ Hits h p

def ResidualTest (G : Set (Row X)) (M : Learner X) (A D : Sample X)
    (v : Sample X → ℝ) : Prop :=
  ∀ p ∈ D, Unforced G A p → (3:ℝ)/4 ≤ score M A v p

theorem zero_iff_residual :
    StarTest H L F S w 0 ↔ ResidualTest H L F S w := by
  constructor
  · rintro test p hp ⟨h,hh,fit,miss⟩
    have pr : Private H F {p} := by
      intro q hq
      obtain rfl := mem_singleton.mp hq
      exact ⟨h,hh,fit, fun z hz ne => (ne (mem_singleton.mp hz)).elim,miss⟩
    obtain ⟨q,hq,ok⟩ := test {p} (singleton_subset_iff.mpr hp) pr (by simp)
    rwa [mem_singleton.mp hq] at ok
  · intro ok W sub pr size
    obtain ⟨p,mem⟩ := card_pos.mp size
    obtain ⟨h,hh,fit,_,bad⟩ := pr p mem
    exact ⟨p,mem,ok p (sub mem) ⟨h,hh,fit,bad⟩⟩

noncomputable def padded (A : Sample X) (v : Sample X → ℝ) (U : Sample X) : ℝ :=
  if U ∈ A.powerset then v U else 0

theorem pad_law (sub : K ⊆ F) (law : Law K w) : Law F (padded K w) := by
  have ps : K.powerset ⊆ F.powerset := fun _ h =>
    mem_powerset.mpr ((mem_powerset.mp h).trans sub)
  constructor
  · intro U _
    unfold padded
    split
    · exact law.1 U (by assumption)
    · exact le_rfl
  · rw [← sum_subset ps (fun i _ hn => show padded K w i = 0 by simp [padded,hn])]
    exact (sum_congr rfl (fun i hi => ite_eq_left hi : ∀ i ∈ K.powerset, padded K w i = w i)).trans law.2

theorem pad_score (sub : K ⊆ F) (p : X × Bool) :
    score L F (padded K w) p = score L K w p := by
  have ps : K.powerset ⊆ F.powerset := fun _ h =>
    mem_powerset.mpr ((mem_powerset.mp h).trans sub)
  unfold score
  rw [← sum_subset ps (fun i _ hn => show (if L i p.1 = p.2 then padded K w i else 0) = 0 by
    simp [padded,hn])]
  exact sum_congr rfl (fun i hi => by simp [padded,hi])

theorem absorb (sub : K ⊆ S) (law : Law K w) (test : StarTest H L K S w r) :
    ∃ F ⊆ S, K ⊆ F ∧ F.card ≤ K.card + r ∧
      Law F (padded K w) ∧ ResidualTest H L F S (padded K w) := by
  let bad := S.filter fun p => score L K w p < (3:ℝ)/4
  obtain ⟨W,sw,pr,forces⟩ := extract H K bad
  have subW := sw.trans (filter_subset _ _)
  have small : W.card ≤ r := by
    by_contra! hr
    obtain ⟨p,hp,ok⟩ := test W subW pr hr
    exact ok.not_gt (mem_filter.mp (sw hp)).2
  refine ⟨K ∪ W,union_subset sub subW,subset_union_left,
    (card_union_le _ _).trans (Nat.add_le_add_left small _),pad_law subset_union_left law,?_⟩
  rintro p hp ⟨h,hh,fit,miss⟩
  rw [pad_score subset_union_left]
  exact le_of_not_gt fun low => miss (hit (forces h hh fit) (mem_filter.mpr ⟨hp,low⟩))

def ResidualGoal : Prop :=
  ∃ c : ℕ, ∀ (Y : Type), Finite Y → ∀ (G : Set (Row Y)) (d : ℕ),
    0 < d → VC Y G d → ∃ M : Learner Y, Consistent G M ∧
      ∀ D, Realized G D → ∃ F ⊆ D, F.card ≤ c*d ∧
        ∃ v, Law F v ∧ ResidualTest G M F D v

theorem w6_iff_residual : PrivateStarGoal ↔ ResidualGoal := by
  constructor
  · rintro ⟨a,b,main⟩
    refine ⟨a+b,?_⟩
    intro Y finite G d hd hvc
    obtain ⟨M,hm,all⟩ := main Y finite G d hd hvc
    refine ⟨M,hm,?_⟩
    intro D realD
    obtain ⟨A,sub,size,v,law,test⟩ := all D realD
    obtain ⟨F,sf,_,sz,pad,ok⟩ := absorb sub law test
    refine ⟨F,sf,?_,_,pad,ok⟩
    rw [add_mul]
    exact sz.trans (Nat.add_le_add_right size _)
  · rintro ⟨c,main⟩
    refine ⟨c,0,?_⟩
    intro Y finite G d hd hvc
    obtain ⟨M,hm,all⟩ := main Y finite G d hd hvc
    refine ⟨M,hm,?_⟩
    intro D realD
    obtain ⟨A,sub,size,v,law,test⟩ := all D realD
    exact ⟨A,sub,size,v,law,by rw [zero_mul]; exact zero_iff_residual.mpr test⟩

end G2SCShatteredPair

namespace G2W6Reduce
open G2SCShatteredPair Finset
open scoped Classical

variable {X : Type} {G : Set (Row X)} {L M : Learner X} {T S A B : Sample X}

def version (G : Set (Row X)) (A : Sample X) := {f | f ∈ G ∧ Fits f A}
noncomputable def train (L : Learner X) (A : Sample X) : Learner X := fun U => L (A ∪ U)

theorem splitFit {f : Row X} : Fits f (A ∪ B) ↔ Fits f A ∧ Fits f B := by
  constructor
  · exact fun h => ⟨restrict h subset_union_left,restrict h subset_union_right⟩
  · rintro ⟨a,b⟩ x y hy
    rcases mem_union.mp hy with h|h
    · exact a _ _ h
    · exact b _ _ h

def Budget (G : Set (Row X)) (L : Learner X) (S : Sample X) (k : ℕ) : Prop :=
  ∃ K ⊆ S, K.card ≤ k ∧ ∃ w, Law K w ∧ ResidualTest G L K S w

noncomputable def move (A B : Sample X) (w : Sample X → ℝ) (T : Sample X) : ℝ :=
  ∑ U ∈ B.powerset, if A ∪ U = T then w U else 0

theorem sum_move (A B : Sample X) (w f : Sample X → ℝ) :
    (∑ T ∈ (A ∪ B).powerset, move A B w T * f T) =
    ∑ U ∈ B.powerset, w U * f (A ∪ U) := by
  unfold move
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro U hu
  have hm : A ∪ U ∈ (A ∪ B).powerset := mem_powerset.mpr
    (union_subset_union (Subset.refl A) (mem_powerset.mp hu))
  rw [sum_eq_single_of_mem (A ∪ U) hm]
  · simp
  · intro T _ ne; simp [Ne.symm ne]

theorem liftBudget {n : ℕ} (asub : A ⊆ S)
    (h : Budget (version G A) (train L A) S n) :
    Budget G L S (A.card+n) := by
  obtain ⟨B,bs,cb,w,law,test⟩ := h
  refine ⟨A ∪ B,union_subset asub bs,(card_union_le _ _).trans (by omega),move A B w,?_,?_⟩
  · constructor
    · intro T _
      apply sum_nonneg
      intro U hu
      split
      · exact law.1 U hu
      · exact le_rfl
    · simpa using (sum_move A B w (fun _ => 1)).trans (by simpa using law.2 : (∑ U ∈ B.powerset, w U * (1:ℝ)) = 1)
  · rintro p hp ⟨f,hf,ok,err⟩
    have sub : Unforced (version G A) B p :=
      ⟨f,⟨hf,(splitFit.mp ok).1⟩,(splitFit.mp ok).2,err⟩
    have eq := sum_move A B w (fun U => if L U p.1 = p.2 then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at eq
    exact (test p hp sub).trans_eq eq.symm

noncomputable def dim (G : Set (Row X)) : ℕ := sInf {d | VC X G d}

def NoSaving (G : Set (Row X)) (S : Sample X) (c : ℕ) : Prop :=
  ∀ T ⊆ S, T.Nonempty → c*dim G < T.card + c*dim (version G T)

theorem stableMin [Finite X] (cost : Sample X → ℕ) :
    ∃ pick : Sample X → Sample X, ∀ S, pick S ⊆ S ∧
      (pick S).card + cost (pick S) ≤ cost ∅ ∧
      (∀ T ⊆ S, T.Nonempty → cost (pick S) < T.card + cost (pick S ∪ T)) ∧
      ∀ U ⊆ S, pick S ⊆ U → pick U = pick S := by
  let _ := Fintype.ofFinite (Sample X)
  let idx (A : Sample X) := (Fintype.equivFin (Sample X) A).val
  have inj : Function.Injective idx :=
    fun _ _ eq => (Fintype.equivFin (Sample X)).injective (Fin.ext eq)
  let key (A : Sample X) : ℕ ×ₗ (ℕ ×ₗ ℕ) := toLex (A.card + cost A, toLex (cost A, idx A))
  have best : ∀ S : Sample X, ∃ A ∈ S.powerset, ∀ B ∈ S.powerset, key A ≤ key B :=
    fun S => exists_min_image S.powerset key ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  choose pick spec opt using best
  refine ⟨pick,?_⟩
  intro S
  have asub := mem_powerset.mp (spec S)
  refine ⟨asub,?_,?_,?_⟩
  · have h := opt S ∅ (mem_powerset.mpr (empty_subset _))
    simp only [key,Prod.Lex.toLex_le_toLex,card_empty] at h
    omega
  · intro T ts ne
    have h := opt S _ (mem_powerset.mpr (union_subset asub ts))
    have le := card_union_le (pick S) T
    have pos := card_pos.mpr ne
    simp only [key,Prod.Lex.toLex_le_toLex] at h
    omega
  · intro U us au
    have h := opt U _ (mem_powerset.mpr au)
    have g := opt S _ (mem_powerset.mpr ((mem_powerset.mp (spec U)).trans us))
    simp only [key,Prod.Lex.toLex_le_toLex] at h g
    apply inj
    omega

theorem transfer {n : ℕ} (sub : A ⊆ S)
    (eq : ∀ U ⊆ S \ A, L (A ∪ U) = M U)
    (h : Budget (version G A) M (S \ A) n) : Budget G L S (A.card + n) := by
  apply liftBudget sub
  obtain ⟨B,bs,sz,w,law,test⟩ := h
  refine ⟨B,bs.trans sdiff_subset,sz,w,law,?_⟩
  rintro p hp hbad
  have na : p ∉ A := by
    obtain ⟨f,⟨_,ok⟩,_,err⟩ := hbad
    exact fun h => err (hit ok h)
  refine (test p (mem_sdiff.mpr ⟨hp,na⟩) hbad).trans_eq ?_
  unfold score
  refine sum_congr rfl ?_
  intro U hu
  rw [train,eq U ((mem_powerset.mp hu).trans bs)]

def CoreGoal : Prop :=
  ∃ c : ℕ, ∀ (Y : Type), Finite Y → ∀ H : Set (Row Y),
    ∃ M : Learner Y, Consistent H M ∧
      ∀ S, Realized H S → NoSaving H S c → Budget H M S (c * dim H)

theorem glue [Finite X] (G : Set (Row X)) (c : ℕ)
    (step : ∀ H : Set (Row X), ∃ M : Learner X, Consistent H M ∧
      ∀ S, Realized H S → NoSaving H S c → Budget H M S (c * dim H)) :
    ∃ L : Learner X, Consistent G L ∧ ∀ S, Realized G S → Budget G L S (c * dim G) := by
  choose table good core using step
  obtain ⟨pick,prop⟩ := stableMin (X := X) (fun A => c * dim (version G A))
  let L : Learner X := fun U => table (version G (pick U)) (U \ pick U)
  refine ⟨L,?_,?_⟩
  · rintro U ⟨f,hf,fu⟩
    obtain ⟨⟨mem,fa⟩,fb⟩ := good (version G (pick U)) (U \ pick U)
      ⟨f,⟨hf,restrict fu (prop U).1⟩,restrict fu sdiff_subset⟩
    refine ⟨mem,?_⟩
    intro x b hx
    by_cases h : (x,b) ∈ pick U
    · exact fa x b h
    · exact fb x b (mem_sdiff.mpr ⟨hx,h⟩)
  rintro S ⟨f,hf,fs⟩
  let A := pick S
  obtain ⟨asub,sz,hard,stable⟩ := prop S
  have emp : version G ∅ = G := by ext f; simp [version,Fits]
  rw [emp] at sz
  have ns : NoSaving (version G A) (S \ A) c := by
    intro T ts ne
    have eq : version (version G A) T = version G (A ∪ T) := by
      ext g
      change (g ∈ G ∧ Fits g A) ∧ Fits g T ↔ g ∈ G ∧ Fits g (A ∪ T)
      rw [splitFit,and_assoc]
    rw [eq]
    exact hard T (ts.trans sdiff_subset) ne
  have small := core (version G A) (S \ A)
    ⟨f,⟨hf,restrict fs asub⟩,restrict fs sdiff_subset⟩ ns
  have eq : ∀ U ⊆ S \ A, L (A ∪ U) = table (version G A) U := by
    intro U hu
    have e : pick (A ∪ U) = A :=
      stable _ (union_subset asub (hu.trans sdiff_subset)) subset_union_left
    have rest : (A ∪ U) \ A = U := by
      ext p
      have miss : p ∈ U → p ∉ A := fun h => (mem_sdiff.mp (hu h)).2
      simp only [mem_sdiff,mem_union]
      tauto
    unfold L
    rw [e,rest]
  obtain ⟨K,ks,kc,law⟩ := transfer asub eq small
  exact ⟨K,ks,kc.trans sz,law⟩

theorem vc_dim [Finite X] (G : Set (Row X)) : VC X G (dim G) := by
  let _ := Fintype.ofFinite X
  exact Nat.sInf_mem (show {d | VC X G d}.Nonempty from
    ⟨Fintype.card X,fun D _ => card_le_univ D⟩)

private theorem bitEq {u v w : Bool} (h : u ≠ w) (g : v ≠ w) : u = v := by
  cases u <;> cases v <;> cases w <;> simp_all

theorem zeroBudget (vc : VC X G 0) (real : Realized G S) (L : Learner X) :
    Budget G L S 0 := by
  obtain ⟨f,hf,fs⟩ := real
  refine ⟨∅,empty_subset _,by simp,fun _ => 1,by simp [Law],?_⟩
  rintro p hp ⟨g,hg,_,err⟩
  have bad := vc {p.1} (by
    intro k
    by_cases e : k p.1 = p.2
    · exact ⟨f,hf,by simpa using (show f p.1 = k p.1 from (hit fs hp).trans e.symm)⟩
    · exact ⟨g,hg,by simpa using (show g p.1 = k p.1 from bitEq err e)⟩)
  simp at bad

theorem w6_iff_core : PrivateStarGoal ↔ CoreGoal := by
  rw [w6_iff_residual]
  constructor
  · rintro ⟨c,solve⟩
    refine ⟨c,?_⟩
    intro Y fin H
    have vc := vc_dim H
    by_cases z : dim H = 0
    · rw [z] at vc
      obtain ⟨M,ok,_⟩ := solve Y fin H 1 (by decide)
        (fun D sh => (vc D sh).trans (by decide))
      refine ⟨M,ok,?_⟩
      intro S real _
      rw [z,mul_zero]
      exact zeroBudget vc real M
    obtain ⟨M,ok,all⟩ := solve Y fin H (dim H) (by omega) vc
    exact ⟨M,ok,fun S real _ => all S real⟩
  · rintro ⟨c,solve⟩
    refine ⟨c,?_⟩
    intro Y fin H d _ vc
    obtain ⟨L,ok,all⟩ := glue H c (solve Y fin)
    refine ⟨L,ok,?_⟩
    intro S real
    obtain ⟨K,ks,sz,w⟩ := all S real
    have le : dim H ≤ d := Nat.sInf_le (show d ∈ {n | VC Y H n} from vc)
    exact ⟨K,ks,sz.trans (Nat.mul_le_mul_left c le),w⟩

end G2W6Reduce

theorem Conjectures.SampleCompression.NoSavingCoreEquivalence : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  let ver {X : Type} (G : Set (X → Bool)) (A : Finset (X × Bool)) :=
    {f | f ∈ G ∧ fits f A}
  let budget {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool)
      (S : Finset (X × Bool)) (k : ℕ) : Prop :=
    ∃ K ⊆ S, K.card ≤ k ∧ ∃ w : Finset (X × Bool) → ℝ,
      ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
      ∀ p ∈ S, (∃ h ∈ G, fits h K ∧ h p.1 ≠ p.2) →
        (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  let dim {X : Type} (G : Set (X → Bool)) := sInf {n | vc X G n}
  exact (∃ a b : ℕ, ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)) (d : ℕ),
    0 < d → vc X G d →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ a*d ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star G K W → b*d < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0) ↔
    ∃ c : ℕ, ∀ (X : Type), Finite X → ∀ H : Set (X → Bool),
      ∃ M : Finset (X × Bool) → X → Bool, consistent H M ∧
        ∀ S, real X H S →
          (∀ T ⊆ S, T.Nonempty → c * dim H < T.card + c * dim (ver H T)) →
          budget H M S (c * dim H)) := by
  exact G2W6Reduce.w6_iff_core
