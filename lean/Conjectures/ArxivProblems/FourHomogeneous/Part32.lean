import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part12
import Conjectures.ArxivProblems.FourHomogeneous.Part26

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- FoldGeom -/
section
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V]

/-- Four triangles on the spokes of a square are replaced by four edges.
The endpoints u and v need not be distinct across all the spokes. -/
structure FoldGeom (G H : Frame V) (x y p q u v : Fin 4 → V) : Prop where
  cubic : H.Cubic
  linked : H.Linked 2
  smaller : H.verts.card + 16 = G.verts.card
  verts : ∀ z ∈ G.verts, z ∈ H.verts ∨ (∃ i, z = x i) ∨ (∃ i, z = y i) ∨
    (∃ i, z = p i) ∨ ∃ i, z = q i
  memU : ∀ i, u i ∈ H.verts
  memV : ∀ i, v i ∈ H.verts
  outX : ∀ i, x i ∉ H.verts
  outY : ∀ i, y i ∉ H.verts
  outP : ∀ i, p i ∉ H.verts
  outQ : ∀ i, q i ∉ H.verts
  injX : Function.Injective x
  injY : Function.Injective y
  injP : Function.Injective p
  injQ : Function.Injective q
  xy : ∀ i j, x i ≠ y j
  xp : ∀ i j, x i ≠ p j
  xq : ∀ i j, x i ≠ q j
  yp : ∀ i j, y i ≠ p j
  yq : ∀ i j, y i ≠ q j
  pq : ∀ i j, p i ≠ q j
  nbX : ∀ i, G.nb (x i) = {x (i-1), x (i+1), y i}
  nbY : ∀ i, G.nb (y i) = {x i, p i, q i}
  nbP : ∀ i, G.nb (p i) = {y i, q i, u i}
  nbQ : ∀ i, G.nb (q i) = {y i, p i, v i}
  nbH : ∀ z ∈ H.verts, H.nb z = (G.nb z ∩ H.verts) ∪
    ((univ.filter fun i => u i = z).image v) ∪ ((univ.filter fun i => v i = z).image u)
  edge : ∀ i, v i ∈ H.nb (u i)
  fresh : ∀ i, v i ∉ G.nb (u i)
  uniq : Function.Injective (fun i => ({u i, v i} : Finset V))

end Chroma.Frame
end

/- FoldRestore -/
section
namespace Chroma.Frame.FoldGeom
open Finset FoldColor

variable {V : Type}

private theorem put {f : Fin 4 → V} (hi : Function.Injective f) (X : Ring) (d : V → Hue) :
    ∃ c : V → Hue, (∀ i, c (f i) = X i) ∧ ∀ z, (∀ i, z ≠ f i) → c z = d z := by
  classical
  refine ⟨fun z => if hz : ∃ i, z = f i then X hz.choose else d z,?_,?_⟩
  · intro i
    have h : ∃ j, f i = f j := ⟨i,rfl⟩
    exact (dite_eq_left h).trans (congrArg X (hi h.choose_spec).symm)
  · intro z hz
    exact dite_eq_right (not_exists.mpr hz)

variable [DecidableEq V] {G H : Frame V} {x y p q u v : Fin 4 → V}

/-- Assign four disjoint families of new vertices without touching the folded graph. -/
theorem put_all (h : G.FoldGeom H x y p q u v) (c : V → Hue) (X Y P Q : Ring) :
    ∃ C : V → Hue, (∀ z ∈ H.verts, C z = c z) ∧
    (∀ i, C (x i) = X i) ∧ (∀ i, C (y i) = Y i) ∧
    (∀ i, C (p i) = P i) ∧ (∀ i, C (q i) = Q i) := by
  obtain ⟨c₁,hq,eq₁⟩ := put h.injQ Q c
  obtain ⟨c₂,hp,eq₂⟩ := put h.injP P c₁
  obtain ⟨c₃,hy,eq₃⟩ := put h.injY Y c₂
  obtain ⟨C,hx,eq₄⟩ := put h.injX X c₃
  refine ⟨C,?_,hx,?_,?_,?_⟩
  · intro z hz
    rw [eq₄ _ (fun i e => h.outX i (e ▸ hz)),eq₃ _ (fun i e => h.outY i (e ▸ hz)),
      eq₂ _ (fun i e => h.outP i (e ▸ hz)),eq₁ _ (fun i e => h.outQ i (e ▸ hz))]
  · intro i
    rw [eq₄ _ (fun j => (h.xy j i).symm),hy]
  · intro i
    rw [eq₄ _ (fun j => (h.xp j i).symm),eq₃ _ (fun j => (h.yp j i).symm),hp]
  · intro i
    rw [eq₄ _ (fun j => (h.xq j i).symm),eq₃ _ (fun j => (h.yq j i).symm),
      eq₂ _ (fun j => (h.pq j i).symm),hq]

private theorem at_outer (h : G.FoldGeom H x y p q u v) {z : V} (hz : z ∈ H.verts)
    (w : V) : w ∈ G.nb z ↔ w ∈ G.nb z ∧ w ∈ H.verts ∨
      (∃ i, u i = z ∧ p i = w) ∨ ∃ i, v i = z ∧ q i = w := by
  have nx (i : Fin 4) : z ≠ x i := fun e => h.outX i (e ▸ hz)
  have ny (i : Fin 4) : z ≠ y i := fun e => h.outY i (e ▸ hz)
  have np (i : Fin 4) : z ≠ p i := fun e => h.outP i (e ▸ hz)
  have nq (i : Fin 4) : z ≠ q i := fun e => h.outQ i (e ▸ hz)
  constructor
  · intro hw
    rcases h.verts w (G.sub hw) with h' | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inl ⟨hw,h'⟩
    · rw [G.mem_swap,h.nbX] at hw
      simp [nx,ny] at hw
    · rw [G.mem_swap,h.nbY] at hw
      simp [nx,np,nq] at hw
    · rw [G.mem_swap,h.nbP] at hw
      simp only [mem_insert,mem_singleton,ny,nq,false_or] at hw
      exact Or.inr (Or.inl ⟨i,hw.symm,rfl⟩)
    · rw [G.mem_swap,h.nbQ] at hw
      simp only [mem_insert,mem_singleton,ny,np,false_or] at hw
      exact Or.inr (Or.inr ⟨i,hw.symm,rfl⟩)
  · rintro (⟨hw,_⟩ | ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩)
    · exact hw
    · rw [G.mem_swap,h.nbP]; simp
    · rw [G.mem_swap,h.nbQ]; simp

/-- Each folded edge contributes one neighbour colour at each endpoint,
even when some designated edges have an endpoint in common. -/
theorem outer_image (h : G.FoldGeom H x y p q u v) {z : V} (hz : z ∈ H.verts)
    {C d : V → Hue} (hr : ∀ w ∈ G.nb z, w ∈ H.verts → C w = d w)
    (hp : ∀ i, u i = z → C (p i) = d (v i))
    (hq : ∀ i, v i = z → C (q i) = d (u i)) :
    (G.nb z).image C = (H.nb z).image d := by
  have folded (w : V) : w ∈ H.nb z ↔ w ∈ G.nb z ∧ w ∈ H.verts ∨
      (∃ i, u i = z ∧ v i = w) ∨ ∃ i, v i = z ∧ u i = w := by
    rw [h.nbH z hz]
    simp only [mem_union,mem_image,mem_filter,mem_univ,mem_inter,true_and,or_assoc]
  ext t
  constructor
  · intro ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    rcases (h.at_outer hz w).mp hw with ⟨he,hm⟩ | ⟨i,he,rfl⟩ | ⟨i,he,rfl⟩
    · exact mem_image.mpr ⟨w,(folded w).mpr (Or.inl ⟨he,hm⟩),(hr w he hm).symm⟩
    · exact mem_image.mpr ⟨v i,(folded _).mpr (Or.inr (Or.inl ⟨i,he,rfl⟩)),(hp i he).symm⟩
    · exact mem_image.mpr ⟨u i,(folded _).mpr (Or.inr (Or.inr ⟨i,he,rfl⟩)),(hq i he).symm⟩
  · intro ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    rcases (folded w).mp hw with ⟨he,hm⟩ | ⟨i,he,rfl⟩ | ⟨i,he,rfl⟩
    · exact mem_image.mpr ⟨w,he,hr w he hm⟩
    · exact mem_image.mpr ⟨p i,(h.at_outer hz _).mpr (Or.inr (Or.inl ⟨i,he,rfl⟩)),hp i he⟩
    · exact mem_image.mpr ⟨q i,(h.at_outer hz _).mpr (Or.inr (Or.inr ⟨i,he,rfl⟩)),hq i he⟩

private theorem repair_triple : ∀ x a b d t : Hue, x ≠ a → x ≠ b → x ≠ d → t ≠ x → t ≠ d →
    ({d,a,b} : Finset Hue).card ≠ 2 → Spot x t a b := by
  unfold Spot
  decide +kernel

/-- At a defective vertex the neighbour colours are either all equal or all
different. Changing one to any third colour restores the two-colour rule. -/
theorem repair {c d : V → Hue} {z w : V} (hc : H.Proper c) (hw : w ∈ H.nb z)
    (hz : (H.nb z).card = 3) (ht : ((H.nb z).image c).card ≠ 2)
    (hd : d w ≠ c z) (he : d w ≠ c w) (hs : ∀ r, r ≠ w → d r = c r) :
    c z ∉ (H.nb z).image d ∧ ((H.nb z).image d).card = 2 := by
  have h2 : ((H.nb z).erase w).card = 2 := by rw [card_erase_of_mem hw,hz]
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp h2
  obtain ⟨haw,ha⟩ := mem_erase.mp (show a ∈ (H.nb z).erase w by simp [hab])
  obtain ⟨hbw,hb⟩ := mem_erase.mp (show b ∈ (H.nb z).erase w by simp [hab])
  have hn : H.nb z = {w,a,b} := by rw [← insert_erase hw,hab]
  rw [hn,image_insert,image_insert,image_singleton] at ht ⊢
  rw [hs a haw,hs b hbw]
  exact repair_triple _ _ _ _ _ (hc ha) (hc hb) (hc hw) hd he ht

end Chroma.Frame.FoldGeom
end

/- FoldSwitch -/
section
namespace Chroma.Frame.FoldGeom
open Finset

variable {V : Type} {x y p q u v : Fin 4 → V}

abbrev turnTo (b : Fin 4 → Bool) (u v : Fin 4 → V) (i : Fin 4) :=
  if b i then u i else v i

private theorem turn_inj (b : Fin 4 → Bool) (hp : Function.Injective p)
    (hq : Function.Injective q) (hpq : ∀ i j, p i ≠ q j) :
    Function.Injective (turnTo b p q) := by
  intro i j he
  unfold turnTo at he
  split_ifs at he
  · exact hp he
  · exact (hpq i j he).elim
  · exact (hpq j i he.symm).elim
  · exact hq he

private theorem turn_ne (b : Fin 4 → Bool) (hp : Function.Injective p)
    (hq : Function.Injective q) (hpq : ∀ i j, p i ≠ q j) :
    ∀ i j, turnTo b p q i ≠ turnTo b q p j := by
  intro i j he
  unfold turnTo at he
  split_ifs at he with h₁ h₂ h₃
  · exact hpq i j he
  · exact h₂ (hp he ▸ h₁)
  · exact h₁ (hq he ▸ h₃)
  · exact hpq j i he.symm

variable [DecidableEq V] {G H : Frame V}

private theorem turn_nb (h : G.FoldGeom H x y p q u v) (b : Fin 4 → Bool)
    (z : V) (hz : z ∈ H.verts) : H.nb z = (G.nb z ∩ H.verts) ∪
      ((univ.filter fun i => turnTo b u v i = z).image (turnTo b v u)) ∪
      ((univ.filter fun i => turnTo b v u i = z).image (turnTo b u v)) := by
  ext w
  rw [h.nbH z hz]
  simp only [mem_union,mem_image,mem_filter,mem_univ,true_and,or_assoc,
    ← exists_or]
  refine or_congr_right (exists_congr fun i => ?_)
  cases e : b i <;> simp only [turnTo,e,Bool.false_eq_true,ite_false,ite_true]
  exact or_comm

/-- Choose the endpoint of each designated edge at which a colour can change. -/
theorem switch (h : G.FoldGeom H x y p q u v) (b : Fin 4 → Bool) :
    G.FoldGeom H x y (turnTo b p q) (turnTo b q p) (turnTo b u v) (turnTo b v u) := by
  refine ⟨h.cubic,h.linked,h.smaller,?_,?_,?_,h.outX,h.outY,?_,?_,h.injX,h.injY,
    turn_inj b h.injP h.injQ h.pq,turn_inj b h.injQ h.injP (fun i j => (h.pq j i).symm),
    h.xy,?_,?_,?_,?_,turn_ne b h.injP h.injQ h.pq,h.nbX,?_,?_,?_,h.turn_nb b,?_,?_,?_⟩
  · intro z hz
    rcases h.verts z hz with he | he | he | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
    · refine Or.inr (Or.inr (Or.inr ?_))
      cases e : b i
      · exact Or.inr ⟨i,by simp [turnTo,e]⟩
      · exact Or.inl ⟨i,by simp [turnTo,e]⟩
    · refine Or.inr (Or.inr (Or.inr ?_))
      cases e : b i
      · exact Or.inl ⟨i,by simp [turnTo,e]⟩
      · exact Or.inr ⟨i,by simp [turnTo,e]⟩
  · intro i; unfold turnTo; split <;> first | exact h.memU i | exact h.memV i
  · intro i; unfold turnTo; split <;> first | exact h.memV i | exact h.memU i
  · intro i; unfold turnTo; split <;> first | exact h.outP i | exact h.outQ i
  · intro i; unfold turnTo; split <;> first | exact h.outQ i | exact h.outP i
  · intro i j; unfold turnTo; split <;> first | exact h.xp i j | exact h.xq i j
  · intro i j; unfold turnTo; split <;> first | exact h.xq i j | exact h.xp i j
  · intro i j; unfold turnTo; split <;> first | exact h.yp i j | exact h.yq i j
  · intro i j; unfold turnTo; split <;> first | exact h.yq i j | exact h.yp i j
  · intro i; rw [h.nbY i]; unfold turnTo
    split
    · rfl
    · rw [pair_comm (p i) (q i)]
  · intro i; unfold turnTo; split <;> first | exact h.nbP i | exact h.nbQ i
  · intro i; unfold turnTo; split <;> first | exact h.nbQ i | exact h.nbP i
  · intro i; unfold turnTo; split <;> first | exact h.edge i | exact H.symm (h.edge i)
  · intro i; unfold turnTo; split
    · exact h.fresh i
    · exact fun he => h.fresh i (G.symm he)
  · have e : (fun i => ({turnTo b u v i,turnTo b v u i} : Finset V)) =
        (fun i => ({u i,v i} : Finset V)) := by
      funext i
      unfold turnTo
      split
      · rfl
      · exact pair_comm _ _
    rw [e]
    exact h.uniq

end Chroma.Frame.FoldGeom
end

/- FoldTransfer -/
section
namespace Chroma.Frame.FoldGeom
open Finset FoldColor

variable {V : Type} [DecidableEq V] {G H : Frame V} {x y p q u v : Fin 4 → V}
  {c C : V → Hue} {W : Fin 4 → Prop}

private theorem repaired_outer (h : G.FoldGeom H x y p q u v)
    (hc : H.Proper c) (hr : ∀ z ∈ H.verts, C z = c z)
    (hp : ∀ i, C (p i) ≠ c (u i)) (hq : ∀ i, C (q i) = c (u i))
    (k : Fin 4) (ht : ((H.nb (u k)).image c).card ≠ 2)
    (hk : C (p k) ≠ c (v k))
    (hu : ∀ i, u i = u k → C (p i) ≠ c (v i) → i = k) :
    C (u k) ∉ (G.nb (u k)).image C ∧ ((G.nb (u k)).image C).card = 2 := by
  let d := Function.update c (v k) (C (p k))
  have hd : d (v k) = C (p k) := by simp [d]
  have hs (w : V) (hne : w ≠ v k) : d w = c w := Function.update_of_ne hne _ _
  have he : (G.nb (u k)).image C = (H.nb (u k)).image d := by
    apply h.outer_image (h.memU k)
    · intro w hw hw'
      have hne : w ≠ v k := fun e => h.fresh k (e ▸ hw)
      rw [hr w hw',hs w hne]
    · intro i hi
      by_cases e : i = k
      · subst i; exact hd.symm
      have hv : v i ≠ v k := by
        intro he
        apply e
        exact h.uniq (show ({u i,v i} : Finset V) = {u k,v k} by rw [hi,he])
      rw [hs _ hv]
      exact by_contra fun hn => e (hu i hi hn)
    · intro i hi
      have hv : u i ≠ v k := by
        intro he
        have e : i = k := h.uniq
          (show ({u i,v i} : Finset V) = {u k,v k} by rw [hi,he,pair_comm])
        exact H.ne (h.edge k) (e ▸ he)
      rw [hq,hs _ hv]
  rw [hr _ (h.memU k),he]
  exact repair hc (h.edge k) (h.cubic _ (h.memU k)) ht
    (hd.symm ▸ hp k) (hd.symm ▸ hk) hs

private theorem valid_outer (h : G.FoldGeom H x y p q u v)
    (hc : H.Proper c) (hr : ∀ z ∈ H.verts, C z = c z)
    (hp : ∀ i, C (p i) ≠ c (u i)) (hq : ∀ i, C (q i) = c (u i))
    (hd : ∀ i, W i ↔ C (p i) ≠ c (v i))
    (hb : ∀ z ∈ H.verts, ((H.nb z).image c).card ≠ 2 ↔ ∃ i, W i ∧ u i = z)
    (hu : ∀ i j, W i → W j → u i = u j → i = j)
    (z : V) (hz : z ∈ H.verts) :
    C z ∉ (G.nb z).image C ∧ ((G.nb z).image C).card = 2 := by
  by_cases ht : ((H.nb z).image c).card = 2
  · have he : (G.nb z).image C = (H.nb z).image c := by
      apply h.outer_image hz
      · exact fun w _ hw => hr w hw
      · intro i hi
        exact by_contra fun hn => (hb z hz).mpr ⟨i,(hd i).mpr hn,hi⟩ ht
      · exact fun i _ => hq i
    rw [he,hr z hz]
    refine ⟨?_,ht⟩
    intro hm
    obtain ⟨w,hw,he'⟩ := mem_image.mp hm
    exact hc hw he'.symm
  · obtain ⟨k,hk,rfl⟩ := (hb z hz).mp ht
    exact h.repaired_outer hc hr hp hq k ht ((hd k).mp hk)
      (fun i hi hn => hu i k ((hd i).mpr hn) hk hi)

/-- Lift a proper colouring of the folded graph. Each bad vertex needs
one designated outgoing edge, with no restriction on incoming edges. -/
theorem transfer (h : G.FoldGeom H x y p q u v) (hc : H.Proper c)
    (hb : ∀ z ∈ H.verts, ((H.nb z).image c).card ≠ 2 ↔ ∃ i, W i ∧ u i = z)
    (hu : ∀ i j, W i → W j → u i = u j → i = j)
    (hcy : Cycle (c ∘ u) (c ∘ v) W) : G.Paint := by
  obtain ⟨X,Y,P,hp⟩ := tiles (fun i => hc (h.edge i)) hcy
  obtain ⟨C,hr,ex,ey,ep,eq⟩ := h.put_all c X Y P (c ∘ u)
  have hn (i : Fin 4) : C (p i) ≠ c (u i) := by
    rw [ep]
    intro he
    exact (hp i).1.left.1 (by simp [he])
  have hd (i : Fin 4) : W i ↔ C (p i) ≠ c (v i) := by
    rw [ep]
    exact (hp i).2
  have local_ok (z : V) (hz : z ∈ G.verts) :
      C z ∉ (G.nb z).image C ∧ ((G.nb z).image C).card = 2 := by
    rcases h.verts z hz with hm | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact h.valid_outer hc hr hn eq hd hb hu z hm
    · rw [h.nbX,image_insert,image_insert,image_singleton,ex,ex,ex,ey]
      exact (hp i).1.center
    · rw [h.nbY,image_insert,image_insert,image_singleton,ey,ex,ep,eq]
      exact (hp i).1.tip
    · rw [h.nbP,image_insert,image_insert,image_singleton,ep,ey,eq,hr _ (h.memU i)]
      exact (hp i).1.left
    · rw [h.nbQ,image_insert,image_insert,image_singleton,eq,ey,ep,hr _ (h.memV i)]
      exact (hp i).1.right
  refine ⟨C,?_,fun z hz _ => (local_ok z hz).2⟩
  intro z w hw he
  exact (local_ok z (G.src hw)).1 (mem_image.mpr ⟨w,hw,he.symm⟩)

theorem ordinary_paint (h : G.FoldGeom H x y p q u v) (hc : H.Paint) : G.Paint := by
  obtain ⟨f,hf⟩ := hc
  refine h.transfer (W := fun _ => False) hf.1 ?_ (fun _ _ he => he.elim) ?_
  · intro z hz
    simp [hf.2 z hz (h.cubic z hz)]
  · exact plain_cycle (fun i => hf.1 (h.edge i))

theorem one_defect (h : G.FoldGeom H x y p q u v) (k : Fin 4) (hc : H.Proper c)
    (hb : ∀ z ∈ H.verts, z ≠ u k → ((H.nb z).image c).card = 2) : G.Paint := by
  by_cases he : ((H.nb (u k)).image c).card = 2
  · apply h.ordinary_paint
    refine ⟨c,hc,fun z hz _ => ?_⟩
    by_cases e : z = u k
    · exact e.symm ▸ he
    · exact hb z hz e
  · refine h.transfer (W := fun i => i = k) hc ?_ (fun _ _ hi hj _ => hi.trans hj.symm)
      (single_cycle (fun i => hc (h.edge i)) k)
    intro z hz
    constructor
    · intro hn
      exact ⟨k,rfl,(show z = u k from by_contra fun e => hn (hb z hz e)).symm⟩
    · rintro ⟨i,rfl,rfl⟩
      exact he

end Chroma.Frame.FoldGeom
end

/- FoldFour -/
section
namespace Chroma.Frame.FoldGeom
open Finset FoldColor

variable {V : Type} [DecidableEq V] {G H : Frame V} {x y p q u v : Fin 4 → V}

private theorem four_wide (h : G.FoldGeom H x y p q u v)
    (hk : H.verts.card ≤ 4) (hi : Function.Injective u) : G.Paint := by
  have he : univ.image u = H.verts := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => h.memU i
    · rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]; exact hk
  have repr (z : V) (hz : z ∈ H.verts) : ∃ i, u i = z := by
    obtain ⟨i,_,hiz⟩ := mem_image.mp (he.symm ▸ hz)
    exact ⟨i,hiz⟩
  let c : V → Hue := Function.invFun u
  have hc (i : Fin 4) : c (u i) = i := Function.leftInverse_invFun hi i
  have hj : Set.InjOn c (↑H.verts : Set V) := by
    intro z hz w hw e
    obtain ⟨i,rfl⟩ := repr z hz
    obtain ⟨j,rfl⟩ := repr w hw
    rw [hc,hc] at e
    exact congrArg u e
  have hp : H.Proper c := fun _ _ hw he' => H.ne hw (hj (H.src hw) (H.sub hw) he')
  refine h.transfer (W := fun _ => True) hp ?_ (fun _ _ _ _ e => hi e) (full_cycle _ _)
  intro z hz
  obtain ⟨i,hi'⟩ := repr z hz
  refine iff_of_true ?_ ⟨i,trivial,hi'⟩
  rw [card_image_of_injOn (hj.mono (show ↑(H.nb z) ⊆ (↑H.verts : Set V) from H.nb_sub z)),
    h.cubic z hz]
  decide

/-- In the four-vertex case, orient the four distinct marked edges with
different sources. All four triangular spokes then use the wide rule. -/
theorem small_paint (h : G.FoldGeom H x y p q u v)
    (hk : H.Has kFour) (b : Fin 4 → Bool)
    (hi : Function.Injective (fun i => if b i then u i else v i)) : G.Paint := by
  obtain ⟨f,hf⟩ := hk
  refine (h.switch b).four_wide ?_ hi
  rw [hf.verts]
  exact card_image_le.trans ((card_range _).le.trans (by decide))

end Chroma.Frame.FoldGeom
end

/- FoldOrient -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {x y p q u v : Fin 4 → V}

/-- Any four distinct edges of a simple graph have distinct representatives.
In the tetrahedral case each vertex is chosen exactly once. -/
theorem FoldGeom.orient (h : G.FoldGeom H x y p q u v) :
    ∃ b : Fin 4 → Bool, Function.Injective (fun i => if b i then u i else v i) := by
  let t (i : Fin 4) : Finset V := {u i, v i}
  have he : Function.Injective t := h.uniq
  have hc (s : Finset (Fin 4)) : s.card ≤ (s.biUnion t).card := by
    by_cases hk : 4 ≤ (s.biUnion t).card
    · exact (card_le_univ s).trans ((Fintype.card_fin 4).le.trans hk)
    have hs : s.image t ⊆ powersetCard 2 (s.biUnion t) := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      refine mem_powersetCard.mpr ⟨fun z hz => mem_biUnion.mpr ⟨i,hi,hz⟩,?_⟩
      exact card_pair (H.ne (h.edge i))
    have hi := card_le_card hs
    rw [card_image_of_injective _ he,card_powersetCard] at hi
    exact hi.trans ((by decide : ∀ k : Fin 4, k.val.choose 2 ≤ k.val) ⟨_,Nat.lt_of_not_ge hk⟩)
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hc
  have hb (i : Fin 4) : ∃ b : Bool, (if b then u i else v i) = f i := by
    rcases mem_insert.mp (hm i) with he|he
    · exact ⟨true,he.symm⟩
    exact ⟨false,(mem_singleton.mp he).symm⟩
  choose b hb using hb
  exact ⟨b, (funext hb).symm ▸ hf⟩

end Chroma.Frame
end

/- TriTables -/
section
namespace Chroma.Short

def tri467 : Table := [[1,3],[0,2,4],[1,3,5],[0,2,6],[1,8],[2,7],[3,9],[5,10],[4,9,10],[6,8,10],[7,8,9]]

def tri789 : Table := [[1,3,4],[0,2,5],[1,3,7],[0,2,8],[0,6,9],[1,6],[4,5],[2,10],[3,10],[4,10],[7,8,9]]

def tri78x : Table := [[1,3,4],[0,2,5],[1,3,7],[0,2,8],[0,6],[1,6],[4,5,9],[2,10],[3,10],[6,10],[7,8,9]]

def tri79x : Table := [[1,3,4],[0,2,5],[1,3,7],[0,2],[0,6,8],[1,6],[4,5,9],[2,10],[4,10],[6,10],[7,8,9]]

def tri89x : Table := [[1,3,4],[0,2,5],[1,3],[0,2,7],[0,6,8],[1,6],[4,5,9],[3,10],[4,10],[6,10],[7,8,9]]

def triSplit : List Table := [tri467,tri789,tri78x,tri79x,tri89x]

end Chroma.Short
end

/- ITri -/
section
namespace Chroma.Short
open Mix Mix.Tile

def tri467Book : Book := ⟨52,52,
  30005513208264369986097265313926777189738949762703276207984745139416918448715140615961726059061825143158644864322828724503179423541751301888440994668655664318357478451564884229540286347633101978649259942585474595135557382585317742922255693874418908422455094018422335579541564548560159945786986773962296784927572356475814208561574986542787953721168761920603701996221997638663942099724815189018139104500511506086236892933323937046295183039729883018263174309466272989571679292609924336741493844678428715598484429741885358857298329384159880064555619208346040659790692250929099033537891253441711501775708223749603261191516496377134308674791774999520846405616411080492113147746107745354923143625656396666795795041710942571484707500192194411055641849400764966473025359623879024795561719000011378028896921645197438162811905816562093754122913154021948598291160910799458130779475640849494772880419946625886906122488840370725435992642119870804708⟩

theorem tri467_ready : Ready tri467 (![0,7,4,5,6] : Fin 5 → ℕ) := by decide +kernel
theorem tri467_good : tri467Book.good tri467 (![0,7,4,5,6] : Fin 5 → ℕ) = true := by
  decide +kernel
theorem tri467_direct : tri467Book.direct (0 : Fin 5) 1 = true := by decide +kernel

theorem tri467_distinct : Distinct tri467 :=
  Book.distinct tri467_ready tri467_good (by decide) tri467_direct

def tri789Book : Book := ⟨46,46,
  20959186926648784500542356068822490415676594472305050886560787133475419052067052029881532379728194367058238436975979054888494584230792241023659196612819092306547327557228294767511613154067770101480306922236369265462009036627114560637384794072120930898319854029163822484064753904646866420123704579992998065702954933545382327391972969480581398447317694394410959200203487649095843949313811935733813312838568365136910519664114904125178695919523769274263038668180580593091308915742117227008793863376832675979767087248655940108913351711328307425255150807659643444360075142140360094926343466877047639535771295039564968772502362844997691148374458468216914856746117932703068515009505439774947121973243126648667370522375312174600642190128502855974601078430239579622194077571709100834275991673178480678271004619240106849688885241072306148⟩

theorem tri789_ready : Ready tri789 (![5,6,7,8,9] : Fin 5 → ℕ) := by decide +kernel
theorem tri789_good : tri789Book.good tri789 (![5,6,7,8,9] : Fin 5 → ℕ) = true := by
  decide +kernel
theorem tri789_direct : tri789Book.direct (0 : Fin 5) 1 = true := by decide +kernel

theorem tri789_distinct : Distinct tri789 :=
  Book.distinct tri789_ready tri789_good (by decide) tri789_direct

def tri78xBook : Book := ⟨47,47,
  44190637870883934977308263969186113889848524958728029456770729513383457567557118363775696209699862900448511361956494685295127950187145064857457411995673505887019617889824871759438799931018313577138871525661825377344877461753301999808902181730064763057205197274220398723798586732747799817851766604743881851134322847733130423433735344441580062850498989149804013514761891209623253421781230965018712608317076893146363983136204569259399451828206970567758597815847790502003227423467801690665795052507949218336698431647251195725019721320150723794546924355349652049019183960377253666899986304581125606968827247329310316938923126037011551206170906517845757324597140062966700447513639672365410214553699413668648271744249162990040355225778215700705187617395357367333510956022815673685047397905956371074615205924684421808308985340760107655287214192044942308⟩

theorem tri78x_ready : Ready tri78x (![4,5,7,8,9] : Fin 5 → ℕ) := by decide +kernel
theorem tri78x_good : tri78xBook.good tri78x (![4,5,7,8,9] : Fin 5 → ℕ) = true := by
  decide +kernel
theorem tri78x_direct : tri78xBook.direct (0 : Fin 5) 1 = true := by decide +kernel

theorem tri78x_distinct : Distinct tri78x :=
  Book.distinct tri78x_ready tri78x_good (by decide) tri78x_direct

def tri79xBook : Book := ⟨46,46,
  38750325998659964707960909865601365087866516497548697534985472658237459230911934653951061079326565957264844453359306641054003479982791127686073866263897937441368202214352933099075635821193781639135847698375370603230463091129208390087437671528751103635459398342850006715217609262652116227399820114691547781843871831913220290590303664744084114475015839055433923599277879029863295850536683360844470674930476647788714153261960349411624704095398856440977535367782513737008270234161877934500749084416307569903204032894323354019971490976720497228557182608988169444077716480020607924975271448906843178821844439632318506357538069271553699938348405768620092177502962222903449257337789591103542778322426425429824430221184311496660078955399310149883958685863489479960774877102749138672786001282607262598198924342392385709853043242788796900⟩

theorem tri79x_ready : Ready tri79x (![3,5,7,8,9] : Fin 5 → ℕ) := by decide +kernel
theorem tri79x_good : tri79xBook.good tri79x (![3,5,7,8,9] : Fin 5 → ℕ) = true := by
  decide +kernel
theorem tri79x_direct : tri79xBook.direct (0 : Fin 5) 1 = true := by decide +kernel

theorem tri79x_distinct : Distinct tri79x :=
  Book.distinct tri79x_ready tri79x_good (by decide) tri79x_direct

def tri89xBook : Book := ⟨46,46,
  20295146012033580799671976489654729278176667032279322421566250606018404573464429781544461825575242504474796058394816099131726297380007507649543040670008092948030241386955280138866811982597323662609075400851847574637971300897033896887125208430770005309627596766635875446627021781443895527518358622357297793792742829851909373367362319396945440115648694165712168611902909285136669596593782894757024304227588451929825303099522456430113276930339438378959895192847237043622975691509846974595135902520872146777055352915840969984865006106409478240905591782642915584694082934073736755142965478607216924003515126002682292761843272599545200560874626561231556562968418062473048222492977723783178939835721534912683736409110431600669534499604905085076452643345229024760323036567532877529072031001212279438281472349767127252238365369457021924⟩

theorem tri89x_ready : Ready tri89x (![2,5,7,8,9] : Fin 5 → ℕ) := by decide +kernel
theorem tri89x_good : tri89xBook.good tri89x (![2,5,7,8,9] : Fin 5 → ℕ) = true := by
  decide +kernel
theorem tri89x_direct : tri89xBook.direct (0 : Fin 5) 1 = true := by decide +kernel

theorem tri89x_distinct : Distinct tri89x :=
  Book.distinct tri89x_ready tri89x_good (by decide) tri89x_direct

theorem triSplit_distinct : ∀ s ∈ triSplit, Distinct s := by
  simp only [triSplit,List.forall_mem_cons]
  exact ⟨tri467_distinct,tri789_distinct,tri78x_distinct,tri79x_distinct,tri89x_distinct,by simp⟩

end Chroma.Short
end

/- FirstEven -/
section
/-! A longest path in a finite cubic frame has an even circuit through its first vertex. -/
namespace Chroma.Frame
open Finset Chroma.OS
variable {V : Type} {G : Frame V} {n : ℕ} {v : ℕ → V}

namespace FirstEven

structure Spine (G : Frame V) (n : ℕ) (v : ℕ → V) : Prop where
  pos : 0 < n
  mem : ∀ i < n, v i ∈ G.verts
  inj : Set.InjOn v (↑(range n) : Set ℕ)
  step : ∀ i, i + 1 < n → v (i + 1) ∈ G.nb (v i)

theorem Spine.extend (p : Spine G n v) {x : V} (hx : x ∈ G.nb (v 0))
    (fresh : ∀ i < n, v i ≠ x) : Spine G (n + 1) (fun i => Nat.casesOn i x v) := by
  refine ⟨Nat.succ_pos _,?_,?_,?_⟩
  · rintro (_|i) hi
    · exact G.sub hx
    exact p.mem i (Nat.lt_of_succ_lt_succ hi)
  · intro i hi j hj he
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    cases i <;> cases j
    · rfl
    · exact (fresh _ (Nat.lt_of_succ_lt_succ b) he.symm).elim
    · exact (fresh _ (Nat.lt_of_succ_lt_succ a) he).elim
    exact congrArg Nat.succ (p.inj (mem_range.mpr (Nat.lt_of_succ_lt_succ a))
      (mem_range.mpr (Nat.lt_of_succ_lt_succ b)) he)
  · rintro (_|i) hi
    · exact G.symm hx
    exact p.step i (Nat.lt_of_succ_lt_succ hi)

theorem Spine.bound (p : Spine G n v) : n ≤ G.verts.card := by
  classical
  have hs : (range n).image v ⊆ G.verts := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact p.mem i (mem_range.mp hi)
  simpa only [card_image_of_injOn p.inj,card_range] using card_le_card hs

theorem longest (hne : G.verts.Nonempty) :
    ∃ n v, Spine G n v ∧ ∀ x ∈ G.nb (v 0), ∃ i < n, v i = x := by
  classical
  obtain ⟨r,hr⟩ := hne
  let S := (range (G.verts.card + 1)).filter (fun m => ∃ w, Spine G m w)
  have mem {m : ℕ} {w : ℕ → V} (p : Spine G m w) : m ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le p.bound),w,p⟩
  have p : Spine G 1 (fun _ => r) := by
    refine ⟨by decide,fun _ _ => hr,?_,fun i hi => by omega⟩
    intro i hi j hj _
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  have hs : S.Nonempty := ⟨1,mem p⟩
  obtain ⟨v,hv⟩ := (mem_filter.mp (S.max'_mem hs)).2
  refine ⟨_,v,hv,?_⟩
  intro x hx
  by_contra! fresh
  exact (Nat.not_succ_le_self _) (S.le_max' _ (mem (hv.extend hx fresh)))

theorem Spine.close (p : Spine G n v) {i j : ℕ} (hi : i < n) (hj : j < n)
    (ij : i < j) (ei : v i ∈ G.nb (v 0)) (ej : v j ∈ G.nb (v 0)) :
    G.HasCircuit (j - i + 2) := by
  have hpos : 0 < i := Nat.pos_of_ne_zero fun e => G.ne ei (congrArg v e.symm)
  let k (t : ℕ) := if t = 0 then 0 else i + t - 1
  have hk (t : ℕ) (ht : t < j - i + 2) : k t < n := by
    unfold k
    split <;> omega
  refine ⟨v ∘ k,by omega,?_,?_⟩
  · intro s hs t ht he
    have eq := p.inj (mem_range.mpr (hk s (mem_range.mp hs)))
      (mem_range.mpr (hk t (mem_range.mp ht))) he
    unfold k at eq
    split at eq <;> split at eq <;> omega
  intro t ht
  simp only [Function.comp_apply,roll]
  by_cases h0 : t = 0
  · subst t
    rw [ite_eq_left (by omega),show k 1 = i by simp [k],show k 0 = 0 by rfl]
    exact ei
  split
  · rw [show k (t+1) = k t + 1 by unfold k; split_ifs <;> omega]
    apply p.step
    unfold k
    split <;> omega
  rw [show k t = j by unfold k; split <;> omega,show k 0 = 0 by rfl]
  exact G.symm ej

theorem Spine.pair (p : Spine G n v) {i j : ℕ} (hi : i < n) (hj : j < n)
    (ei : v i ∈ G.nb (v 0)) (ej : v j ∈ G.nb (v 0)) (hne : v i ≠ v j)
    (he : i % 2 = j % 2) : ∃ m, m % 2 = 0 ∧ G.HasCircuit m := by
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => hne (congrArg v e)) with h|h
  · exact ⟨_,by omega,p.close hi hj h ei ej⟩
  exact ⟨_,by omega,p.close hj hi h ej ei⟩

theorem exists_even (hc : G.Cubic) (hne : G.verts.Nonempty) :
    ∃ m, m % 2 = 0 ∧ G.HasCircuit m := by
  classical
  obtain ⟨n,v,p,l⟩ := longest hne
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp (hc _ (p.mem 0 p.pos))
  have ea : a ∈ G.nb (v 0) := by simp [eq]
  have eb : b ∈ G.nb (v 0) := by simp [eq]
  have ec : c ∈ G.nb (v 0) := by simp [eq]
  obtain ⟨i,hi,rfl⟩ := l a ea
  obtain ⟨j,hj,rfl⟩ := l b eb
  obtain ⟨k,hk,rfl⟩ := l c ec
  by_cases ij : i % 2 = j % 2
  · exact p.pair hi hj ea eb ab ij
  by_cases ik : i % 2 = k % 2
  · exact p.pair hi hk ea ec ac ik
  exact p.pair hj hk eb ec bc (by omega)

end FirstEven

variable [DecidableEq V]

theorem LongStage.shortest (h : G.LongStage) :
    ∃ n : ℕ, 8 ≤ n ∧ n % 2 = 0 ∧ G.HasCircuit n ∧
      ∀ m < n, m % 2 = 0 → ¬ G.HasCircuit m := by
  classical
  have he := FirstEven.exists_even h.cubic (card_pos.mp ((by decide : 0 < 22).trans_le h.many))
  obtain ⟨hn,hc⟩ := Nat.find_spec he
  refine ⟨Nat.find he,?_,hn,hc,fun m hm hme hmc => Nat.find_min he hm ⟨hme,hmc⟩⟩
  have h4 : Nat.find he ≠ 4 := fun e => h.four_free (e ▸ hc)
  have h6 : Nat.find he ≠ 6 := fun e => h.six_free (e ▸ hc)
  obtain ⟨v,hv⟩ := hc
  have := hv.size
  omega

end Chroma.Frame
end

/- SqPatch -/
section
/-! Counting induced patches one vertex at a time. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {a b p q w : V}
  {S : Finset V} {n k : ℕ}

structure SqPatch (G : Frame V) (S : Finset V) (n k : ℕ) : Prop where
  sub : S ⊆ G.verts
  size : S.card = n
  cut : G.cross S = k

structure SqTip (G : Frame V) (S : Finset V) (a p : V) : Prop where
  root : a ∈ S
  adj : p ∈ G.nb a
  out : p ∉ S
  only : ∀ {x}, x ∈ S → x ∈ G.nb p → x = a

namespace SqTip
variable (t : G.SqTip S a p)
include t

omit [DecidableEq V] in
theorem edge : a ∈ G.nb p := G.symm t.adj

theorem inter : G.nb p ∩ S = {a} := by
  ext x
  rw [mem_inter,mem_singleton]
  exact ⟨fun h => t.only h.2 h.1, by rintro rfl; exact ⟨t.edge,t.root⟩⟩

omit [DecidableEq V] in
theorem not_of_mem (hb : b ∈ S) : b ≠ p := fun e => t.out (e ▸ hb)

omit [DecidableEq V] in
theorem fresh (u : G.SqTip S b q) (e : a ≠ b) : p ≠ q := by
  rintro rfl
  exact e (u.only t.root t.edge)

omit [DecidableEq V] in
theorem other_out (hw : w ∈ G.nb p) (hne : w ≠ a) : w ∉ S :=
  fun e => hne (t.only e hw)

theorem away (hne : p ≠ q) (no : q ∉ G.nb p) : G.SqTip (insert q S) a p := by
  refine ⟨mem_insert_of_mem t.root,t.adj,fun h => (mem_insert.mp h).elim hne t.out,?_⟩
  intro x hx he
  exact t.only ((mem_insert.mp hx).resolve_left (fun e => no (e ▸ he))) he

omit t in
theorem beyond (hw : w ∈ G.nb p) (hout : w ∉ S) (only : ∀ x ∈ S, w ∉ G.nb x) :
    G.SqTip (insert p S) p w := by
  refine ⟨mem_insert_self ..,hw,fun h => (mem_insert.mp h).elim (G.ne hw).symm hout,?_⟩
  intro x hx he
  exact (mem_insert.mp hx).resolve_right (fun e => only x e (G.symm he))

theorem toPair (hg : G.Cubic) : ∃ u v, u ≠ v ∧ G.nb p = {a,u,v} := by
  have hcard : ((G.nb p).erase a).card = 2 := by
    rw [card_erase_of_mem t.edge,hg p (G.sub t.adj)]
  obtain ⟨u,v,huv,e⟩ := card_eq_two.mp hcard
  exact ⟨u,v,huv,by rw [← e,insert_erase t.edge]⟩

end SqTip

namespace SqPatch
variable (P : G.SqPatch S n k)
include P

theorem rise (hc : G.Cubic) (t : G.SqTip S a p) :
    G.SqPatch (insert p S) (n+1) (k+1) := by
  refine ⟨insert_subset (G.sub t.adj) P.sub,by rw [card_insert_of_notMem t.out,P.size],?_⟩
  have h := G.cross_insert_balance P.sub (G.sub t.adj) t.out
  rw [t.inter,card_singleton,P.cut,hc p (G.sub t.adj)] at h
  omega

theorem join (hc : G.Cubic) (t : G.SqTip S a p) (u : G.SqTip S b q) (he : q ∈ G.nb p) :
    G.SqPatch (insert q (insert p S)) (n+2) k := by
  have e : q ∉ insert p S := fun h => (mem_insert.mp h).elim (G.ne he).symm u.out
  have R := P.rise hc t
  refine ⟨insert_subset (G.sub he) R.sub,by rw [card_insert_of_notMem e,R.size],?_⟩
  have h := G.cross_insert_balance R.sub (G.sub he) e
  have er : G.nb q ∩ insert p S = {p,b} := by
    rw [inter_insert_of_mem (G.symm he),u.inter]
  rw [er,card_pair (t.not_of_mem u.root).symm,R.cut,hc q (G.sub he)] at h
  omega

theorem tip (hg : G.High) (h : n = 4 ∧ k = 4 ∨ 6 ≤ n ∧ n ≤ 11 ∧ k = 5)
    (ha : a ∈ S) (hp : p ∈ G.nb a) (hout : p ∉ S) : G.SqTip S a p := by
  refine ⟨ha,hp,hout,?_⟩
  intro x hx e
  by_contra he
  have hx' : x ∈ G.nb p ∩ S := mem_inter.mpr ⟨e,hx⟩
  have ha' : a ∈ G.nb p ∩ S := mem_inter.mpr ⟨G.symm hp,ha⟩
  have := one_lt_card_iff.mpr ⟨x,a,hx',ha',he⟩
  have hsub := insert_subset (G.sub hp) P.sub
  have hc := G.cross_insert_balance P.sub (G.sub hp) hout
  rw [P.cut,hg.cubic p (G.sub hp)] at hc
  have hs := card_insert_of_notMem hout
  rw [P.size] at hs
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2,h3⟩
  · have := card_sdiff_add_card_eq_card hsub
    have := hg.size
    have := hg.three _ hsub (by omega) (by omega)
    omega
  have := hg.tight _ hsub (by omega) (by omega)
  omega

theorem miss (hg : G.High) (hn : n = 4) (hk : k = 4)
    (t : G.SqTip S a p) (u : G.SqTip S b q) : q ∉ G.nb p := by
  intro he
  have T := P.join hg.cubic t u he
  have h := hg.tight _ T.sub (by rw [T.size,hn]) (by rw [T.size,hn]; decide)
  rw [T.cut,hk] at h
  contradiction

end SqPatch
end Chroma.Frame
end

/- SqBase -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {a b c d p q r s : V}

private theorem sq_edges (h : G.High) (ab : b ∈ G.nb a) (bc : c ∈ G.nb b)
    (cd : d ∈ G.nb c) (da : a ∈ G.nb d) (ac : a ≠ c) (bd : b ≠ d) :
    G.SqPatch {a,b,c,d} 4 4 ∧
      ∀ x ∈ ({a,b,c,d} : Finset V), ∃ y ∈ G.nb x, y ∉ ({a,b,c,d} : Finset V) := by
  let S : Finset V := {a,b,c,d}
  have hsub : S ⊆ G.verts := insert_subset (G.src ab) (insert_subset (G.src bc)
    (insert_subset (G.src cd) (singleton_subset_iff.mpr (G.src da))))
  have hs : S.card = 4 := by
    unfold S
    rw [card_insert_of_notMem (by simp [G.ne ab,ac,(G.ne da).symm]),
      card_insert_of_notMem (by simp [G.ne bc,bd]),card_pair (G.ne cd)]
  have hl : 4 ≤ G.cross S := by
    have := card_sdiff_add_card_eq_card hsub
    have := h.size
    exact h.three S hsub hs.ge (by omega)
  have upper (x : V) (hx : x ∈ S) : (G.nb x \ S).card ≤ 1 := by
    have htwo : 1 < (G.nb x ∩ S).card := by
      simp only [S,mem_insert,mem_singleton] at hx
      apply one_lt_card_iff.mpr
      rcases hx with rfl|rfl|rfl|rfl
      · exact ⟨b,d,mem_inter.mpr ⟨ab,by simp [S]⟩,mem_inter.mpr ⟨G.symm da,by simp [S]⟩,bd⟩
      · exact ⟨a,c,mem_inter.mpr ⟨G.symm ab,by simp [S]⟩,mem_inter.mpr ⟨bc,by simp [S]⟩,ac⟩
      · exact ⟨b,d,mem_inter.mpr ⟨G.symm bc,by simp [S]⟩,mem_inter.mpr ⟨cd,by simp [S]⟩,bd⟩
      · exact ⟨a,c,mem_inter.mpr ⟨da,by simp [S]⟩,mem_inter.mpr ⟨G.symm cd,by simp [S]⟩,ac⟩
    have := G.bound x
    have := card_sdiff_add_card_inter (G.nb x) S
    omega
  have total : (∑ _ ∈ S, 1 : ℕ) = 4 := by simp [hs]
  refine ⟨⟨hsub,hs,le_antisymm ((sum_le_sum upper).trans total.le) hl⟩,?_⟩
  intro x hx
  have hne : (G.nb x \ S).Nonempty := by
    apply card_pos.mp
    by_contra! hn
    have hf : G.cross S < ∑ _ ∈ S, 1 := sum_lt_sum upper ⟨x,hx,by omega⟩
    exact hl.not_gt (hf.trans_eq total)
  obtain ⟨y,hy⟩ := hne
  exact ⟨y,mem_sdiff.mp hy⟩

theorem High.square (h : G.High) (h4 : G.HasCircuit 4) :
    ∃ a b c d p q r s, G.Sq a b c d p q r s := by
  obtain ⟨f,hf⟩ := h4
  have ab : f 1 ∈ G.nb (f 0) := hf.edge 0 (by decide)
  have bc : f 2 ∈ G.nb (f 1) := hf.edge 1 (by decide)
  have cd : f 3 ∈ G.nb (f 2) := hf.edge 2 (by decide)
  have da : f 0 ∈ G.nb (f 3) := hf.edge 3 (by decide)
  have ac : f 0 ≠ f 2 := fun e => (by decide : (0 : ℕ) ≠ 2)
    (hf.inj (mem_range.mpr (by decide)) (mem_range.mpr (by decide)) e)
  have bd : f 1 ≠ f 3 := fun e => (by decide : (1 : ℕ) ≠ 3)
    (hf.inj (mem_range.mpr (by decide)) (mem_range.mpr (by decide)) e)
  have hm := (sq_edges h ab bc cd da ac bd).2
  obtain ⟨p,hp,op⟩ := hm (f 0) (by simp)
  obtain ⟨q,hq,oq⟩ := hm (f 1) (by simp)
  obtain ⟨r,hr,orr⟩ := hm (f 2) (by simp)
  obtain ⟨s,hs,os⟩ := hm (f 3) (by simp)
  exact ⟨_,_,_,_,_,_,_,_,h,ab,bc,cd,da,ac,bd,hp,hq,hr,hs,op,oq,orr,os⟩

namespace Sq
variable (h : G.Sq a b c d p q r s)
include h

theorem patch : G.SqPatch {a,b,c,d} 4 4 :=
  (sq_edges h.toHigh h.ab h.bc h.cd h.da h.ac h.bd).1

theorem tipP : G.SqTip {a,b,c,d} a p :=
  h.patch.tip h.toHigh (by decide) (by simp) h.ap h.outP

theorem tipQ : G.SqTip {a,b,c,d} b q :=
  h.patch.tip h.toHigh (by decide) (by simp) h.bq h.outQ

theorem tipR : G.SqTip {a,b,c,d} c r :=
  h.patch.tip h.toHigh (by decide) (by simp) h.cr h.outR

theorem tipS : G.SqTip {a,b,c,d} d s :=
  h.patch.tip h.toHigh (by decide) (by simp) h.ds h.outS

theorem nePQ : p ≠ q := h.tipP.fresh h.tipQ (G.ne h.ab)
theorem nePR : p ≠ r := h.tipP.fresh h.tipR h.ac
theorem nePS : p ≠ s := h.turn.turn.turn.nePQ.symm
theorem neQR : q ≠ r := h.turn.nePQ
theorem neQS : q ≠ s := h.turn.nePR
theorem neRS : r ≠ s := h.turn.turn.nePQ

theorem missPQ : q ∉ G.nb p := h.patch.miss h.toHigh rfl rfl h.tipP h.tipQ
theorem missPR : r ∉ G.nb p := h.patch.miss h.toHigh rfl rfl h.tipP h.tipR
theorem missPS : s ∉ G.nb p := h.patch.miss h.toHigh rfl rfl h.tipP h.tipS
theorem missQR : r ∉ G.nb q := h.turn.missPQ
theorem missQS : s ∉ G.nb q := h.turn.missPR
theorem missRS : s ∉ G.nb r := h.turn.turn.missPQ

theorem nba : G.nb a = {b,d,p} := by
  have hb := h.tipP.not_of_mem h.tipQ.root
  have hd := h.tipP.not_of_mem h.tipS.root
  symm
  apply eq_of_subset_of_card_le (insert_subset h.ab
    (insert_subset (G.symm h.da) (singleton_subset_iff.mpr h.ap)))
  rw [card_insert_of_notMem (by simp [h.bd,hb]),card_pair hd]
  exact G.bound _

theorem nbb : G.nb b = {c,a,q} := h.turn.nba
theorem nbc : G.nb c = {d,b,r} := h.turn.turn.nba
theorem nbd : G.nb d = {a,c,s} := h.turn.turn.turn.nba

theorem nbp : G.nb p ∩ {a,b,c,d} = {a} := h.tipP.inter

theorem nodup : [a,b,c,d,p,q,r,s].Nodup := by
  change ([a,b,c,d] ++ [p,q,r,s]).Nodup
  refine List.nodup_append.mpr ⟨by simp [G.ne h.ab,h.ac,(G.ne h.da).symm,G.ne h.bc,h.bd,G.ne h.cd],
    by simp [h.nePQ,h.nePR,h.nePS,h.neQR,h.neQS,h.neRS],?_⟩
  intro x hx
  have hx' : x ∈ ({a,b,c,d} : Finset V) := by simpa using hx
  simp [h.tipP.not_of_mem hx',h.tipQ.not_of_mem hx',h.tipR.not_of_mem hx',h.tipS.not_of_mem hx']

end Sq
end Chroma.Frame
end

/- SqRows -/
section
/-! An exhaustive list of vertex names and the displayed edges suffice
once the patch has the prescribed number of outgoing edges. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {n k : ℕ} {v : ℕ → V} {s : Table}

def sqLine (G : Frame V) (v : ℕ → V) (i : ℕ) : List ℕ → Prop
  | [] => True
  | j :: l => v j ∈ G.nb (v i) ∧ G.sqLine v i l

def sqRows (G : Frame V) (v : ℕ → V) (k : ℕ) : Table → Prop
  | [] => True
  | l :: t => G.sqLine v k l ∧ G.sqRows v (k+1) t

private theorem sqLine_sub {l : List ℕ} (h : G.sqLine v k l) :
    l.toFinset.image v ⊆ G.nb (v k) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.toFinset_cons,image_insert]
    exact insert_subset h.1 (ih h.2)

private theorem sqRows_sub (h : G.sqRows v k s) (i : ℕ) (hi : i < s.length) :
    (typed s i).image v ⊆ G.nb (v (k+i)) := by
  induction s generalizing i k with
  | nil => simp at hi
  | cons l s ih =>
    cases i with
    | zero => exact sqLine_sub h.1
    | succ i =>
      rw [show k + i.succ = k + 1 + i by omega]
      exact ih h.2 i (Nat.lt_of_succ_lt_succ hi)

theorem SqPatch.has (P : G.SqPatch S n k) (hc : G.Cubic) (s : Table) (L : List V) (a : V)
    (hn : n = s.length) (hw : WellFormed s) (hl : L.length = s.length)
    (hm : (∑ i ∈ range s.length, (typed s i).card) + k = 3*n)
    (hs : L.toFinset = S) (hr : G.sqRows (fun i => L.getD i a) 0 s) :
    (G.restrict S).Has s := by
  let f := fun i => L.getD i a
  have hv : S = (range s.length).image f := by
    rw [← hs,← hl]
    ext x
    rw [List.mem_toFinset,List.mem_iff_getElem,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,mem_range.mpr hi,List.getD_eq_getElem _ _ hi⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨i,mem_range.mp hi,(List.getD_eq_getElem _ _ (mem_range.mp hi)).symm⟩
  have hn' : (G.restrict S).verts.card = n := by rw [G.restrict_verts P.sub,P.size]
  refine ⟨f,models_of_mass hw (hn'.trans hn) ?_ ((G.restrict_verts P.sub).trans hv) ?_⟩
  · have h := (G.restrict S).mass_holes
    rw [G.holes_restrict P.sub,hc.boundary P.sub,P.cut,hn'] at h
    exact Nat.add_right_cancel (h.trans hm.symm)
  intro i hi x hx
  have hg : (typed s i).image f ⊆ G.nb (f i) := by
    simpa only [Nat.zero_add] using sqRows_sub hr i hi
  have hmem : ∀ j ∈ range s.length, f j ∈ S :=
    fun j hj => hv.symm ▸ mem_image_of_mem f hj
  refine G.restrict_mem.mpr ⟨hmem i (mem_range.mpr hi),hg hx,?_⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact hmem j (hw i hi hj)

end Chroma.Frame
end

/- SqPort -/
section
/-! For the square reduction it suffices that each complementary shore
is 2-regular. Two attachments to an existing shore save one cut edge. -/
namespace Chroma.Frame.SqPort
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S T U : Finset V}
  {n k : ℕ} {a p x y : V}

structure Size (G : Frame V) (S : Finset V) (n k : ℕ) : Prop where
  sub : S ⊆ G.verts
  count : S.card = n
  cut : G.cross S ≤ k

def Double (G : Frame V) (S : Finset V) (x : V) : Prop :=
  x ∉ S ∧ 1 < (G.nb x ∩ S).card

def Two (G : Frame V) (S : Finset V) : Prop :=
  ∀ x ∈ G.verts \ S, (G.nb x ∩ (G.verts \ S)).card = 2

theorem Size.grow (h : Size G S n k) (he : x ∈ G.nb a) (ha : a ∈ S) (hx : x ∉ S) :
    Size G (insert x S) (n+1) (k+1) := by
  refine ⟨insert_subset (G.sub he) h.sub,by rw [card_insert_of_notMem hx,h.count],?_⟩
  have := G.cross_insert_balance h.sub (G.sub he) hx
  have := card_pos.mpr (show (G.nb x ∩ S).Nonempty from ⟨a,mem_inter.mpr ⟨G.symm he,ha⟩⟩)
  have := G.bound x
  have := h.cut
  omega

theorem Double.mem (h : Double G S x) : x ∈ G.verts := by
  obtain ⟨u,_,hu,_,_⟩ := one_lt_card_iff.mp h.2
  exact G.src (mem_inter.mp hu).1

theorem Size.pair (h : Size G S n k) (hx : Double G S x) (hy : Double G S y)
    (hne : x ≠ y) :
    Size G (insert y (insert x S)) (n+2) (k-2) ∧
      (y ∈ G.nb x → G.cross (insert y (insert x S)) + 4 ≤ k) := by
  have oy : y ∉ insert x S := fun e => (mem_insert.mp e).elim hne.symm hy.1
  have sm := insert_subset hx.mem h.sub
  have h₁ := G.cross_insert_balance h.sub hx.mem hx.1
  have h₂ := G.cross_insert_balance sm hy.mem oy
  have := h.cut
  have := G.bound x
  have := G.bound y
  have := hx.2
  have := hy.2
  refine ⟨⟨insert_subset hy.mem sm,by rw [card_insert_of_notMem oy,
    card_insert_of_notMem hx.1,h.count],?_⟩,?_⟩
  · have := card_le_card (inter_subset_inter (Subset.refl (G.nb y)) (subset_insert x S))
    omega
  intro he
  rw [inter_insert_of_mem (G.symm he),card_insert_of_notMem
    (fun e => hx.1 (mem_inter.mp e).2)] at h₂
  omega

theorem Two.one (h : Two G S) (hc : G.Cubic) (hx : x ∈ G.verts \ S) :
    ∃ z, G.nb x ∩ S = {z} := by
  apply card_eq_one.mp
  have hv := h x hx
  rw [← inter_sdiff_assoc,inter_eq_left.mpr (G.nb_sub x)] at hv
  have := card_sdiff_add_card_inter (G.nb x) S
  have := hc x (mem_sdiff.mp hx).1
  omega

/-- A shared vertex receives the same number of edges from the two
differences. A neighbour in one difference forces one in the other. -/
theorem Two.next (h : Two G S) (g : Two G U) (hc : G.Cubic)
    (hp : p ∈ G.verts \ S) (hx : x ∈ G.verts \ S) (he : x ∈ G.nb p)
    (hxU : x ∈ U) (hxT : x ∈ T) (hn : y ∉ G.nb x)
    (hf : ∀ w, w ∉ S → w ≠ p → w ≠ x → w ≠ y → w ∉ U ∧ w ∉ T)
    (hS : S ⊆ T ∪ U) :
    ∃ w, Double G T w ∧ G.nb w ∩ U = {x} := by
  have hm := mem_inter.mpr ⟨G.symm he,hp⟩
  have nh : ((G.nb x ∩ (G.verts \ S)).erase p).card = 1 := by
    rw [card_erase_of_mem hm,h x hx]
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((G.nb x ∩ (G.verts \ S)).erase p).card by omega)
  obtain ⟨hwp,hw'⟩ := mem_erase.mp hw
  obtain ⟨ew,mw⟩ := mem_inter.mp hw'
  obtain ⟨ow,ot⟩ := hf w (mem_sdiff.mp mw).2 hwp (G.ne ew).symm (fun e => hn (e ▸ ew))
  obtain ⟨t,ht⟩ := g.one hc (mem_sdiff.mpr ⟨G.sub ew,ow⟩)
  have ex : x ∈ G.nb w ∩ U := mem_inter.mpr ⟨G.symm ew,hxU⟩
  rw [ht,mem_singleton] at ex
  subst t
  obtain ⟨z,hz⟩ := h.one hc mw
  have mz := mem_inter.mp (show z ∈ G.nb w ∩ S by rw [hz]; simp)
  have hzx : z ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ mz.2)
  have oz : z ∉ U := by
    intro zu
    have := mem_inter.mpr ⟨mz.1,zu⟩
    rw [ht,mem_singleton] at this
    exact hzx this
  have zt := (mem_union.mp (hS mz.2)).resolve_right oz
  exact ⟨w,⟨ot,one_lt_card_iff.mpr ⟨z,x,mem_inter.mpr ⟨mz.1,zt⟩,
    mem_inter.mpr ⟨G.symm ew,hxT⟩,hzx⟩⟩,ht⟩

end Chroma.Frame.SqPort
end

/- SqStart -/
section
namespace Chroma.Frame
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {a b c d p q r s u v : V}

theorem Sq.outer (h : G.Sq a b c d p q r s) (hu : u ∈ G.nb r) (hu' : u ≠ c) :
    G.SqTip (insert r {a,b,c,d}) r u := by
  have ht := h.tipR.other_out hu hu'
  apply SqTip.beyond hu ht
  intro x hx he
  have t := h.patch.tip h.toHigh (by decide) hx he ht
  exact h.patch.miss h.toHigh rfl rfl h.tipR t hu

theorem Sq.third (h : G.Sq a b c d p q r s) (e : G.nb r = {c,u,v}) : u ≠ c := by
  rintro rfl
  have h3 := h.cubic _ (G.sub h.cr)
  rw [e,insert_idem] at h3
  have := card_insert_le u {v}
  rw [card_singleton] at this
  omega

namespace BareSq
variable (h : G.BareSq a b c d p q r s)
include h

theorem branch (hu : u ∈ G.nb r) (hu' : u ≠ c) :
    G.SqTip {s,q,r,a,b,c,d} r u := by
  have T := h.toSq.outer hu hu'
  have hq : u ≠ q := fun e => h.missQR (G.symm (e ▸ hu))
  have hs : u ≠ s := fun e => h.missRS (e ▸ hu)
  exact (T.away hq (fun e => disjoint_left.mp h.farQR (G.symm e) hu)).away hs
    (fun e => disjoint_left.mp h.farRS hu (G.symm e))

theorem start_of_pair (huv : u ≠ v) (he : G.nb r = {c,u,v}) (hn : v ∉ G.nb u) :
    ({a,b,c,d,q,r,s,u,v} : Finset V) ⊆ G.verts ∧
    (G.restrict {a,b,c,d,q,r,s,u,v}).Has start4 := by
  have hu : u ∈ G.nb r := by rw [he]; simp
  have hv : v ∈ G.nb r := by rw [he]; simp
  have Tu := h.branch hu (h.third he)
  have Tv := h.branch hv (h.third (by rw [he,pair_comm u v]))
  have Tq := h.tipQ.away h.neQR h.missQR
  have Ts := (h.tipS.away h.neRS.symm (fun e => h.missRS (G.symm e))).away
    h.neQS.symm (fun e => h.missQS (G.symm e))
  have P := ((h.patch.rise h.cubic h.tipR).rise h.cubic Tq).rise h.cubic Ts
  have P' := (P.rise h.cubic Tu).rise h.cubic (Tv.away huv.symm (fun e => hn (G.symm e)))
  have E : ({v,u,s,q,r,a,b,c,d} : Finset V) = {a,b,c,d,q,r,s,u,v} := by
    ext
    simp only [mem_insert,mem_singleton,or_comm,or_left_comm]
  rw [E] at P'
  refine ⟨P'.sub,P'.has h.cubic start4 [a,b,c,d,q,r,s,u,v] a rfl (by unfold WellFormed; decide)
    rfl (by decide) (by simp) ?_⟩
  exact ⟨⟨h.ab,G.symm h.da,trivial⟩,⟨G.symm h.ab,h.bc,h.bq,trivial⟩,
    ⟨G.symm h.bc,h.cd,h.cr,trivial⟩,⟨h.da,G.symm h.cd,h.ds,trivial⟩,
    ⟨G.symm h.bq,trivial⟩,⟨G.symm h.cr,hu,hv,trivial⟩,⟨G.symm h.ds,trivial⟩,
    ⟨G.symm hu,trivial⟩,⟨G.symm hv,trivial⟩,trivial⟩

theorem start (hn : ¬ G.HasTri r) :
    ∃ u v, u ≠ v ∧ G.nb r = {c,u,v} ∧ ({a,b,c,d,q,r,s,u,v} : Finset V) ⊆ G.verts ∧
      (G.restrict {a,b,c,d,q,r,s,u,v}).Has start4 := by
  obtain ⟨u,v,huv,e⟩ := h.tipR.toPair h.cubic
  exact ⟨u,v,huv,e,h.start_of_pair huv e
    (fun h' => hn ⟨u,by rw [e]; simp,v,by rw [e]; simp,h'⟩)⟩

end BareSq
end Chroma.Frame
end

/- SqNine -/
section
/-! Opposite choices of the square start. Their two extra leaves first
reduce the cut to six. Two common attachment points then reduce it to four. -/
namespace Chroma.Frame
open Finset Short SqPort
variable {V : Type} [DecidableEq V] {G : Frame V} {a b c d p q r s : V}

theorem BareSq.noC9 (h : G.BareSq a b c d p q r s) (hn : ¬ G.HasTri r)
    (h4 : ∀ S ⊆ G.verts, (G.restrict S).Has start4 →
      ∀ x ∈ G.verts \ S, (G.nb x ∩ (G.verts \ S)).card = 2) : False := by
  obtain ⟨u,v,huv,er,hs,hr⟩ := h.start hn
  let A : Finset V := {v,u,r,a,b,c,d}
  let S := insert q (insert s A)
  let B := insert p A
  have ES : S = {a,b,c,d,q,r,s,u,v} := by
    ext
    simp only [S,A,mem_insert,mem_singleton,or_comm,or_left_comm]
  have hs2 : Two G S := ES.symm ▸ h4 _ hs hr
  have hu : u ∈ G.nb r := by rw [er]; simp
  have hv : v ∈ G.nb r := by rw [er]; simp
  have up : p ≠ u := fun e => h.missPR (G.symm (e.symm ▸ hu))
  have vp : p ≠ v := fun e => h.missPR (G.symm (e.symm ▸ hv))
  have op : p ∉ A := by
    simp only [A,mem_insert,not_or]
    exact ⟨vp,up,h.nePR,by simpa only [mem_insert,not_or] using h.outP⟩
  have hp : p ∈ G.verts \ S := mem_sdiff.mpr ⟨G.sub h.ap,by simp [S,h.nePQ,h.nePS,op]⟩
  have Tu := h.outer hu (h.third er)
  have Tv := h.outer hv (h.third (v := u) (by rw [er,pair_comm u v]))
  have na : u ∉ G.nb v := fun e => hn ⟨v,hv,u,hu,e⟩
  have P := ((h.patch.rise h.cubic h.tipR).rise h.cubic Tu).rise h.cubic (Tv.away huv.symm na)
  have R : Size G A 7 7 := ⟨P.sub,P.size,P.cut.le⟩
  have RB : Size G B 8 8 := R.grow h.ap (by simp [A]) op
  obtain ⟨x,y,hxy,ep⟩ := card_eq_two.mp (hs2 p hp)
  have mx := mem_inter.mp (show x ∈ G.nb p ∩ (G.verts \ S) by rw [ep]; simp)
  have my := mem_inter.mp (show y ∈ G.nb p ∩ (G.verts \ S) by rw [ep]; simp)
  have double (z : V) (ez : z ∈ G.nb p) (mz : z ∈ G.verts \ S) : Double G B z := by
    have oz := (mem_sdiff.mp mz).2
    have oz' : z ∉ A := fun e => oz (mem_insert_of_mem (mem_insert_of_mem e))
    obtain ⟨t,ht⟩ := hs2.one h.cubic mz
    have mt := mem_inter.mp (show t ∈ G.nb z ∩ S by rw [ht]; simp)
    have tq : t ≠ q := fun e => disjoint_left.mp h.farPQ ez (G.symm (e ▸ mt.1))
    have ts : t ≠ s := fun e => disjoint_left.mp h.farPS ez (G.symm (e ▸ mt.1))
    have ta : t ∈ A := (mem_insert.mp ((mem_insert.mp mt.2).resolve_left tq)).resolve_left ts
    exact ⟨fun e => (mem_insert.mp e).elim (G.ne ez).symm oz',
      one_lt_card_iff.mpr ⟨p,t,mem_inter.mpr ⟨G.symm ez,mem_insert_self ..⟩,
        mem_inter.mpr ⟨mt.1,mem_insert_of_mem ta⟩,fun e => op (e.symm ▸ ta)⟩⟩
  let T := insert y (insert x B)
  obtain ⟨RT,cut⟩ := RB.pair (double _ mx.1 mx.2) (double _ my.1 my.2) hxy
  have miss : y ∉ G.nb x := by
    intro e
    have := cut e
    have := h.tight _ RT.sub (by rw [RT.count]; decide) (by rw [RT.count]; decide)
    omega
  have epx : G.nb p = {a,x,y} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset (G.symm h.ap)
      (insert_subset mx.1 (singleton_subset_iff.mpr my.1)))
    have ha : a ∈ S := by simp [S,A]
    have ax : a ≠ x := fun e => (mem_sdiff.mp mx.2).2 (e ▸ ha)
    have ay : a ≠ y := fun e => (mem_sdiff.mp my.2).2 (e ▸ ha)
    rw [card_insert_of_notMem (by simp [ax,ay]),card_pair hxy]
    exact G.bound p
  let U : Finset V := {c,d,a,b,s,p,q,x,y}
  obtain ⟨su,hu4⟩ := h.turn.turn.start_of_pair hxy epx miss
  have hu2 : Two G U := h4 _ su hu4
  have sub : S ⊆ T ∪ U := by
    refine insert_subset (mem_union_right _ (by simp [U]))
      (insert_subset (mem_union_right _ (by simp [U])) ?_)
    intro z hz
    exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hz)))
  have fresh (w : V) (ow : w ∉ S) (wp : w ≠ p) (wx : w ≠ x) (wy : w ≠ y) :
      w ∉ U ∧ w ∉ T := by
    have hu' : U ⊆ insert y (insert x (insert p S)) := by simp [U,S,A,insert_subset_iff]
    have ow' : w ∉ insert y (insert x (insert p S)) := by simp [ow,wp,wx,wy]
    have owA : w ∉ A := fun e => ow (mem_insert_of_mem (mem_insert_of_mem e))
    exact ⟨fun e => ow' (hu' e),by simp [T,B,owA,wp,wx,wy]⟩
  obtain ⟨w,dw,ew⟩ := hs2.next hu2 h.cubic hp mx.2 mx.1 (by simp [U]) (by simp [T])
    miss fresh sub
  obtain ⟨z,dz,ez⟩ := hs2.next hu2 h.cubic hp my.2 my.1 (by simp [U]) (by simp [T])
    (fun e => miss (G.symm e)) (fun t o i j k => fresh t o i k j) sub
  have wz : w ≠ z := by
    intro e
    rw [e,ez,singleton_inj] at ew
    exact hxy ew.symm
  have endPt := (RT.pair dw dz wz).1
  have := h.tight _ endPt.sub (by rw [endPt.count]; decide) (by rw [endPt.count])
  exact absurd (this.trans endPt.cut) (by decide)

end Chroma.Frame
end

/- EarSpin -/
section
namespace Chroma.EarLong
open OS

variable {n r i j a b c d t u : ℕ} {E : EarFamily}

/-- Choose a new origin for the circular order. -/
def spin (n r i : ℕ) := if r+i < n then r+i else r+i-n

def fromAt (n r : ℕ) (E : EarFamily) : EarFamily :=
  fun i j t => i < n ∧ j < n ∧ E (spin n r i) (spin n r j) t

lemma inside (hr : r ≤ n) (hi : i < n) : spin n r i < n := by
  unfold spin
  split <;> omega

lemma undo (hr : r ≤ n) (hi : i < n) : spin n r (spin n (n-r) i) = i := by
  unfold spin
  split_ifs <;> omega

lemma spinGap (hr : r ≤ n) (hi : i < n) (hj : j < n) :
    arcGap n (spin n r i) (spin n r j) = arcGap n i j := by
  unfold arcGap spin Nat.dist
  split_ifs <;> omega

lemma spinTile {f : ℕ → ℕ} (hr : r ≤ n) (h : Tiled n f) :
    Tiled n (fun i => f (spin n r i)) := by
  have back : ∀ i < n, spin n r (behind n i) = behind n (spin n r i) := by
    intro i hi
    unfold behind spin
    split_ifs <;> omega
  have next : ∀ i < n, spin n r (roll n i) = roll n (spin n r i) := by
    intro i hi
    unfold roll spin
    split_ifs <;> omega
  constructor
  · exact fun i hi => h.small _ (inside hr hi)
  · intro i hi e
    rw [back i hi, next i hi]
    exact h.zero _ (inside hr hi) e
  · intro i hi e
    rw [back i hi, next i hi]
    exact h.one _ (inside hr hi) e
  · intro i hi e
    rw [back i hi, next i hi]
    exact h.two _ (inside hr hi) e

/-- For four distinct vertices in circular order, x and y are the
two alternating sums of gaps. This form is invariant under turning. -/
structure Quad (E : EarFamily) (a b c d x y : ℕ) : Prop where
  sep : ∀ {t u}, E a b t → E c d u → x ≤ t+u
  nest : ∀ {t u}, E a d t → E b c u → y ≤ t+u
  cross : ∀ {t u}, E a c t → E b d u → x ≤ t+u ∧ y ≤ t+u

lemma Quad.turn {x y : ℕ} (h : EarRules n E) (q : Quad E a b c d x y) :
    Quad E b c d a y x := by
  constructor
  · intro p s e f
    rw [Nat.add_comm]
    exact q.nest (h.flip f) e
  · exact fun e f => q.sep (h.flip e) f
  · intro p s e f
    rw [Nat.add_comm]
    exact (q.cross (h.flip f) e).symm

lemma four {x y : ℕ} (h : EarRules n E)
    (ab : a < b) (bc : b < c) (cd : c < d) (dn : d < n)
    (hx : x = b-a + (d-c)) (hy : y = c-b + (n+a-d)) :
    Quad E a b c d x y := by
  constructor
  · intro p s e f
    have := h.apart ab bc cd e f
    omega
  · intro p s e f
    have := h.nested ab bc cd e f
    omega
  · intro p s e f
    obtain ⟨h₁, h₂⟩ := h.cross ab bc cd e f
    constructor <;> omega

lemma fourSpin (h : EarRules n E) (hr : r ≤ n)
    (ab : a < b) (bc : b < c) (cd : c < d) (dn : d < n) :
    Quad E (spin n r a) (spin n r b) (spin n r c) (spin n r d)
      (b-a + (d-c)) (c-b + (n+a-d)) := by
  unfold spin
  split_ifs <;> try omega
  · apply four h <;> omega
  · apply Quad.turn h
    apply four h <;> omega
  · apply Quad.turn h
    apply Quad.turn h
    apply four h <;> omega
  · apply Quad.turn h
    apply Quad.turn h
    apply Quad.turn h
    apply four h <;> omega
  · apply four h <;> omega

lemma spinRules (h : EarRules n E) (hr : r ≤ n) :
    EarRules n (fromAt n r E) := by
  constructor
  · rintro i j t ⟨hi, hj, e⟩
    obtain ⟨_, _, ne, ht, ht', s, p⟩ := h.legal e
    rw [spinGap hr hi hj] at s p
    exact ⟨hi, hj, fun hij => ne (congrArg _ hij), ht, ht', s, p⟩
  · exact fun e => ⟨e.2.1, e.1, h.flip e.2.2⟩
  · exact fun e f => h.unique e.2.2 f.2.2
  · intro i j k t u e f hjk
    have hj := e.2.1
    have hk := f.2.1
    rw [← spinGap hr hj hk]
    apply h.meet e.2.2 f.2.2
    unfold spin
    split_ifs <;> omega
  · intro a b c d t u ab bc cd e f
    have dn := f.2.1
    have := (fourSpin h hr ab bc cd dn).sep e.2.2 f.2.2
    omega
  · intro a b c d t u ab bc cd e f
    have dn := e.2.1
    have := (fourSpin h hr ab bc cd dn).nest e.2.2 f.2.2
    omega
  · intro a b c d t u ab bc cd e f
    have dn := f.2.1
    obtain ⟨h₁,h₂⟩ := (fourSpin h hr ab bc cd dn).cross e.2.2 f.2.2
    constructor <;> omega

private lemma originLt (h : EarRules n E) (ab : a < b) (e : E a b t) :
    ∃ r ≤ n, ∃ k, 2*k ≤ n ∧ fromAt n r E 0 k t ∧ k = arcGap n a b := by
  obtain ⟨ha, hb, _⟩ := h.legal e
  by_cases hs : 2*(b-a) ≤ n
  · refine ⟨a, by omega, b-a, hs, ⟨by omega, by omega, ?_⟩, by unfold arcGap Nat.dist; omega⟩
    rw [show spin n a 0 = a by unfold spin; split <;> omega,
        show spin n a (b-a) = b by unfold spin; split <;> omega]
    exact e
  · refine ⟨b, by omega, n+a-b, by omega, ⟨by omega, by omega, ?_⟩,
      by unfold arcGap Nat.dist; omega⟩
    rw [show spin n b 0 = b by unfold spin; split <;> omega,
        show spin n b (n+a-b) = a by unfold spin; split <;> omega]
    exact h.flip e

lemma originGap (h : EarRules n E) (e : E a b t) :
    ∃ r ≤ n, ∃ k, 2*k ≤ n ∧ fromAt n r E 0 k t ∧ k = arcGap n a b := by
  rcases lt_or_gt_of_ne (h.legal e).2.2.1 with ab | ba
  · exact originLt h ab e
  · have eq : arcGap n a b = arcGap n b a := by unfold arcGap; rw [Nat.dist_comm a b]
    rw [eq]
    exact originLt h ba (h.flip e)

lemma unspin {f : ℕ → ℕ} (h : EarRules n E) (hr : r ≤ n) (hd : Tiled n f)
    (hw : Works (fromAt n r E) f) : ∃ d, Tiled n d ∧ Works E d := by
  refine ⟨_, spinTile (Nat.sub_le n r) hd, ?_⟩
  intro i j t e
  obtain ⟨hi,hj,_⟩ := h.legal e
  apply hw _ _ t
  refine ⟨inside (Nat.sub_le n r) hi, inside (Nat.sub_le n r) hj, ?_⟩
  rwa [undo hr hi, undo hr hj]

end Chroma.EarLong
end

/- EarNormalize -/
section
namespace Chroma
open EarLong

theorem EarRules.normalize {n : ℕ} {E : EarFamily} (h : EarRules n E)
    (_lo : 14 ≤ n) (_hi : n ≤ 20) (_he : n % 2 = 0) (empty : ∃ d, Tiled n d)
    (step : ∀ F : EarFamily, EarRules n F → ∀ b p, F 0 b p → b+b ≤ n →
      (∀ i j t, F i j t → p ≤ t ∧ (p = t → arcGap n i j ≤ b)) →
        ∃ d, Tiled n d ∧ Works F d) : ∃ d, Tiled n d ∧ Works E d := by
  classical
  by_cases ex : ∃ p i j, E i j p
  · let p := Nat.find ex
    obtain ⟨i,j,e⟩ := Nat.find_spec ex
    have eg : ∃ v, ∃ a b, E a b p ∧ n - arcGap n a b = v := ⟨_, i, j, e, rfl⟩
    obtain ⟨a,b,f,eq⟩ := Nat.find_spec eg
    obtain ⟨r,hr,k,hk,ek,ke⟩ := originGap h f
    have best (x y t : ℕ) (g : fromAt n r E x y t) : p ≤ t ∧ (p = t → arcGap n x y ≤ k) := by
      refine ⟨Nat.find_min' ex ⟨_,_,g.2.2⟩, ?_⟩
      rintro rfl
      have hv : Nat.find eg ≤ n - arcGap n (spin n r x) (spin n r y) :=
        Nat.find_min' eg ⟨_,_,g.2.2,rfl⟩
      rw [← eq, ← ke, spinGap hr g.1 g.2.1] at hv
      have hn : arcGap n x y ≤ n := by unfold arcGap; omega
      omega
    obtain ⟨d,hd,hw⟩ := step _ (spinRules h hr) k p ek (by omega) best
    exact unspin h hr hd hw
  · obtain ⟨d,hd⟩ := empty
    exact ⟨d,hd,fun i j t e => (ex ⟨t,i,j,e⟩).elim⟩

end Chroma
end

/- EarLongStrip -/
section
namespace Chroma.EarLong
open OS

variable {n i a b c t : ℕ} {f g : ℕ → ℕ}

/-- States 0, 2, 3, 4 denote I, first Y, second Y, Z. -/
def Step (x y : ℕ) : Prop :=
  (x = 0 ∧ (y = 2 ∨ y = 4)) ∨ (x = 2 ∧ y = 3) ∨ ((x = 3 ∨ x = 4) ∧ y = 0)

def decode (f : ℕ → ℕ) (i : ℕ) := f i / 2

/-- The right boundary is the initial I of the next strip. -/
structure Strip (a b : ℕ) (f : ℕ → ℕ) : Prop where
  le : a ≤ b
  left : f a = 0
  right : f b = 0
  step : ∀ i, a ≤ i → i < b → Step (f i) (f (i+1))

lemma Strip.closed (p : Strip 0 n f) : Tiled n (decode f) := by
  have edge : ∀ i < n, Step (f i) (f (roll n i)) := by
    intro i hi
    have h := p.step i (Nat.zero_le _) hi
    unfold roll
    split
    · exact h
    · rwa [show i+1 = n by omega, p.right, ← p.left] at h
  have pair : ∀ i < n, Step (f (behind n i)) (f i) ∧ Step (f i) (f (roll n i)) := by
    intro i hi
    refine ⟨?_, edge i hi⟩
    have h := edge (behind n i) (by unfold behind; split <;> omega)
    rwa [show roll n (behind n i) = i by unfold roll behind; split_ifs <;> omega] at h
  constructor
  · intro i hi
    have := edge i hi
    unfold Step at this
    unfold decode
    omega
  · intro i hi h
    have := pair i hi
    unfold Step at this
    unfold decode at h ⊢
    omega
  · intro i hi h
    have := pair i hi
    unfold Step at this
    unfold decode at h ⊢
    omega
  · intro i hi h
    have := pair i hi
    unfold Step at this
    unfold decode at h ⊢
    omega

def splice (b : ℕ) (f g : ℕ → ℕ) (i : ℕ) := if i < b then f i else g i

lemma Strip.join (p : Strip a b f) (q : Strip b c g) : Strip a c (splice b f g) := by
  have L : ∀ i ≤ b, splice b f g i = f i := by
    intro i hi
    unfold splice
    split
    · rfl
    · rw [show i = b by omega, p.right, q.left]
  have R : ∀ i, b ≤ i → splice b f g i = g i :=
    fun i hi => ite_eq_right (not_lt.mpr hi)
  refine ⟨p.le.trans q.le, (L a p.le).trans p.left, (R c q.le).trans q.right, ?_⟩
  intro i ai ic
  by_cases ib : i < b
  · rw [L i (by omega), L (i+1) (by omega)]
    exact p.step i ai ib
  · rw [R i (by omega), R (i+1) (by omega)]
    exact q.step i (by omega) ic

lemma tileZ (a : ℕ) : ∃ f, Strip a (a+2) f ∧ f (a+1) = 4 := by
  refine ⟨fun i => if i = a+1 then 4 else 0, ⟨by omega, ite_eq_right (by omega), ite_eq_right (by omega), ?_⟩,
    ite_eq_left rfl⟩
  intro i ai ib
  unfold Step
  split_ifs <;> omega

lemma tileY (a : ℕ) : ∃ f, Strip a (a+3) f ∧ f (a+1) = 2 ∧ f (a+2) = 3 := by
  refine ⟨fun i => if i = a+1 then 2 else if i = a+2 then 3 else 0,
    ⟨by omega, ?_, ?_, ?_⟩, ite_eq_left rfl, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · intro i ai ib
    unfold Step
    split_ifs <;> omega
  · simp only; split_ifs <;> omega

lemma blank (ab : a ≤ b) (ne : a+1 ≠ b) : ∃ f, Strip a b f := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases eq : a = b
    · exact ⟨fun _ => 0, ab, rfl, rfl, fun _ _ _ => by omega⟩
    by_cases h₃ : b = a+3
    · subst b
      obtain ⟨f, p, _⟩ := tileY a
      exact ⟨f, p⟩
    obtain ⟨f, p⟩ := ih (b-2) (by omega) (by omega) (by omega)
    obtain ⟨g, q, _⟩ := tileZ (b-2)
    rw [show b-2+2 = b by omega] at q
    exact ⟨_, p.join q⟩

lemma lastZ (ab : a ≤ b) (ne : a+1 ≠ b) :
    ∃ f, Strip a (b+2) f ∧ f b = 0 ∧ f (b+1) = 4 := by
  obtain ⟨f, p⟩ := blank ab ne
  obtain ⟨g, q, e⟩ := tileZ b
  refine ⟨_, p.join q, ?_⟩
  simp only [splice, ite_eq_right (show ¬b < b by omega), ite_eq_right (show ¬b+1 < b by omega), q.left, e,
    and_self]

lemma lastY (ab : a ≤ b) (ne : a+1 ≠ b) :
    ∃ f, Strip a (b+3) f ∧ f (b+1) = 2 ∧ f (b+2) = 3 := by
  obtain ⟨f, p⟩ := blank ab ne
  obtain ⟨g, q, e, e'⟩ := tileY b
  refine ⟨_, p.join q, ?_⟩
  simp only [splice, ite_eq_right (show ¬b+1 < b by omega), ite_eq_right (show ¬b+2 < b by omega), e, e',
    and_self]

/-- Place the block for one ear, including the gap before the next one.
When the gap consists of one site, the last tile uses that site. -/
lemma block (ab : a < b) (bc : b < c) (ht : 1 ≤ t) (hs : 5 ≤ b-a+t)
    (hp : (b-a+t) % 2 = 1) :
    ∃ f, Strip a c f ∧ Respects (decode f) a b t := by
  by_cases h : c = b+2
  · subst c
    by_cases hy : t = 1 ∨ b = a+1
    · obtain ⟨f, p, e, _⟩ := lastY (a := a) (b := b-1) (by omega) (by omega)
      rw [show b-1+3 = b+2 by omega] at p
      rw [show b-1+1 = b by omega] at e
      refine ⟨f, p, ?_⟩
      have := p.left
      unfold Respects decode
      omega
    · obtain ⟨f, p, e, _⟩ := lastZ (a := a) (b := b) (by omega) (by omega)
      refine ⟨f, p, ?_⟩
      have := p.left
      unfold Respects decode
      omega
  obtain ⟨f, p, ok⟩ : ∃ f, Strip a (b+1) f ∧ Respects (decode f) a b t := by
    by_cases he : (b-a) % 2 = 0
    · obtain ⟨f, p, _, e⟩ := lastY (a := a) (b := b-2) (by omega) (by omega)
      rw [show b-2+3 = b+1 by omega] at p
      rw [show b-2+2 = b by omega] at e
      refine ⟨f, p, ?_⟩
      have := p.left
      unfold Respects decode
      omega
    · obtain ⟨f, p, _, e⟩ := lastZ (a := a) (b := b-1) (by omega) (by omega)
      rw [show b-1+2 = b+1 by omega] at p
      rw [show b-1+1 = b by omega] at e
      refine ⟨f, p, ?_⟩
      have := p.left
      unfold Respects decode
      omega
  obtain ⟨g, q⟩ := blank (a := b+1) (b := c) (by omega) (by omega)
  refine ⟨_, p.join q, ?_⟩
  simpa only [Respects, decode, splice, ite_eq_left (show a < b+1 by omega),
    ite_eq_left (Nat.lt_succ_self b)] using ok

end Chroma.EarLong
end

/- EarLongArc -/
section
namespace Chroma.EarLong

variable {n a b c d t u : ℕ} {E : EarFamily}

lemma common (h : EarRules n E) (hn : 22 ≤ n) (e : E a b t) (f : E a c u) : b = c := by
  by_contra hne
  have := h.meet e f hne
  have ht := (h.legal e).2.2.2.2.1
  have hu := (h.legal f).2.2.2.2.1
  unfold arcGap at *
  omega

lemma avoid (h : EarRules n E) (hn : 22 ≤ n) (ab : a < b) (bc : b < c) (cd : c < d)
    (e : E a c t) (f : E b d u) : False := by
  have dn := (h.legal f).2.1
  have ht := (h.legal e).2.2.2.2.1
  have hu := (h.legal f).2.2.2.2.1
  have := (four h ab bc cd dn rfl rfl).cross e f
  omega

/-- After cutting at the start of one short arc, every short arc
is represented by an ordinary interval in the new numbering. -/
def Aligned (n : ℕ) (E : EarFamily) : Prop :=
  ∀ {a b t}, a < b → E a b t → 2*(b-a) ≤ n

lemma align {k : ℕ} (h : EarRules n E) (hn : 22 ≤ n) (hk : 2*k ≤ n)
    (e : E 0 k u) : Aligned n E := by
  intro a b t ab f
  have kp := (h.legal e).2.2.1
  have hu := (h.legal e).2.2.2.2.1
  have ht := (h.legal f).2.2.2.2.1
  have bn := (h.legal f).2.1
  by_contra! hlong
  have kb : k < b := by omega
  have ap : 0 < a := by
    by_contra! hzero
    have : a = 0 := by omega
    subst a
    have := common h hn e f
    omega
  rcases lt_trichotomy a k with ak|ak|ka
  · exact avoid h hn ap ak kb e f
  · subst a
    have := common h hn (h.flip e) f
    omega
  · have := (four h (by omega) ka ab bn rfl rfl).sep e f
    omega

lemma separate (h : EarRules n E) (hn : 22 ≤ n) (hl : Aligned n E)
    (ab : a < b) (cd : c < d) (ac : a < c) (e : E a b t) (f : E c d u) : b < c := by
  have short := hl ab e
  have ht := (h.legal e).2.2.2.2.1
  have hu := (h.legal f).2.2.2.2.1
  rcases lt_trichotomy b c with bc|bc|cb
  · exact bc
  · subst c
    have := common h hn (h.flip e) f
    omega
  rcases lt_trichotomy b d with bd|bd|db
  · exact (avoid h hn ac cb bd e f).elim
  · subst d
    have := common h hn (h.flip e) (h.flip f)
    omega
  · have := h.nested ac cd db e f
    omega

end Chroma.EarLong
end

/- EarLong -/
section
namespace Chroma
namespace EarLong

variable {n a b t : ℕ} {E : EarFamily}

/-- Starting positions of intervals, with n as a final sentinel. -/
def Begins (n : ℕ) (E : EarFamily) (a : ℕ) :=
  a = n ∨ ∃ b t, a < b ∧ E a b t

lemma following (h : EarRules n E) (hn : 22 ≤ n) (hl : Aligned n E)
    (ab : a < b) (e : E a b t) :
    ∃ c, b < c ∧ Begins n E c ∧ ∀ {i j u}, a < i → i < j → E i j u → c ≤ i := by
  classical
  have an := (h.legal e).1
  have bn := (h.legal e).2.1
  have ex : ∃ c, a < c ∧ Begins n E c := ⟨n, an, Or.inl rfl⟩
  obtain ⟨ac, hc⟩ := Nat.find_spec ex
  refine ⟨_, ?_, hc, ?_⟩
  · rcases hc with eq | ⟨d, u, cd, f⟩
    · exact eq.symm ▸ bn
    · exact separate h hn hl ab cd ac e f
  · intro i j u ai ij f
    exact Nat.find_min' ex ⟨ai, Or.inr ⟨j, u, ij, f⟩⟩

lemma suffix (h : EarRules n E) (hn : 22 ≤ n) (hl : Aligned n E)
    (ha : Begins n E a) :
    ∃ f, Strip a n f ∧ ∀ {i j t}, a ≤ i → i < j → E i j t → Respects (decode f) i j t := by
  induction k : n-a using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    rcases ha with eq | ⟨b, t, ab, e⟩
    · subst a
      obtain ⟨f, p⟩ := blank (le_refl n) (by omega)
      refine ⟨f, p, ?_⟩
      intro i j t ni _ ei
      exact (not_lt.mpr ni (h.legal ei).1).elim
    obtain ⟨c, bc, hc, least⟩ := following h hn hl ab e
    obtain ⟨an, _, _, ht, _, hs, hp⟩ := h.legal e
    have gap : arcGap n a b = b-a := by
      have := hl ab e
      unfold arcGap Nat.dist
      omega
    rw [gap] at hs hp
    obtain ⟨f, p, ok⟩ := block ab bc ht hs hp
    obtain ⟨g, q, good⟩ := ih (n-c) (by omega) hc rfl
    refine ⟨_, p.join q, ?_⟩
    intro i j u ai ij z
    rcases eq_or_lt_of_le ai with eq | lt
    · subst i
      have eq := common h hn e z
      subst j
      have eq := h.unique e z
      subst u
      simpa only [Respects, decode, splice, ite_eq_left (show a < c by omega),
        ite_eq_left bc] using ok
    · have ci := least lt ij z
      simpa only [Respects, decode, splice, ite_eq_right (not_lt.mpr ci),
        ite_eq_right (show ¬j < c by omega)] using good ci ij z

lemma linear (h : EarRules n E) (hn : 22 ≤ n) (hl : Aligned n E) (hz : Begins n E 0) :
    ∃ d, Tiled n d ∧ Works E d := by
  obtain ⟨f, p, hw⟩ := suffix h hn hl hz
  refine ⟨_, p.closed, ?_⟩
  intro i j t e
  rcases lt_or_gt_of_ne (h.legal e).2.2.1 with ij | ji
  · exact hw (Nat.zero_le _) ij e
  · unfold Respects
    rw [Nat.add_comm (decode f i)]
    exact hw (Nat.zero_le _) ji (h.flip e)

end EarLong
open EarLong in
theorem EarRules.large_tiling {n : ℕ} {E : EarFamily} (h : EarRules n E)
    (hn : 22 ≤ n) (he : n % 2 = 0) : ∃ d, Tiled n d ∧ Works E d := by
  by_cases ex : ∃ i j t, E i j t
  · obtain ⟨i, j, t, e⟩ := ex
    obtain ⟨r, hr, k, hk, e₀, _⟩ := originGap h e
    have h' := spinRules h hr
    have kp : 0 < k := Nat.pos_of_ne_zero (h'.legal e₀).2.2.1.symm
    obtain ⟨d, hd, hw⟩ := linear h' hn (align h' hn hk e₀) (Or.inr ⟨k, t, kp, e₀⟩)
    exact unspin h hr hd hw
  · have ne : 0+1 ≠ n := by
      intro eq
      rw [← eq] at he
      exact Nat.one_ne_zero he
    obtain ⟨f, p⟩ := blank (Nat.zero_le n) ne
    exact ⟨_, p.closed, fun i j t e => (ex ⟨i, j, t, e⟩).elim⟩

end Chroma
end

/- ShortGateDef -/
section
namespace Chroma.Short
open Finset OS

/-- At position k the exterior label is (slots W)[k] and the interior
label is p[k]. Repeated positions at one vertex are ordered by partner. -/
structure Wiring (R W : Table) (p : List ℕ) : Prop where
  perm : p.Perm (slots R)
  len : p.length = (slots W).length
  distinct : ((slots W).zip p).Nodup
  sorted : ∀ i j, i < j → j < p.length →
    (slots W).getD i 0 = (slots W).getD j 0 → p.getD i 0 < p.getD j 0

/-- The list gives precisely the edges between the two indexed parts. -/
structure Wired {V : Type} (G : Frame V) (R W : Table) (f g : ℕ → V)
    (p : List ℕ) : Prop extends Wiring R W p where
  edge : ∀ i j, (i,j) ∈ (slots W).zip p ↔
    i < W.length ∧ j < R.length ∧ f j ∈ G.nb (g i)

def gateSet (l : List ℕ) (i : ℕ) : Finset ℕ :=
  (range l.length).filter (fun k => l.getD k 0 = i)

def gateHues (l m : List ℕ) (w : ℕ → Hue) (i : ℕ) : Finset Hue :=
  (gateSet l i).image (fun k => w (m.getD k 0))

def gateSum (l m : List ℕ) (w : ℕ → Hue) (i : ℕ) : ℕ :=
  ∑ k ∈ gateSet l i, (w (m.getD k 0)).val

def GateFit (R W : Table) (p : List ℕ) (c w : ℕ → Hue) : Prop :=
  Meets R c (gateHues p (slots W) w) (gateSum p (slots W) w) ∧
  Meets W w (gateHues (slots W) p c) (gateSum (slots W) p c)

def rowCut (R : Table) (X : Finset ℕ) : ℕ :=
  ∑ i ∈ X, (3 - (typed R i ∩ X).card)

def gateCut (R W : Table) (p : List ℕ) (X Y : Finset ℕ) : ℕ :=
  rowCut R X + rowCut W Y -
    2 * ((range p.length).filter (fun k => p.getD k 0 ∈ X ∧ (slots W).getD k 0 ∈ Y)).card

end Chroma.Short
end

/- ShortGateSlots -/
section
namespace Chroma.Short
open Finset OS

variable {R W : Table} {l p : List ℕ} {i j k : ℕ}

theorem mem_gateSet : k ∈ gateSet l i ↔ k < l.length ∧ l.getD k 0 = i := by
  rw [gateSet,mem_filter,mem_range]

theorem gate_getD_mem (hk : k < l.length) : l.getD k 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem gate_list (l : List ℕ) : (List.range l.length).map (fun k => l.getD k 0) = l := by
  apply List.ext_getElem
  · simp
  intro k _ hk
  rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hk]

theorem gate_filter (l : List ℕ) (q : ℕ → Bool) :
    ((List.range l.length).filter (fun k => q (l.getD k 0))).map (fun k => l.getD k 0) =
      l.filter q := by
  exact (List.filter_map (f := fun k => l.getD k 0) (p := q)).symm.trans
    (congrArg (List.filter q) (gate_list l))

theorem gateSet_card (l : List ℕ) (i : ℕ) : (gateSet l i).card = l.count i := by
  have h : gateSet l i =
      ((List.range l.length).filter (fun k => l.getD k 0 == i)).toFinset := by
    simp only [List.toFinset_filter,List.toFinset_range,beq_iff_eq,gateSet]
  rw [h,List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.count_eq_length_filter,← gate_filter l (fun x => x == i),List.length_map]

theorem gate_zip (h : p.length = l.length) :
    (i,j) ∈ l.zip p ↔ ∃ k < p.length, l.getD k 0 = i ∧ p.getD k 0 = j := by
  rw [List.mem_iff_getElem]
  have he : (l.zip p).length = p.length := by simp [h]
  constructor
  · rintro ⟨k,hk,hij⟩
    rw [List.getElem_zip,Prod.mk.injEq] at hij
    have hp : k < p.length := he ▸ hk
    refine ⟨k,hp,?_⟩
    rwa [List.getD_eq_getElem _ _ (h ▸ hp),List.getD_eq_getElem _ _ hp]
  · rintro ⟨k,hk,ha,hb⟩
    refine ⟨k,by rw [he]; exact hk,?_⟩
    rw [List.getElem_zip,Prod.mk.injEq]
    rwa [← List.getD_eq_getElem _ 0,← List.getD_eq_getElem _ 0,and_iff_left hb]

namespace Wiring

theorem small (h : Wiring R W p) (hk : k < p.length) : p.getD k 0 < R.length :=
  slot_lt (h.perm.subset (gate_getD_mem hk))

theorem outside (h : Wiring R W p) (hk : k < p.length) :
    (slots W).getD k 0 < W.length := slot_lt (gate_getD_mem (h.len ▸ hk))

theorem gate_card (h : Wiring R W p) (hi : i < R.length) :
    (gateSet p i).card = 3 - (typed R i).card := by
  rw [gateSet_card,h.perm.count_eq,slot_count hi]

theorem rest_perm (h : Wiring R W p) (i : ℕ) :
    (((List.range p.length).filter (fun k => p.getD k 0 != i)).map (fun k => p.getD k 0)).Perm
      ((slots R).filter (· != i)) := by
  rw [gate_filter p (fun x => x != i)]
  exact h.perm.filter _

theorem pair_inj (h : Wiring R W p) (hi : i < p.length) (hj : j < p.length)
    (he : p.getD i 0 = p.getD j 0)
    (hw : (slots W).getD i 0 = (slots W).getD j 0) : i = j := by
  have hl : ((slots W).zip p).length = p.length := by simp [h.len]
  refine (h.distinct.getElem_inj_iff (hi := hl.symm ▸ hi) (hj := hl.symm ▸ hj)).mp ?_
  rw [List.getElem_zip,List.getElem_zip,Prod.mk.injEq]
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at he
  rw [List.getD_eq_getElem _ _ (h.len ▸ hi),List.getD_eq_getElem _ _ (h.len ▸ hj)] at hw
  exact ⟨hw,he⟩

theorem gate_inj (h : Wiring R W p) (i : ℕ) :
    Set.InjOn (fun k => (slots W).getD k 0) (↑(gateSet p i) : Set ℕ) := by
  intro k hk j hj he
  obtain ⟨hk,hk'⟩ := mem_gateSet.mp hk
  obtain ⟨hj,hj'⟩ := mem_gateSet.mp hj
  exact h.pair_inj hk hj (hk'.trans hj'.symm) he

theorem slot_inj (h : Wiring R W p) (i : ℕ) :
    Set.InjOn (fun k => p.getD k 0) (↑(gateSet (slots W) i) : Set ℕ) := by
  intro k hk j hj he
  obtain ⟨hk,hk'⟩ := mem_gateSet.mp hk
  obtain ⟨hj,hj'⟩ := mem_gateSet.mp hj
  exact h.pair_inj (h.len.symm ▸ hk) (h.len.symm ▸ hj) he (hk'.trans hj'.symm)

end Wiring

namespace Wired
variable {V : Type} {G : Frame V} {f g : ℕ → V}

theorem adj_iff (h : Wired G R W f g p) (hi : i < W.length) (hj : j < R.length) :
    f j ∈ G.nb (g i) ↔
      ∃ k < p.length, (slots W).getD k 0 = i ∧ p.getD k 0 = j := by
  rw [← gate_zip h.len,h.edge,and_iff_right hi,and_iff_right hj]

theorem adj (h : Wired G R W f g p) (hk : k < p.length) :
    f (p.getD k 0) ∈ G.nb (g ((slots W).getD k 0)) :=
  (h.adj_iff (h.outside hk) (h.small hk)).mpr ⟨k,hk,rfl,rfl⟩

end Wired
end Chroma.Short
end

/- ShortGateLink -/
section
namespace Chroma.Short
open Finset OS

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {R W : Table} {f g : ℕ → V}

private def line (G : Frame V) (R : Table) (f : ℕ → V) (x : V) : List ℕ :=
  (List.range R.length).filter fun j => decide (f j ∈ G.nb x)

private def links (G : Frame V) (R W : Table) (f g : ℕ → V) : List (ℕ × ℕ) :=
  (List.range W.length).flatMap fun i => (line G R f (g i)).map (Prod.mk i)

private theorem mem_links (i j : ℕ) :
    (i,j) ∈ links G R W f g ↔ i < W.length ∧ j < R.length ∧ f j ∈ G.nb (g i) := by
  simp [links,line]

private theorem ordered_links : (links G R W f g).Pairwise
    (fun a b => a.1 < b.1 ∨ a.2 < b.2) := by
  refine List.pairwise_flatMap.mpr ⟨?_,List.pairwise_lt_range.imp ?_⟩
  · intro i _
    exact List.pairwise_map.mpr ((List.pairwise_lt_range.filter _).imp
      fun h => .inr h)
  intro i j h x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact .inl h

private theorem distinct_links : (links G R W f g).Nodup := by
  refine List.Pairwise.imp ?_ ordered_links
  rintro a _ h rfl
  exact h.elim (lt_irrefl _) (lt_irrefl _)

private theorem reverse_links :
    ((links G R W f g).map Prod.swap).Perm (links G W R g f) := by
  refine (List.perm_ext_iff_of_nodup
    (distinct_links.map (show Function.Injective (Prod.swap : ℕ × ℕ → ℕ × ℕ) from
      fun a b h => by simpa using congrArg Prod.swap h)) distinct_links).mpr ?_
  rintro ⟨j,i⟩
  rw [List.mem_map,mem_links]
  constructor
  · rintro ⟨⟨i',j'⟩,hx,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (j',i') = (j,i) from he)
    obtain ⟨ha,hb,hc⟩ := (mem_links _ _).mp hx
    exact ⟨hb,ha,G.symm hc⟩
  rintro ⟨ha,hb,hc⟩
  exact ⟨(i,j),(mem_links _ _).mpr ⟨hb,ha,G.symm hc⟩,rfl⟩

private theorem line_length (mr : (G.restrict (G.verts \ S)).Models R f) (x : V) :
    (line G R f x).length = (G.nb x \ S).card := by
  rw [line,← List.toFinset_card_of_nodup (List.nodup_range.filter _),← List.filter_toFinset,
    List.toFinset_range]
  have inj : Set.InjOn f (↑((range R.length).filter (fun j => f j ∈ G.nb x)) : Set ℕ) :=
    mr.inj.mono (filter_subset _ _)
  rw [← card_image_of_injOn inj,← filter_image (p := fun y => y ∈ G.nb x),← mr.verts,
    G.restrict_verts sdiff_subset,filter_mem_eq_inter,inter_comm,← inter_sdiff_assoc,
    inter_eq_left.mpr (G.nb_sub _)]

private theorem links_left (hc : G.Cubic) (mw : (G.restrict S).Models W g)
    (mr : (G.restrict (G.verts \ S)).Models R f) (hw : WellFormed W) :
    (links G R W f g).map Prod.fst = slots W := by
  rw [links,List.map_flatMap,slots]
  refine List.flatMap_congr fun i hi => ?_
  rw [List.map_map]
  change (line G R f (g i)).map (fun _ => i) = _
  rw [List.map_const',line_length mr,outside_card hc mw hw (List.mem_range.mp hi)]

/-- Sort the cross-edges by exterior index, then by interior index.
Reversing the same edge set accounts for the interior multiplicities. -/
theorem wire (hc : G.Cubic) (hs : S ⊆ G.verts) (mr : (G.restrict S).Models R f)
    (mw : (G.restrict (G.verts \ S)).Models W g) (hr : WellFormed R) (hw : WellFormed W) :
    ∃ p, Wired G R W f g p := by
  have mr' : (G.restrict (G.verts \ (G.verts \ S))).Models R f := by
    rwa [sdiff_sdiff_self_left,inter_eq_right.mpr hs]
  let e := links G R W f g
  let p := e.map Prod.snd
  have left : e.map Prod.fst = slots W := links_left hc mw mr' hw
  have len : p.length = (slots W).length := by rw [← left,List.length_map,List.length_map]
  have zip : (slots W).zip p = e := by
    rw [← left]
    simpa only [List.unzip_eq_map] using List.zip_unzip e
  have per := (reverse_links (G := G) (R := R) (W := W) (f := f) (g := g)).map Prod.fst
  rw [links_left hc mr mw hr,List.map_map] at per
  refine ⟨p,⟨per,len,by rw [zip]; exact distinct_links,?_⟩,?_⟩
  · intro i j hij hj he
    have hl : ((slots W).zip p).length = p.length := by simp [len]
    have ord : ((slots W).zip p).Pairwise (fun a b => a.1 < b.1 ∨ a.2 < b.2) :=
      zip.symm ▸ (show e.Pairwise _ from ordered_links)
    have hi := hij.trans hj
    have ht := List.pairwise_iff_getElem.mp ord i j (hl.symm ▸ hi) (hl.symm ▸ hj) hij
    rw [List.getElem_zip,List.getElem_zip] at ht
    rw [List.getD_eq_getElem _ _ (len ▸ hi),List.getD_eq_getElem _ _ (len ▸ hj)] at he
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
    exact ht.resolve_left (not_lt_of_ge he.ge)
  intro i j
  rw [zip]
  exact mem_links i j

end Chroma.Short
end

/- ShortGateFace -/
section
namespace Chroma.Short
open Finset OS

variable {V : Type} {G : Frame V} {S : Finset V}
  {R W : Table} {f g : ℕ → V} {p l m : List ℕ} {i k : ℕ}

/-- The same data viewed from either shore. -/
structure Facing {V : Type} (G : Frame V) (R W : Table) (f g : ℕ → V)
    (l m : List ℕ) : Prop where
  far_lt : ∀ k < l.length, m.getD k 0 < W.length
  inj : ∀ i, Set.InjOn (fun k => m.getD k 0) (↑(gateSet l i) : Set ℕ)
  edges : ∀ i < R.length, ∀ j < W.length,
    g j ∈ G.nb (f i) ↔ ∃ k ∈ gateSet l i, m.getD k 0 = j

theorem Wired.left (h : Wired G R W f g p) : Facing G R W f g p (slots W) := by
  refine ⟨fun _ hk => h.outside hk,h.gate_inj,?_⟩
  intro i hi j hj
  rw [G.mem_swap,h.adj_iff hj hi]
  exact ⟨fun ⟨k,hk,a,b⟩ => ⟨k,mem_gateSet.mpr ⟨hk,b⟩,a⟩,
    fun ⟨k,hk,a⟩ => ⟨k,(mem_gateSet.mp hk).1,a,(mem_gateSet.mp hk).2⟩⟩

theorem Wired.right (h : Wired G R W f g p) : Facing G W R g f (slots W) p := by
  refine ⟨fun _ hk => h.small (h.len.symm ▸ hk),h.slot_inj,?_⟩
  intro i hi j hj
  rw [h.adj_iff hi hj]
  exact ⟨fun ⟨k,hk,a,b⟩ => ⟨k,mem_gateSet.mpr ⟨h.len ▸ hk,a⟩,b⟩,
    fun ⟨k,hk,b⟩ => ⟨k,h.len.symm ▸ (mem_gateSet.mp hk).1,(mem_gateSet.mp hk).2,b⟩⟩

namespace Facing

theorem index_lt (h : Facing G R W f g l m) (hk : k ∈ gateSet l i) :
    m.getD k 0 < W.length := h.far_lt _ (mem_gateSet.mp hk).1

variable [DecidableEq V]

theorem real_inj (h : Facing G R W f g l m) (mw : (G.restrict S).Models W g) (i : ℕ) :
    Set.InjOn (fun k => g (m.getD k 0)) (↑(gateSet l i) : Set ℕ) :=
  fun _ hk _ ht he => h.inj i hk ht
    (mw.inj (mem_range.mpr (h.index_lt hk)) (mem_range.mpr (h.index_lt ht)) he)

theorem inter (h : Facing G R W f g l m) (hi : i < R.length)
    {Y : Finset ℕ} (hy : Y ⊆ range W.length) :
    G.nb (f i) ∩ Y.image g =
      ((gateSet l i).filter (fun k => m.getD k 0 ∈ Y)).image (fun k => g (m.getD k 0)) := by
  ext v
  rw [mem_inter,mem_image,mem_image]
  constructor
  · rintro ⟨he,j,hj,rfl⟩
    obtain ⟨k,hk,rfl⟩ := (h.edges i hi j (mem_range.mp (hy hj))).mp he
    exact ⟨k,mem_filter.mpr ⟨hk,hj⟩,rfl⟩
  rintro ⟨k,hk,rfl⟩
  obtain ⟨hk,hj⟩ := mem_filter.mp hk
  exact ⟨(h.edges i hi _ (h.index_lt hk)).mpr ⟨k,hk,rfl⟩,_,hj,rfl⟩

theorem far (h : Facing G R W f g l m) (mw : (G.restrict (G.verts \ S)).Models W g)
    (hi : i < R.length) :
    G.nb (f i) \ S = (gateSet l i).image (fun k => g (m.getD k 0)) := by
  have he := h.inter hi (Subset.refl (range W.length))
  rw [← mw.verts,G.restrict_verts sdiff_subset,← inter_sdiff_assoc,
    inter_eq_left.mpr (G.nb_sub _),
    filter_true_of_mem (fun k hk => mem_range.mpr (h.index_lt hk))] at he
  exact he

end Facing
end Chroma.Short
end

/- ShortGateDraw -/
section
namespace Chroma.Short
open Finset OS

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {R W : Table} {f g : ℕ → V} {p l m : List ℕ} {c w : ℕ → Hue}

theorem Facing.meets (h : Facing G R W f g l m) (mw : (G.restrict (G.verts \ S)).Models W g)
    {q : V → Hue} (hq : ∀ i < W.length, q (g i) = w i)
    (hm : Meets R c (gateHues l m w) (gateSum l m w)) :
    Meets R c (G.farHues S f q) (G.farSum S f q) := by
  refine ⟨hm.1,?_⟩
  intro i hi hd
  have hues : G.farHues S f q i = gateHues l m w i := by
    rw [Frame.farHues,h.far mw hi,image_image,gateHues]
    exact image_congr fun _ hk => hq _ (h.index_lt hk)
  have total : G.farSum S f q i = gateSum l m w i := by
    rw [Frame.farSum,h.far mw hi,sum_image (h.real_inj mw i),gateSum]
    exact sum_congr rfl fun _ hk => congrArg Fin.val (hq _ (h.index_lt hk))
  rw [hues,total]
  exact hm.2 i hi hd

/-- Matching on the exact wire list suffices for the whole cubic frame. -/
theorem Wired.fill (h : Wired G R W f g p) (hc : G.Cubic) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models R f) (mw : (G.restrict (G.verts \ S)).Models W g)
    (hr : WellFormed R) (hw : WellFormed W) (hm : GateFit R W p c w) :
    G.Filled := by
  have mr' : (G.restrict (G.verts \ (G.verts \ S))).Models R f := by
    rwa [sdiff_sdiff_self_left,inter_eq_right.mpr hs]
  obtain ⟨r,hf,pr⟩ := mr.draw_piece hc hs hr c
  obtain ⟨s,hg,pw⟩ := mw.draw_piece hc sdiff_subset hw w
  exact (pr s (h.left.meets mw hg hm.1)).combine (pw r (h.right.meets mr' hf hm.2))

theorem gate_fill (hc : G.Cubic) (hs : S ⊆ G.verts) (mr : (G.restrict S).Models R f)
    (mw : (G.restrict (G.verts \ S)).Models W g) (hr : WellFormed R) (hw : WellFormed W)
    (solve : ∀ p, Wired G R W f g p → ∃ c w, GateFit R W p c w) : G.Filled := by
  obtain ⟨p,h⟩ := wire hc hs mr mw hr hw
  obtain ⟨c,w,hm⟩ := solve p h
  exact h.fill hc hs mr mw hr hw hm

end Chroma.Short
end

/- ShortGateCuts -/
section
namespace Chroma.Short
open Finset OS

variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V}
  {R W : Table} {f g : ℕ → V} {p l m : List ℕ} {X Y : Finset ℕ}

theorem row_sub (mr : (G.restrict S).Models R f) (hx : X ⊆ range R.length) :
    X.image f ⊆ S :=
  fun _ hv => (mem_inter.mp (mr.copy.verts (image_subset_image hx hv))).2

theorem row_size (mr : (G.restrict S).Models R f) (hx : X ⊆ range R.length) :
    (X.image f).card = X.card := card_image_of_injOn (mr.inj.mono hx)

theorem row_cross (hc : G.Cubic) (mr : (G.restrict S).Models R f)
    (hr : WellFormed R) (hx : X ⊆ range R.length) :
    G.cross (X.image f) = rowCut R X := by
  rw [Frame.cross,sum_image (mr.inj.mono hx),rowCut]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp (hx hi)
  have he := mem_inter.mp (mr.copy.verts (mem_image_of_mem f (hx hi)))
  have inj : Set.InjOn f (↑(typed R i) ∪ ↑X) := mr.inj.mono (Set.union_subset (hr i h) hx)
  have e : G.nb (f i) ∩ X.image f = (typed R i ∩ X).image f := by
    rw [image_inter_of_injOn _ _ inj,← mr.nb _ h,G.restrict_nb he.2,inter_assoc,
      inter_eq_right.mpr (row_sub mr hx)]
  have eq := card_sdiff_add_card_inter (G.nb (f i)) (X.image f)
  have inj' : Set.InjOn f (↑(typed R i ∩ X) : Set ℕ) :=
    mr.inj.mono (Subset.trans inter_subset_right hx)
  rw [e,card_image_of_injOn inj',hc _ he.1] at eq
  omega

theorem Facing.edge_count (h : Facing G R W f g l m)
    (mr : (G.restrict S).Models R f) (mw : (G.restrict T).Models W g)
    (hx : X ⊆ range R.length) (hy : Y ⊆ range W.length) :
    (∑ x ∈ X.image f, (G.nb x ∩ Y.image g).card) =
      ((range l.length).filter (fun k => l.getD k 0 ∈ X ∧ m.getD k 0 ∈ Y)).card := by
  let A := (range l.length).filter (fun k => l.getD k 0 ∈ X ∧ m.getD k 0 ∈ Y)
  have hm : Set.MapsTo (fun k => l.getD k 0) (↑A : Set ℕ) (↑X : Set ℕ) :=
    fun _ hk => (mem_filter.mp hk).2.1
  rw [sum_image (mr.inj.mono hx),card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun i hi => ?_
  have inj : Set.InjOn (fun k => g (m.getD k 0))
      (↑((gateSet l i).filter (fun k => m.getD k 0 ∈ Y)) : Set ℕ) :=
    (h.real_inj mw i).mono (filter_subset _ _)
  rw [h.inter (mem_range.mp (hx hi)) hy,card_image_of_injOn inj]
  congr 1
  ext k
  simp only [A,mem_filter,mem_gateSet,mem_range]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,b.symm ▸ hi,c⟩,b⟩,fun ⟨⟨a,_,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

private theorem cross_half (G : Frame V) (hd : Disjoint S T) :
    (∑ x ∈ S, (G.nb x \ (S ∪ T)).card) + (∑ x ∈ S, (G.nb x ∩ T).card) = G.cross S := by
  rw [← sum_add_distrib,Frame.cross]
  refine sum_congr rfl fun x _ => ?_
  have h₁ : (G.nb x \ S) \ T = G.nb x \ (S ∪ T) := by
    ext y
    simp only [mem_sdiff,mem_union]
    tauto
  have h₂ : (G.nb x \ S) ∩ T = G.nb x ∩ T := by
    rw [sdiff_inter_right_comm,sdiff_eq_self_of_disjoint (hd.symm.mono_left inter_subset_right)]
  rw [← h₁,← h₂,card_sdiff_add_card_inter]

namespace Wired

theorem sub (_h : Wired G R W f g p) (hs : S ⊆ G.verts) (mr : (G.restrict S).Models R f)
    (mw : (G.restrict (G.verts \ S)).Models W g) (hx : X ⊆ range R.length)
    (hy : Y ⊆ range W.length) : X.image f ∪ Y.image g ⊆ G.verts :=
  union_subset (Subset.trans (row_sub mr hx) hs) (Subset.trans (row_sub mw hy) sdiff_subset)

theorem size (_h : Wired G R W f g p) (_hs : S ⊆ G.verts) (mr : (G.restrict S).Models R f)
    (mw : (G.restrict (G.verts \ S)).Models W g) (hx : X ⊆ range R.length)
    (hy : Y ⊆ range W.length) : (X.image f ∪ Y.image g).card = X.card + Y.card := by
  rw [card_union_of_disjoint (disjoint_sdiff.mono (row_sub mr hx) (row_sub mw hy)),
    row_size mr hx,row_size mw hy]

/-- Each chosen cross-edge removes one boundary unit from each shore. -/
theorem cross (h : Wired G R W f g p) (hc : G.Cubic) (_hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models R f) (mw : (G.restrict (G.verts \ S)).Models W g)
    (hr : WellFormed R) (hw : WellFormed W) (hx : X ⊆ range R.length)
    (hy : Y ⊆ range W.length) : G.cross (X.image f ∪ Y.image g) = gateCut R W p X Y := by
  have hd := disjoint_sdiff.mono (row_sub mr hx) (row_sub mw hy)
  have a := cross_half G hd
  have b := cross_half G hd.symm
  have hg : (range (slots W).length).filter (fun k => (slots W).getD k 0 ∈ Y ∧ p.getD k 0 ∈ X) =
      (range p.length).filter (fun k => p.getD k 0 ∈ X ∧ (slots W).getD k 0 ∈ Y) := by
    ext k
    simp only [mem_filter,h.len,and_comm]
  rw [h.left.edge_count mr mw hx hy,row_cross hc mr hr hx] at a
  rw [union_comm,h.right.edge_count mw mr hy hx,hg,row_cross hc mw hw hy] at b
  rw [Frame.cross,sum_union hd,gateCut]
  omega

end Wired
end Chroma.Short
end

/- EarlyMask -/
section
/-! The exceptional exit y has colour zero. All the remaining exits P
have the top colour. The response at y is indexed by the set of hues
coming in at y, and by the trits of the sums coming in at P. -/
namespace Chroma.Short.Early
open Finset OS PortAtlas

structure Sheet where
  width : ℕ
  size : ℕ
  pattern : List ℕ
  rows : List (List Hue × ℕ)

def lookup (E : Finset Hue) : List (List Hue × ℕ) → ℕ
  | [] => 0
  | (e,m) :: t => if e.toFinset = E then m else lookup E t

def admits (R : Table) (y : ℕ) (E : Finset Hue) (w : ℕ) : Bool :=
  decide (pickHue w y = 0 ∧ (0 : Hue) ∉ E ∧ ((typed R y).image (pickHue w) ∪ E).card = 2)

abbrev Layout (R : Table) (y : ℕ) (P : List ℕ) (A : Sheet) : Prop :=
  y < R.length ∧ 3 - (typed R y).card = A.width ∧ P.length = A.size ∧
  y ∉ P ∧ P.map P.idxOf = List.range P.length ∧
  (∀ i ∈ range R.length, (typed R i).card ≠ 3 → i = y ∨ i ∈ P) ∧
  (((slots R).filter (· != y)).map P.idxOf).Perm A.pattern

def checkLeft (R : Table) (y : ℕ) (P : List ℕ) (A : Sheet) (ws : List ℕ) : Bool :=
  checksTable R && decide (Layout R y P A) && ws.all (checksWord R P) &&
    A.rows.all fun b =>
      b.2 &&& masks R P (ws.filter (admits R y b.1.toFinset)) == b.2

structure Front (R : Table) (y : ℕ) (P : List ℕ) (A : Sheet) : Prop where
  well : WellFormed R
  layout : Layout R y P A
  color : ∀ (E : Finset Hue) (r : ℕ → ℕ),
    (lookup E A.rows).testBit (project r P) = true →
      ∃ c : ℕ → Hue, LegalOn R c ∧ c y = 0 ∧ (0 : Hue) ∉ E ∧
        ((typed R y).image c ∪ E).card = 2 ∧
        ∀ i ∈ P, c i = topHue ∧ (innerSum R c i + r i) % 3 ≠ 0

variable {R W : Table} {y i : ℕ} {p P ws : List ℕ} {A : Sheet}

private theorem lookup_pos {L : List (List Hue × ℕ)} {E : Finset Hue} {u : ℕ}
    (h : (lookup E L).testBit u = true) :
    ∃ b ∈ L, b.1.toFinset = E ∧ b.2.testBit u = true := by
  induction L with
  | nil => simp [lookup] at h
  | cons b L ih =>
    obtain ⟨e,m⟩ := b
    rw [lookup] at h
    split at h
    · exact ⟨_,List.mem_cons_self,by assumption,h⟩
    obtain ⟨b,hb,he,hb'⟩ := ih h
    exact ⟨_,List.mem_cons_of_mem _ hb,he,hb'⟩

theorem front_of_check (h : checkLeft R y P A ws = true) : Front R y P A := by
  simp only [checkLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht,hl⟩,hw⟩,ha⟩ := h
  refine ⟨(table_ok ht).1,hl,?_⟩
  intro E r hk
  obtain ⟨b,hb,rfl,hk'⟩ := lookup_pos hk
  have hm := beq_iff_eq.mp (List.all_eq_true.mp ha b hb)
  have hb' := congrArg (fun n : ℕ => n.testBit (project r P)) hm
  simp only [Nat.testBit_and,hk',Bool.true_and] at hb'
  obtain ⟨w,he,hl',hu⟩ := masks_sound ht
    (List.all_eq_true.mpr fun _ he => List.all_eq_true.mp hw _ (List.mem_filter.mp he).1) hb'
  obtain ⟨hc,hd,he'⟩ := of_decide_eq_true (List.mem_filter.mp he).2
  exact ⟨_,hl',hc,hd,he',hu⟩

theorem Front.at_slot (h : Front R y P A) (hp : Wiring R W p) (hi : i < p.length) :
    p.getD i 0 = y ∨ p.getD i 0 ∈ P := by
  have hm := hp.perm.subset (gate_getD_mem hi)
  have hc := List.count_pos_iff.mpr hm
  rw [slot_count (slot_lt hm)] at hc
  exact h.layout.2.2.2.2.2.1 _ (mem_range.mpr (hp.small hi)) (by omega)

end Chroma.Short.Early
end

/- EarlyGrouping -/
section
namespace Chroma.Short.Early
open Finset OS PortAtlas

def spare (W : Table) (q : List ℕ) : List ℕ :=
  (List.range (slots W).length).filter (fun k => !q.contains k)

def values (W : Table) (q : List ℕ) (w : ℕ) : List ℕ :=
  (spare W q).map (fun k => bitPair w ((slots W).getD k 0))

def labels (p P : List ℕ) (W : Table) (q : List ℕ) : List ℕ :=
  (spare W q).map (fun k => P.idxOf (p.getD k 0))

def byGroup : List ℕ → List ℕ → ℕ → ℕ
  | j :: js, a :: as', i => (bif j == i then a else 0) + byGroup js as' i
  | _, _, _ => 0

def orders : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, l => l.dedup.flatMap fun j => (orders n (l.erase j)).map (j :: ·)

theorem in_orders {z l : List ℕ} (h : z.Perm l) : z ∈ orders l.length l := by
  induction z generalizing l with
  | nil => rw [← h.length_eq]; simp [orders]
  | cons a t ih =>
    have h' : t.Perm (l.erase a) := by simpa using h.erase a
    rw [← h.length_eq,List.length_cons,orders]
    refine List.mem_flatMap.mpr ⟨a,List.mem_dedup.mpr (h.subset List.mem_cons_self),
      List.mem_map.mpr ⟨t,?_,rfl⟩⟩
    rw [h'.length_eq]
    exact ih h'

variable {R W : Table} {y i j : ℕ} {p P q : List ℕ} {A : Sheet}

theorem mem_spare : i ∈ spare W q ↔ i < (slots W).length ∧ i ∉ q := by
  simp [spare]

theorem spare_eq (hp : Wiring R W p) (hq : q.toFinset = gateSet p y) :
    spare W q = ((List.range p.length).filter (fun k => p.getD k 0 != y)) := by
  rw [spare,← hp.len]
  apply List.filter_congr
  intro k hk
  have hk' := List.mem_range.mp hk
  rw [Bool.eq_iff_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,
    ← List.mem_toFinset,hq,mem_gateSet,and_iff_right hk',bne_iff_ne]

theorem Front.labels_perm (h : Front R y P A) (hp : Wiring R W p) (hq : q.toFinset = gateSet p y) :
    (labels p P W q).Perm A.pattern := by
  rw [labels,spare_eq hp hq]
  have he := (hp.rest_perm y).map P.idxOf
  rw [List.map_map] at he
  exact he.trans h.layout.2.2.2.2.2.2

private theorem byGroup_map (u : List ℕ) (f g : ℕ → ℕ) (j : ℕ) :
    byGroup (u.map f) (u.map g) j = ((u.filter (fun k => f k == j)).map g).sum := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    by_cases e : f k = j <;> simp [byGroup,ih,e]

private theorem project_map (f g : ℕ → ℕ) (l : List ℕ) :
    project f (l.map g) = project (fun i => f (g i)) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons,project,ih]

private theorem project_congr {f g : ℕ → ℕ} (l : List ℕ) (h : ∀ i ∈ l, f i = g i) :
    project f l = project g l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [project,project,h _ List.mem_cons_self,ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi))]

private theorem Front.index_eq (h : Front R y P A) (hj : j < P.length) (hi : i ∈ P) :
    P.idxOf i = j ↔ i = P.getD j 0 := by
  constructor
  · intro e
    rw [← e,List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hi)]
    exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hi)).symm
  · intro e
    rw [e,List.getD_eq_getElem _ _ hj]
    have hj' : j < (P.map P.idxOf).length := by simpa
    have hj'' : j < (List.range P.length).length := by simpa
    have hv := congrArg (fun l : List ℕ => l.getD j 0) h.layout.2.2.2.2.1
    simpa only [List.getD_eq_getElem _ _ hj',List.getElem_map,
      List.getD_eq_getElem _ _ hj'',List.getElem_range] using hv

private theorem Front.group_eq (h : Front R y P A) (hp : Wiring R W p)
    (hq : q.toFinset = gateSet p y) (hj : j < P.length) :
    ((spare W q).filter (fun k => P.idxOf (p.getD k 0) == j)).toFinset =
      gateSet p (P.getD j 0) := by
  ext k
  rw [List.mem_toFinset,List.mem_filter,mem_spare,← hp.len,← List.mem_toFinset,hq,
    mem_gateSet,beq_iff_eq,mem_gateSet]
  constructor
  · rintro ⟨⟨hk,hn⟩,he⟩
    have hm := (h.at_slot hp hk).resolve_left (fun e => hn ⟨hk,e⟩)
    exact ⟨hk,(h.index_eq hj hm).mp he⟩
  rintro ⟨hk,he⟩
  have hm : p.getD k 0 ∈ P := he.symm ▸ gate_getD_mem hj
  exact ⟨⟨hk,fun e => h.layout.2.2.2.1 (e.2 ▸ hm)⟩,(h.index_eq hj hm).mpr he⟩

theorem Front.projection (h : Front R y P A) (hp : Wiring R W p)
    (hq : q.toFinset = gateSet p y) (w : ℕ) :
    project (gateSum p (slots W) (pickHue w)) P =
      project (byGroup (labels p P W q) (values W q w)) (List.range A.size) := by
  rw [← h.layout.2.2.1]
  conv => lhs; arg 2; rw [← gate_list P]
  rw [project_map]
  refine project_congr _ fun j hj => ?_
  have hd : (spare W q).Nodup := List.nodup_range.filter _
  rw [labels,values,byGroup_map,← List.sum_toFinset _ (hd.filter _),
    h.group_eq hp hq (List.mem_range.mp hj)]
  rfl

end Chroma.Short.Early
end

/- EarlyTest -/
section
namespace Chroma.Short.Early
open Finset OS PortAtlas

def marksAt (W : Table) (q : List ℕ) (i : ℕ) :=
  (gateSet (slots W) i).image fun k => if k ∈ q then (0 : Hue) else topHue

def checkRight (W : Table) (q : List ℕ) (w : ℕ) : Bool :=
  checksWord W [] w && everyIndex (fun i => decide ((typed W i).card ≠ 3 →
    pickHue w i ∉ marksAt W q i ∧
    ((typed W i).image (pickHue w) ∪ marksAt W q i).card = 2)) W.length

def incoming (W : Table) (q : List ℕ) (w : ℕ) :=
  q.toFinset.image (fun k => pickHue w ((slots W).getD k 0))

def accept (A : Sheet) (W : Table) (q d : List ℕ) (w : ℕ) : Bool :=
  (lookup (incoming W q w) A.rows).testBit
    (project (byGroup d (values W q w)) (List.range A.size))

def cover (A : Sheet) (W : Table) (q ws : List ℕ) : Bool :=
  ws.all (checkRight W q) &&
  (orders A.pattern.length A.pattern).all (fun d => ws.any (accept A W q d))

variable {R W : Table} {y i w : ℕ} {p P q ws : List ℕ} {A : Sheet}

private theorem Front.boundary (h : Front R y P A) (hp : Wiring R W p)
    (hq : q.toFinset = gateSet p y) {c : ℕ → Hue}
    (hc : c y = 0) (ht : ∀ j ∈ P, c j = topHue) :
    marksAt W q i = gateHues (slots W) p c i := by
  refine image_congr fun k hk => ?_
  have hk' : k < p.length := hp.len.symm ▸ (mem_gateSet.mp hk).1
  have eqv : k ∈ q ↔ p.getD k 0 = y := by
    rw [← List.mem_toFinset,hq,mem_gateSet,and_iff_right hk']
  by_cases he : p.getD k 0 = y
  · rw [ite_eq_left (eqv.mpr he),he,hc]
  rw [ite_eq_right (mt eqv.mp he),ht _ ((h.at_slot hp hk').resolve_left he)]

theorem Front.color_pair (h : Front R y P A) (hp : Wiring R W p)
    (hq : q.toFinset = gateSet p y) (hw : checkRight W q w = true)
    (ha : accept A W q (labels p P W q) w = true) :
    ∃ c : ℕ → Hue, GateFit R W p c (pickHue w) := by
  rw [checkRight,Bool.and_eq_true,everyIndex_iff] at hw
  rw [accept,← h.projection hp hq] at ha
  obtain ⟨c,hl,hc,hz,he,ht⟩ := h.color _ _ ha
  have hw' : Meets W (pickHue w) (gateHues (slots W) p c) (gateSum (slots W) p c) := by
    refine ⟨(word_ok hw.1).1,fun i hi hd => ?_⟩
    have hm := of_decide_eq_true (hw.2 i hi) hd
    rw [h.boundary hp hq hc (fun j hj => (ht j hj).1)] at hm
    exact ⟨hm.1,.inl hm.2⟩
  refine ⟨c,⟨hl,fun i hi hd => ?_⟩,hw'⟩
  rcases h.layout.2.2.2.2.2.1 i (mem_range.mpr hi) hd with rfl|hi'
  · have ev : incoming W q w = gateHues p (slots W) (pickHue w) i := by
      rw [incoming,hq]; rfl
    exact ⟨by rwa [hc,← ev],.inl (by rwa [← ev])⟩
  refine ⟨?_,.inr (ht i hi')⟩
  intro hn
  obtain ⟨k,hk,hk'⟩ := mem_image.mp hn
  obtain ⟨hkp,hki⟩ := mem_gateSet.mp hk
  have hg : k ∈ gateSet (slots W) ((slots W).getD k 0) :=
    mem_gateSet.mpr ⟨hp.len ▸ hkp,rfl⟩
  have hv := hp.outside hkp
  have hb : (typed W ((slots W).getD k 0)).card ≠ 3 := by
    have hs := card_pos.mpr ⟨k,hg⟩
    rw [gateSet_card,slot_count hv] at hs
    omega
  exact (hw'.2 _ hv hb).1 (mem_image.mpr ⟨k,hg,by rw [hki,hk']⟩)

theorem Front.complete (h : Front R y P A) (hp : Wiring R W p)
    (hq : q.toFinset = gateSet p y) (ht : cover A W q ws = true) :
    ∃ c w, GateFit R W p c w := by
  rw [cover,Bool.and_eq_true] at ht
  obtain ⟨w,hw,ha⟩ := List.any_eq_true.mp (List.all_eq_true.mp ht.2 _
    (in_orders (h.labels_perm hp hq)))
  obtain ⟨c,hc⟩ := h.color_pair hp hq (List.all_eq_true.mp ht.1 w hw) ha
  exact ⟨c,_,hc⟩

end Chroma.Short.Early
end

/- EarlyOpenings -/
section
namespace Chroma.Short.Early
open Finset OS

def openings (W : Table) (width : ℕ) : List (List ℕ) :=
  let s := slots W
  let u := List.range s.length
  if width = 1 then u.map (fun i => [i])
  else u.flatMap fun i =>
    (u.filter (fun j => i < j && s.getD i 0 != s.getD j 0)).map (fun j => [i,j])

variable {R W : Table} {y i j : ℕ} {p P q ws : List ℕ} {A : Sheet}

private theorem pair_open (hp : Wiring R W p) (he : gateSet p y = {i,j})
    (hij : i < j) : [i,j] ∈ openings W 2 := by
  have hi : i ∈ gateSet p y := by rw [he]; simp
  have hj : j ∈ gateSet p y := by rw [he]; simp
  have hi' : i < (slots W).length := hp.len ▸ (mem_gateSet.mp hi).1
  have hj' : j < (slots W).length := hp.len ▸ (mem_gateSet.mp hj).1
  have hn := mt (hp.gate_inj y hi hj) hij.ne
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi',List.mem_map.mpr ⟨j,
    List.mem_filter.mpr ⟨List.mem_range.mpr hj',?_⟩,rfl⟩⟩
  exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hij,bne_iff_ne.mpr hn⟩

theorem Front.opening (h : Front R y P A) (hp : Wiring R W p)
    (hd : A.width = 1 ∨ A.width = 2) :
    ∃ q ∈ openings W A.width, q.toFinset = gateSet p y := by
  have hu := (hp.gate_card h.layout.1).trans h.layout.2.1
  rcases hd with a|a
  · obtain ⟨i,he⟩ := card_eq_one.mp (hu.trans a)
    have hi : i ∈ gateSet p y := he.symm ▸ mem_singleton_self i
    have hi' : i < (slots W).length := hp.len ▸ (mem_gateSet.mp hi).1
    exact ⟨[i],by rw [a]; exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi',rfl⟩,by simp [he]⟩
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp (hu.trans a)
  rw [a]
  rcases hij.lt_or_gt with e|e
  · exact ⟨_,pair_open hp he e,by simp [he]⟩
  rw [Finset.pair_comm] at he
  exact ⟨_,pair_open hp he e,by simp [he]⟩

/-- A double opening at a forbidden small cut is ruled out only after
establishing that every set of six through twelve vertices has cut at least five. -/
def cutRow (W : Table) (q L : List ℕ) : Bool :=
  let Y := L.toFinset
  decide (Y ⊆ range W.length ∧ 3 ≤ Y.card ∧ Y.card ≤ 11 ∧
    (∀ k ∈ q, (slots W).getD k 0 ∈ Y) ∧
    3 + rowCut W Y - 2 * q.toFinset.card < if 5 ≤ Y.card then 5 else 4)

def testRow (useCut : Bool) (A : Sheet) (W : Table) (q : List ℕ) : List ℕ → Bool
  | 0 :: L => useCut && cutRow W q L
  | ws => cover A W q ws

def testRows (useCut : Bool) (A : Sheet) (W : Table) : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | q :: qs, w :: t => testRow useCut A W q w && testRows useCut A W qs t
  | _, _ => false

def test (useCut : Bool) (A : Sheet) (W : Table) (data : List (List ℕ)) : Bool :=
  checksTable W && (A.width == 1 || A.width == 2) &&
    testRows useCut A W (openings W A.width) data

structure Checked (useCut : Bool) (A : Sheet) (W : Table) : Prop where
  well : WellFormed W
  small : A.width = 1 ∨ A.width = 2
  cases : ∀ q ∈ openings W A.width,
    (useCut = true ∧ ∃ L, cutRow W q L = true) ∨ ∃ ws, cover A W q ws = true

variable {b : Bool} {data qs : List (List ℕ)}

private theorem each_row (h : testRows b A W qs data = true) (hq : q ∈ qs) :
    ∃ t, testRow b A W q t = true := by
  induction qs generalizing data with
  | nil => contradiction
  | cons r qs ih =>
    cases data with
    | nil => contradiction
    | cons w data =>
      rw [testRows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl|he
      · exact ⟨w,h.1⟩
      exact ih h.2 he

theorem checked (h : test b A W data = true) : Checked b A W := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  refine ⟨(table_ok h.1.1).1,h.1.2,fun q hq => ?_⟩
  obtain ⟨t,ht⟩ := each_row h.2 hq
  unfold testRow at ht
  split at ht
  · rw [Bool.and_eq_true] at ht
    exact .inl ⟨ht.1,_,ht.2⟩
  exact .inr ⟨_,ht⟩

end Chroma.Short.Early
end

/- OpenRespBase -/
section
namespace Chroma.Short

/-- In order, the four double exits of start41, then the two distinct
positions of start4. Each bit describes the four sums at the remaining exits. -/
def roleMask (role : ℕ) : ℕ :=
  [2417556203093153089060851,2412450652083469822983528,2417777816219130365643480,
    2071772271083901111238656,2035347718349427727863215,8717408078335479].getD role 0

def accept (role f s t u : ℕ) : Bool :=
  (roleMask role).testBit (f + 3*s + 9*t + 27*u)

end Chroma.Short
end

/- OpenWordDef -/
section
namespace Chroma.Short
open Finset OS

def openRest (W : Table) (a b : ℕ) := ((slots W).erase a).erase b

def openHues (W : Table) (a b i : ℕ) : Finset Hue :=
  (if i = a ∨ i = b then {0} else ∅) ∪
    (if (typed W i).card + (if i = a ∨ i = b then 1 else 0) < 3
      then {topHue} else ∅)

structure WLit (W : Table) (a b : ℕ) (w : ℕ → Hue) : Prop where
  legal : LegalOn W w
  marks : ∀ i < W.length, w i ∉ openHues W a b i ∧
    ((typed W i).image w ∪ openHues W a b i).card = 2
  pair : ({1,w a,w b} : Finset Hue).card = 2
  left : w a ≠ 0
  right : w b ≠ 0
  finite : ∀ i ∈ openRest W a b, w i ≠ topHue

def Resp9 (roles : ℕ) (W : Table) (a b : ℕ) : Prop :=
  ∀ role < roles, ∀ f g h i j k l : ℕ, [f,g,h,i,j,k,l].Perm (openRest W a b) →
    ∃ w, WLit W a b w ∧ accept role (w f).val
      (((w g).val + (w h).val) % 3) (((w i).val + (w j).val) % 3)
      (((w k).val + (w l).val) % 3) = true

def Resp10 (W : Table) (a b : ℕ) : Prop :=
  ∀ f g h i j k l m : ℕ, [f,g,h,i,j,k,l,m].Perm (openRest W a b) →
    ∃ w w' r, WLit W a b w ∧ WLit W a b w' ∧
      ((w f).val + (w g).val) % 3 ≠ 0 ∧ ((w' f).val + (w' g).val) % 3 ≠ 0 ∧
      ∀ x ∈ [h,i,j,k,l,m], ((w x).val + (w' x).val) % 3 = r

end Chroma.Short
end

/- EarlyBlock -/
section
namespace Chroma.Short.Early
open Finset

variable {R W : Table} {y : ℕ} {p P q L : List ℕ} {A : Sheet} {b : Bool}
  {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {f g : ℕ → V}

theorem Front.forbidden (h : Front R y P A) (hp : Wired G R W f g p)
    (hq : q.toFinset = gateSet p y) (hw : WellFormed W) (hL : cutRow W q L = true)
    (hl : G.Level) (ht : G.NoSmallFour) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models R f) (mw : (G.restrict (G.verts \ S)).Models W g) : False := by
  unfold cutRow at hL
  obtain ⟨hY,hlo,hhi,hk,hbad⟩ := of_decide_eq_true hL
  have hx : {y} ⊆ range R.length := singleton_subset_iff.mpr (mem_range.mpr h.layout.1)
  have hs' := hp.sub hs mr mw hx hY
  have hc := hp.size hs mr mw hx hY
  rw [card_singleton] at hc
  have hh := hp.cross hl.cubic hs mr mw h.well hw hx hY
  have he : ((range p.length).filter (fun k => p.getD k 0 ∈ ({y} : Finset ℕ) ∧
      (OS.slots W).getD k 0 ∈ L.toFinset)) = q.toFinset := by
    ext k
    rw [mem_filter,mem_range,mem_singleton,hq,mem_gateSet]
    refine ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,z.2,?_⟩⟩
    exact hk k (List.mem_toFinset.mp (hq.symm ▸ mem_gateSet.mpr z))
  rw [gateCut,he] at hh
  have hb : rowCut R {y} ≤ 3 := by simp [rowCut]
  have h16 := hl.size
  have hc' := card_sdiff_add_card_eq_card hs'
  split at hbad
  · have := ht _ hs' (by omega) (by omega)
    omega
  have := hl.three _ hs' (by omega) (by omega)
  omega

theorem Front.reject (h : Front R y P A) (hw : Checked b A W)
    (hl : G.Level) (ht : b = true → G.NoSmallFour) (hs : S ⊆ G.verts)
    (hr : (G.restrict S).Has R) (hm : (G.restrict (G.verts \ S)).Has W) : False := by
  obtain ⟨f,mr⟩ := hr
  obtain ⟨g,mw⟩ := hm
  obtain ⟨p,hp⟩ := wire hl.cubic hs mr mw h.well hw.well
  obtain ⟨q,hq,he⟩ := h.opening hp.toWiring hw.small
  rcases hw.cases _ hq with ⟨hc,L,hL⟩|⟨ws,hw'⟩
  · exact h.forbidden hp he hw.well hL hl (ht hc) hs mr mw
  obtain ⟨c,w,hcw⟩ := h.complete hp.toWiring he hw'
  exact hl.least.bad (hp.fill hl.cubic hs mr mw h.well hw.well hcw).paint

theorem order_eq (hs : S ⊆ G.verts) (hr : (G.restrict S).Has R)
    (hm : (G.restrict (G.verts \ S)).Has W) : G.verts.card = W.length + R.length := by
  rw [← hr.verts_card,← hm.verts_card,G.restrict_verts hs,G.restrict_verts sdiff_subset]
  exact (card_sdiff_add_card_eq_card hs).symm

end Chroma.Short.Early
end

/- OpenPairDef -/
section
namespace Chroma.Short
open OS

def double4 : List ℕ := [4,6,7,8]

def double41 : List ℕ := [7,8,9,10]

def double6 : List ℕ := [6,7,8,9]

def OpenPair (W : Table) (p D : List ℕ) (m : ℕ) : Prop :=
  ∃ y a b, y ∈ D ∧ a < b ∧ b < 16 ∧ (a,y) ∈ (slots W).zip p ∧ (b,y) ∈ (slots W).zip p ∧
    m.testBit (a*16+b)

end Chroma.Short
end
