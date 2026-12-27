import Mathlib

private def TL.shape := fun (S : Finset ℕ) (H : ℕ → ℕ → ℂ) =>
 (∀ i ∈ S, H i i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
  H j i = star (H i j) ∧ ‖H i j‖ = 1
namespace TL
open Finset
open scoped Classical
noncomputable section
private def tri := fun (S : Finset ℕ) (P : ℕ → ℕ → ℕ → Prop) =>
 ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j < l → P i j l
private def val := fun (H : ℕ → ℕ → ℂ) (i j l : ℕ) => (H i j * H j l * H l i).re
private def exactOn := fun (c : ℕ → ℕ → ℕ → ℝ) (S : Finset ℕ) =>
 ∃ H, shape S H ∧ tri S (fun i j l => val H i j l = c i j l)
private def localOn := fun (c : ℕ → ℕ → ℕ → ℝ) (V : Finset ℕ) (r : ℕ) =>
 ∀ S : Finset ℕ, S ⊆ V → S.card ≤ r → exactOn c S
private def bounded := fun (c : ℕ → ℕ → ℕ → ℝ) (V : Finset ℕ) (k : ℕ) =>
 tri V (fun i j l => |c i j l| < 1) ∧
 ∀ i ∈ V.erase 0, ∀ a : ℝ,
  (((V.erase 0).erase i).filter fun j => |c 0 (min i j) (max i j)| = a).card ≤ k
private def normed (c : ℕ → ℕ → ℕ → ℝ) (S : Finset ℕ) (F : ℕ → ℕ → ℂ) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, i < j → ‖F i j‖ = 1 ∧ (F i j).re = c 0 i j) ∧
  tri S (fun i j k => (F i j * F j k * star (F i k)).re = c i j k)

end
end TL

namespace TL

private lemma equal_or_star (A B : ℂ) (ha : ‖A‖=1) (hb : ‖B‖=1)
    (he : A.re=B.re) : A=B ∨ A=star B := by
  have h : A.im^2 = B.im^2 := by
    rw [← Complex.sq_norm_sub_sq_re,← Complex.sq_norm_sub_sq_re,ha,hb,he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact Or.inl (Complex.ext he h)
  · exact Or.inr (Complex.ext he h)

private lemma product_im (A B : ℂ) (ha : ‖A‖=1) (hb : ‖B‖=1)
    (hne : |A.re| ≠ |B.re|) : (A*B).im ≠ 0 := by
  intro h
  rw [Complex.mul_im] at h
  have he : (A.re * B.im)^2 = (A.im * B.re)^2 := by
    rw [eq_neg_of_add_eq_zero_left h,neg_sq]
  rw [mul_pow,mul_pow,← Complex.sq_norm_sub_sq_re,
    ← Complex.sq_norm_sub_sq_re,ha,hb] at he
  apply hne
  rw [← sq_eq_sq_iff_abs_eq_abs]
  linarith only [he]

private lemma flip_im (D E : ℂ) (hd : D.im ≠ 0)
    (h : (D*star E).re = (D*E).re) : E.im = 0 := by
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im] at h
  exact (mul_eq_zero.mp (show D.im*E.im=0 by linarith only [h])).resolve_left hd

private lemma im_of_strict (A : ℂ) (ha : ‖A‖=1) (h : |A.re| < 1) : A.im ≠ 0 := by
  intro hz
  have hh := Complex.sq_norm_sub_sq_im A
  rw [ha,hz] at hh
  have he : |A.re| = |(1:ℝ)| := (sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith only [hh])
  rw [abs_one] at he
  exact h.ne he

private lemma locks (A B C B' C' : ℂ) (ha : ‖A‖=1) (hb : ‖B‖=1) (hc : ‖C‖=1)
    (hb' : ‖B'‖=1) (hc' : ‖C'‖=1) (hna : |A.re| < 1)
    (hab : |A.re| ≠ |B.re|) (hac : |A.re| ≠ |C.re|) (hbc : |B.re| ≠ |C.re|)
    (hrb : B'.re=B.re) (hrc : C'.re=C.re) (ht : (A*B'*C').re=(A*B*C).re) :
    B'=B ∧ C'=C := by
  rcases equal_or_star B' B hb' hb hrb with h|h <;> subst B'
  · rcases equal_or_star C' C hc' hc hrc with g|g <;> subst C'
    · exact ⟨rfl,rfl⟩
    have hi := flip_im _ _ (product_im A B ha hb hab) ht
    exact ⟨rfl,Complex.ext rfl (show -C.im = C.im by rw [hi,neg_zero])⟩
  rcases equal_or_star C' C hc' hc hrc with g|g <;> subst C'
  · rw [mul_right_comm A (star B) C,mul_right_comm A B C] at ht
    have hi := flip_im _ _ (product_im A C ha hc hac) ht
    exact ⟨Complex.ext rfl (show -B.im = B.im by rw [hi,neg_zero]),rfl⟩
  rw [mul_assoc,mul_assoc A B C,mul_comm (star B) (star C),← star_mul] at ht
  exact (product_im B C hb hc hbc (flip_im A (B*C) (im_of_strict A ha hna) ht)).elim

end TL

namespace TL
open Finset

private lemma normed_iff (c : ℕ → ℕ → ℕ → ℝ) (S : Finset ℕ) (hs : 0 ∉ S) :
    exactOn c (insert 0 S) ↔ ∃ F, normed c S F := by
  have pos (i : ℕ) (hi : i ∈ S) : 0 < i := Nat.pos_of_ne_zero (fun h => hs (h ▸ hi))
  have hsub : S ⊆ insert 0 S := subset_insert _ _
  have hz : 0 ∈ insert 0 S := mem_insert_self _ _
  constructor
  · rintro ⟨H,hh,htri⟩
    let F := fun i j => H 0 i * H i j * H j 0
    have mass (i : ℕ) (hi : i ∈ S) : H 0 i * H i 0 = 1 := by
      obtain ⟨he,hn⟩ := hh.2 0 hz i (hsub hi) (pos i hi).ne
      rw [he,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
      norm_num
    have rev (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
        star (F i j) = F j i := by
      have h1 := (hh.2 0 hz i (hsub hi) (pos i hi).ne).1
      have h2 := (hh.2 i (hsub hi) j (hsub hj) hij.ne).1
      have h3 := (hh.2 j (hsub hj) 0 hz (pos j hj).ne').1
      simp only [F,star_mul]
      rw [h1,h2,h3]
      ring
    refine ⟨F,?_,?_⟩
    · intro i hi j hj hij
      refine ⟨?_,htri 0 hz i (hsub hi) j (hsub hj) (pos i hi) hij⟩
      dsimp only [F]
      rw [norm_mul,norm_mul,(hh.2 0 hz i (hsub hi) (pos i hi).ne).2,
        (hh.2 i (hsub hi) j (hsub hj) hij.ne).2,
        (hh.2 j (hsub hj) 0 hz (pos j hj).ne').2,one_mul,one_mul]
    intro i hi j hj k hk hij hjk
    have he : F i j * F j k * F k i =
        H i j * H j k * H k i * (H 0 i * H i 0) * (H 0 j * H j 0) * (H 0 k * H k 0) := by
      unfold F
      ring
    rw [rev i k hi hk (hij.trans hjk),he,mass i hi,mass j hj,mass k hk,mul_one,mul_one,mul_one]
    exact htri i (hsub hi) j (hsub hj) k (hsub hk) hij hjk
  rintro ⟨F,hF⟩
  let H := fun i j : ℕ => if i = j then (0:ℂ) else if i = 0 ∨ j = 0 then 1
    else if i < j then F i j else star (F j i)
  have rev (i j : ℕ) (hij : i ≠ j) : H j i = star (H i j) := by
    by_cases h0 : i = 0 ∨ j = 0
    · simp [H,hij,hij.symm,h0,h0.symm]
    have h0' : ¬ (j = 0 ∨ i = 0) := fun h => h0 h.symm
    rcases lt_or_gt_of_ne hij with h|h <;>
      simp [H,hij,hij.symm,h0,h0',h,not_lt.mpr h.le]
  have hp (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) : H i j = F i j := by
    simp [H,hij,hij.ne,(pos i hi).ne',(pos j hj).ne']
  have hup (i j : ℕ) (hi : i ∈ insert 0 S) (hj : j ∈ insert 0 S) (hij : i < j) :
      ‖H i j‖ = 1 := by
    have hj' := (mem_insert.mp hj).resolve_left (by omega)
    rcases mem_insert.mp hi with rfl|hi
    · simp [H,hij.ne]
    rw [hp i j hi hj' hij]
    exact (hF.1 i hi j hj' hij).1
  refine ⟨H,⟨fun i _ => by simp [H],?_⟩,?_⟩
  · intro i hi j hj hij
    refine ⟨rev i j hij,?_⟩
    rcases lt_or_gt_of_ne hij with h|h
    · exact hup i j hi hj h
    rw [rev j i hij.symm,norm_star,hup j i hj hi h]
  intro i hi j hj k hk hij hjk
  have hj' := (mem_insert.mp hj).resolve_left (by omega)
  have hk' := (mem_insert.mp hk).resolve_left (by omega)
  rw [val,rev i k (hij.trans hjk).ne,hp j k hj' hk' hjk]
  rcases mem_insert.mp hi with rfl|hi
  · have h0 (l : ℕ) (hl : l ∈ S) : H 0 l = 1 := by simp [H,(pos l hl).ne]
    rw [h0 j hj',h0 k hk',star_one,one_mul,mul_one]
    exact (hF.1 j hj' k hk' hjk).2
  rw [hp i j hi hj' hij,hp i k hi hk' (hij.trans hjk)]
  exact hF.2 i hi j hj' k hk' hij hjk

private lemma normed_star {c S F} (h : normed c S F) :
    normed c S (fun i j => star (F i j)) := by
  constructor
  · intro i hi j hj hij
    exact ⟨(norm_star _).trans (h.1 i hi j hj hij).1,(h.1 i hi j hj hij).2⟩
  intro i hi j hj k hk hij hjk
  have he : star (F i j) * star (F j k) * star (star (F i k)) =
      star (F i j * F j k * star (F i k)) := by
    simp only [star_mul]
    ring
  rw [he]
  exact h.2 i hi j hj k hk hij hjk

end TL

namespace TL
open Finset

private lemma edge_diff {c : ℕ → ℕ → ℕ → ℝ} {V : Finset ℕ} (hb : bounded c V 1)
    {i j k : ℕ} (hi : i ∈ V.erase 0) (hj : j ∈ V.erase 0) (hk : k ∈ V.erase 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |c 0 (min i j) (max i j)| ≠ |c 0 (min i k) (max i k)| := by
  intro he
  apply hjk
  exact (card_le_one_iff.mp (hb.2 i hi |c 0 (min i k) (max i k)|))
    (mem_filter.mpr ⟨mem_erase.mpr ⟨hij.symm,hj⟩,he⟩)
    (mem_filter.mpr ⟨mem_erase.mpr ⟨hik.symm,hk⟩,rfl⟩)

private lemma rigid {c : ℕ → ℕ → ℕ → ℝ} {V S R : Finset ℕ} {F G : ℕ → ℕ → ℂ}
    (hb : bounded c V 1) (hz : 0 ∈ V) (hs : S ⊆ V.erase 0)
    (hf : normed c S F) (hg : normed c R G) (i j k : ℕ)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hi' : i ∈ R) (hj' : j ∈ R) (hk' : k ∈ R)
    (hij : i < j) (hjk : j < k) (e : F i j = G i j) :
    F i k = G i k ∧ F j k = G j k := by
  have hik := hij.trans hjk
  obtain ⟨ha,ra⟩ := hf.1 i hi j hj hij
  obtain ⟨hbf,rb⟩ := hf.1 j hj k hk hjk
  obtain ⟨hcf,rc⟩ := hf.1 i hi k hk hik
  obtain ⟨hbg,rb'⟩ := hg.1 j hj' k hk' hjk
  obtain ⟨hcg,rc'⟩ := hg.1 i hi' k hk' hik
  have hna : |(F i j).re| < 1 := by
    rw [ra]
    exact hb.1 0 hz i (mem_erase.mp (hs hi)).2 j (mem_erase.mp (hs hj)).2
      (Nat.pos_of_ne_zero (mem_erase.mp (hs hi)).1) hij
  have hab := edge_diff hb (hs hj) (hs hi) (hs hk) hij.ne' hjk.ne hik.ne
  have hac := edge_diff hb (hs hi) (hs hj) (hs hk) hij.ne hik.ne hjk.ne
  have hbc := edge_diff hb (hs hk) (hs hj) (hs hi) hjk.ne' hik.ne' hij.ne'
  simp only [min_eq_left hij.le,min_eq_left hik.le,min_eq_left hjk.le,
    min_eq_right hij.le,min_eq_right hik.le,min_eq_right hjk.le,
    max_eq_left hij.le,max_eq_left hik.le,max_eq_left hjk.le,
    max_eq_right hij.le,max_eq_right hik.le,max_eq_right hjk.le] at hab hac hbc
  have ht : (F i j * G j k * star (G i k)).re = (F i j * F j k * star (F i k)).re := by
    rw [hf.2 i hi j hj k hk hij hjk,e,hg.2 i hi' j hj' k hk' hij hjk]
  have hh := locks (F i j) (F j k) (star (F i k)) (G j k) (star (G i k))
    ha hbf (by rw [norm_star,hcf]) hbg (by rw [norm_star,hcg]) hna
    (by rw [ra,rb]; exact hab)
    (by change |(F i j).re| ≠ |(F i k).re|; rw [ra,rc]; exact hac)
    (by change |(F j k).re| ≠ |(F i k).re|; rw [rb,rc]; exact hbc)
    (rb'.trans rb.symm) (rc'.trans rc.symm) ht
  exact ⟨star_injective hh.2.symm,hh.1.symm⟩

end TL

namespace TL
open Finset

private lemma align {c : ℕ → ℕ → ℕ → ℝ} {S R : Finset ℕ} {G F : ℕ → ℕ → ℂ}
    (hg : normed c S G) (hf : normed c R F)
    (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hi' : i ∈ R) (hj' : j ∈ R) (hij : i < j) :
    ∃ E, normed c S E ∧ E i j = F i j := by
  obtain ⟨hu,hr⟩ := hg.1 i hi j hj hij
  obtain ⟨hu',hr'⟩ := hf.1 i hi' j hj' hij
  rcases equal_or_star _ _ hu' hu (hr'.trans hr.symm) with e|e
  · exact ⟨G,hg,e.symm⟩
  · exact ⟨_,normed_star hg,e.symm⟩

private lemma glue (N : ℕ) (hN : 1 ≤ N) (c : ℕ → ℕ → ℕ → ℝ)
    (hb : bounded c (range N) 1) (hl : localOn c (range N) 5) :
    exactOn c (range N) := by
  classical
  by_cases hsmall : N ≤ 5
  · exact hl _ (Subset.refl _) (by simpa)
  let V := (range N).erase 0
  have hz : 0 ∈ range N := mem_range.mpr hN
  have hone : 1 ∈ V := mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩
  have htwo : 2 ∈ V := mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩
  have lo (i : ℕ) (hi : i ∈ V) : 1 ≤ i := Nat.pos_of_ne_zero (mem_erase.mp hi).1
  have small (S : Finset ℕ) (hs : S ⊆ V) (hn : S.card ≤ 4) : ∃ F, normed c S F := by
    have hn0 : 0 ∉ S := fun h => notMem_erase _ _ (hs h)
    apply (normed_iff c S hn0).mp
    exact hl _ (insert_subset hz (hs.trans (erase_subset _ _))) (by rw [card_insert_of_notMem hn0]; omega)
  let B := ({1,2} : Finset ℕ)
  have bs : B ⊆ V := insert_subset hone (singleton_subset_iff.mpr htwo)
  have bh : B.card ≤ 2 := by decide
  obtain ⟨F,hf⟩ := small B bs (by omega)
  let P := fun i j : ℕ => insert i (insert j B)
  have ps (i j : ℕ) (hi : i ∈ V) (hj : j ∈ V) : P i j ⊆ V :=
    insert_subset hi (insert_subset hj bs)
  have p1 (i j : ℕ) : 1 ∈ P i j := by simp [P,B]
  have p2 (i j : ℕ) : 2 ∈ P i j := by simp [P,B]
  have pl (i j : ℕ) : i ∈ P i j := mem_insert_self _ _
  have pr (i j : ℕ) : j ∈ P i j := by simp [P]
  have pick (i j : ℕ) (hi : i ∈ V) (hj : j ∈ V) :
      ∃ G, normed c (P i j) G ∧ G 1 2 = F 1 2 := by
    obtain ⟨G,hg⟩ := small _ (ps i j hi hj) (by
      unfold P
      have := card_insert_le i (insert j B)
      have := card_insert_le j B
      omega)
    exact align hg hf 1 2 (p1 i j) (p2 i j) (by simp [B]) (by simp [B]) (by decide)
  choose! G hg using pick
  have agree (i j u v b : ℕ) (hi : i ∈ V) (hj : j ∈ V)
      (hu : u ∈ V) (hv : v ∈ V) (hb' : 1 < b)
      (h₁ : b ∈ P i j) (h₂ : b ∈ P u v) : G i j 1 b = G u v 1 b := by
    have h := hg i j hi hj
    have h' := hg u v hu hv
    have he := h.2.trans h'.2.symm
    by_cases he' : b = 2
    · rwa [he']
    exact (rigid hb hz (ps i j hi hj) h.1 h'.1 1 2 b (p1 i j) (p2 i j) h₁
      (p1 u v) (p2 u v) h₂ (by decide) (by omega) he).1
  have full : normed c V (fun i j => G i j i j) := by
    refine ⟨fun i hi j hj ij => (hg i j hi hj).1.1 i (pl i j) j (pr i j) ij,?_⟩
    intro i hi j hj k hk hij hjk
    have hijk := hg i j hi hj
    have hik := hg i k hi hk
    have hjk' := hg j k hj hk
    have hi1 := lo i hi
    change (G i j i j * G j k j k * star (G i k i k)).re = c i j k
    by_cases h1 : i = 1
    · subst i
      rw [agree 1 j j k j hi hj hj hk hij (pr 1 j) (pl j k),
        agree 1 k j k k hi hk hj hk (by omega) (pr 1 k) (pr j k)]
      exact hjk'.1.2 1 (p1 j k) j (pl j k) k (pr j k) hij hjk
    have h1i : 1 < i := by omega
    let A := ({1,i,j,k} : Finset ℕ)
    have asub : A ⊆ V := insert_subset hone (insert_subset hi
      (insert_subset hj (singleton_subset_iff.mpr hk)))
    have acard : A.card ≤ 4 := by
      have h₁ := card_insert_le 1 ({i,j,k} : Finset ℕ)
      have h₂ := card_insert_le i ({j,k} : Finset ℕ)
      have h₃ := card_insert_le j ({k} : Finset ℕ)
      rw [card_singleton] at h₃
      unfold A
      omega
    have a1 : 1 ∈ A := by simp [A]
    have ai : i ∈ A := by simp [A]
    have aj : j ∈ A := by simp [A]
    have ak : k ∈ A := by simp [A]
    obtain ⟨H,hH⟩ := small A asub acard
    obtain ⟨E,hE,he⟩ := align hH hijk.1 1 i a1 ai (p1 _ _) (pl _ _) h1i
    have eij := rigid hb hz asub hE hijk.1 1 i j a1 ai aj
      (p1 i j) (pl i j) (pr i j) h1i hij he
    have eik := rigid hb hz asub hE hik.1 1 i k a1 ai ak
      (p1 i k) (pl i k) (pr i k) h1i (hij.trans hjk)
      (he.trans (agree i j i k i hi hj hi hk h1i (pl _ _) (pl _ _)))
    have ejk := rigid hb hz asub hE hjk'.1 1 j k a1 aj ak
      (p1 j k) (pl j k) (pr j k) (h1i.trans hij) hjk
      (eij.1.trans (agree i j j k j hi hj hj hk (h1i.trans hij) (pr _ _) (pl _ _)))
    rw [← eij.2, ← ejk.2, ← eik.2]
    exact hE.2 i ai j aj k ak hij hjk
  have h := (normed_iff c V (notMem_erase _ _)).mpr ⟨_,full⟩
  simpa only [V,insert_erase hz] using h
end TL

namespace TL
open Finset
open scoped Classical
noncomputable section

private def anchor5 (n : ℕ) : ℝ :=
  if n = 5 then 4/5 else if n = 4 ∨ n = 6 then 3/5 else 0

private def c5 (i j k : ℕ) : ℝ :=
  if i = 0 then anchor5 (j+k) else -(7/25)

end
end TL

namespace TL
open Finset
open scoped Classical
noncomputable section

private lemma distinct5 (i j k : ℕ) (hi : 0 < i) (hi' : i < 5)
    (hj : 0 < j) (hj' : j < 5) (hj1 : j ≠ i)
    (hk : 0 < k) (hk' : k < 5) (hk1 : k ≠ i)
    (he : |anchor5 (i+j)| = |anchor5 (i+k)|) : j = k := by
  unfold anchor5 at he
  split_ifs at he <;> norm_num at he <;> omega

private lemma bounded5 : bounded c5 (Finset.range 5) 1 := by
  constructor
  · intro i _ j _ k _ _ _
    unfold c5 anchor5
    split_ifs <;> norm_num
  · intro i hi a
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    simp only [mem_erase,mem_range] at hi hj hk
    have he := hj'.trans hk'.symm
    simp only [c5,↓reduceIte,show min i j + max i j = i+j by omega,
      show min i k + max i k = i+k by omega] at he
    exact distinct5 i j k (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) he

private def z5 : ℂ := ⟨-(7/25), 24/25⟩

private def flat5 (i j : ℕ) : ℂ :=
  if i = j then 0 else if i < j then z5 else star z5

private lemma norm5 (z : ℂ) (hs : z.re * z.re + z.im * z.im = 1) : ‖z‖ = 1 := by
  have h : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm,Complex.normSq_apply,hs]
  nlinarith only [h,norm_nonneg z]

private lemma flat5_exact (S : Finset ℕ) (hn : 0 ∉ S) : exactOn c5 S := by
  have hz : ‖z5‖ = 1 := norm5 z5 (by norm_num [z5])
  refine ⟨flat5,⟨?_,?_⟩,?_⟩
  · intro i _
    simp [flat5]
  · intro i _ j _ h
    rcases lt_or_gt_of_ne h with hh | hh
    · simp [flat5,h,Ne.symm h,hh,not_lt_of_ge hh.le,hz]
    · simp [flat5,h,Ne.symm h,hh,not_lt_of_ge hh.le,hz]
  · intro i hi j _ k _ hij hjk
    have h0 : i ≠ 0 := fun e => hn (e ▸ hi)
    have hik := hij.trans hjk
    simp only [val,c5,flat5,ite_eq_right h0,ite_eq_right hij.ne,ite_eq_right hjk.ne,
      ite_eq_right hik.ne',ite_eq_left hij,ite_eq_left hjk,ite_eq_right (not_lt_of_ge hik.le)]
    norm_num [z5,Complex.star_def,Complex.mul_re,Complex.mul_im]

private def F5 (w i j : ℕ) : ℂ :=
  if i+j = 5 then ⟨4/5,3/5⟩
  else if i+j = 4 ∨ i+j = 6 then ⟨3/5,4/5⟩
  else if w = 1 ∨ w = 4 then ⟨0,-1⟩ else ⟨0,1⟩

private lemma F5_edge (w i j : ℕ) :
    ‖F5 w i j‖ = 1 ∧ (F5 w i j).re = c5 0 i j := by
  unfold F5 c5 anchor5
  simp only [ite_true,↓reduceIte]
  split_ifs <;> constructor
  all_goals first | exact norm5 _ (by norm_num) | (norm_num <;> contradiction)

private lemma F5_triangle (w i j k : ℕ) (hi : 0 < i) (hij : i < j)
    (hjk : j < k) (hk : k < 5) (hw : 0 < w) (hw' : w < 5)
    (hiw : i ≠ w) (hjw : j ≠ w) (hkw : k ≠ w) :
    (F5 w i j * F5 w j k * star (F5 w i k)).re = c5 i j k := by
  have e :
      (i = 1 ∧ j = 2 ∧ k = 3 ∧ w = 4) ∨
      (i = 1 ∧ j = 2 ∧ k = 4 ∧ w = 3) ∨
      (i = 1 ∧ j = 3 ∧ k = 4 ∧ w = 2) ∨
      (i = 2 ∧ j = 3 ∧ k = 4 ∧ w = 1) := by omega
  rcases e with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    norm_num [c5,F5,Complex.star_def,Complex.mul_re,Complex.mul_im]

private lemma local5 : localOn c5 (Finset.range 5) 4 := by
  intro S hs hc
  by_cases hz : 0 ∈ S
  · obtain ⟨w,hw,hw'⟩ : ∃ w ∈ Finset.range 5, w ∉ S := by
      by_contra! h
      have h5 := card_le_card (show Finset.range 5 ⊆ S from fun i hi => h i hi)
      rw [card_range] at h5
      omega
    have hn : w ≠ 0 := fun h => hw' (h.symm ▸ hz)
    have he : insert 0 (S.erase 0) = S := insert_erase hz
    rw [← he]
    apply (normed_iff c5 _ (notMem_erase _ _)).mpr
    refine ⟨F5 w, ?_, ?_⟩
    · intro i _ j _ _
      exact F5_edge w i j
    · intro i hi j hj k hk hij hjk
      obtain ⟨hi0,hi⟩ := mem_erase.mp hi
      obtain ⟨_,hj⟩ := mem_erase.mp hj
      obtain ⟨_,hk⟩ := mem_erase.mp hk
      have hnw (u : ℕ) (hu : u ∈ S) : u ≠ w := fun h => hw' (h ▸ hu)
      exact F5_triangle w i j k (Nat.pos_of_ne_zero hi0) hij hjk (mem_range.mp (hs hk))
        (Nat.pos_of_ne_zero hn) (mem_range.mp hw) (hnw i hi) (hnw j hj) (hnw k hk)
  · exact flat5_exact S hz

end
end TL

namespace TL
open Finset

private lemma forced5 (A B C : ℂ)
    (ha : ‖A‖=1 ∧ A.re=0) (hb : ‖B‖=1 ∧ B.re=3/5)
    (hc : ‖C‖=1 ∧ C.re=4/5) (ht : (A*B*star C).re= -(7/25)) :
    B.im = 4/5*A.im ∧ C.im = 3/5*A.im := by
  have hA := Complex.sq_norm_sub_sq_im A
  have hB := Complex.sq_norm_sub_sq_im B
  have hC := Complex.sq_norm_sub_sq_im C
  rw [ha.1,ha.2] at hA
  rw [hb.1,hb.2] at hB
  rw [hc.1,hc.2] at hC
  have a : A.im = 1 ∨ A.im = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith only [hA])
  have b : B.im = 4/5 ∨ B.im = -(4/5) := sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith only [hB])
  have c : C.im = 3/5 ∨ C.im = -(3/5) := sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith only [hC])
  simp only [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    ha.2,hb.2,hc.2] at ht
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;>
    (norm_num [a,b,c] at ht <;> norm_num [a,b,c])

private lemma fail5 : ¬ exactOn c5 (Finset.range 5) := by
  intro h
  have he : insert 0 ({1,2,3,4} : Finset ℕ) = range 5 := by decide
  rw [← he] at h
  obtain ⟨F,hF⟩ := (normed_iff c5 {1,2,3,4} (by decide)).mp h
  have h12 := hF.1 1 (by decide) 2 (by decide) (by decide)
  have h13 := hF.1 1 (by decide) 3 (by decide) (by decide)
  have h14 := hF.1 1 (by decide) 4 (by decide) (by decide)
  have h23 := hF.1 2 (by decide) 3 (by decide) (by decide)
  have h24 := hF.1 2 (by decide) 4 (by decide) (by decide)
  have h34 := hF.1 3 (by decide) 4 (by decide) (by decide)
  have t123 := hF.2 1 (by decide) 2 (by decide) 3 (by decide) (by decide) (by decide)
  have t124 := hF.2 1 (by decide) 2 (by decide) 4 (by decide) (by decide) (by decide)
  have t134 := hF.2 1 (by decide) 3 (by decide) 4 (by decide) (by decide) (by decide)
  norm_num [c5,anchor5] at h12 h13 h14 h23 h24 h34
  simp only [c5, Nat.one_ne_zero,↓reduceIte] at t123 t124 t134
  have hx : (star (F 1 2) * F 1 3 * star (F 2 3)).re = -(7/25) := by
    have hs : star (F 1 2) * F 1 3 * star (F 2 3) =
        star (F 1 2 * F 2 3 * star (F 1 3)) := by
      simp only [star_mul,star_star]
      ring
    rw [hs]
    exact t123
  have a := (forced5 (star (F 1 2)) (F 1 3) (F 2 3)
    ⟨(norm_star _).trans h12.1,h12.2⟩ h13 h23 hx).1
  change (F 1 3).im = 4/5*(-(F 1 2).im) at a
  have b := (forced5 (F 1 2) (F 2 4) (F 1 4) h12 h24 h14 t124).2
  rw [mul_comm (F 1 3) (F 3 4)] at t134
  obtain ⟨u,v⟩ := forced5 (F 3 4) (F 1 3) (F 1 4) h34 h13 h14 t134
  have hz : (F 1 2).im = 0 := by linarith only [a,b,u,v]
  have hs := Complex.sq_norm_sub_sq_im (F 1 2)
  rw [h12.1,h12.2,hz] at hs
  norm_num at hs

end TL

namespace TL
private lemma example5 : ∃ c, bounded c (Finset.range 5) 1 ∧ localOn c (Finset.range 5) 4 ∧
    ¬ exactOn c (Finset.range 5) :=
  ⟨c5, bounded5, local5, fail5⟩
end TL

theorem Conjectures.TriangleLogSaving.Tl02 : (open scoped Classical in
let shape := fun (S : Finset ℕ) (H : ℕ → ℕ → ℂ) =>
 (∀ i ∈ S, H i i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
  H j i = star (H i j) ∧ ‖H i j‖ = 1
let tri := fun (S : Finset ℕ) (P : ℕ → ℕ → ℕ → Prop) =>
 ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j < l → P i j l
let val := fun (H : ℕ → ℕ → ℂ) (i j l : ℕ) => (H i j * H j l * H l i).re
let exactOn := fun (c : ℕ → ℕ → ℕ → ℝ) (S : Finset ℕ) =>
 ∃ H, shape S H ∧ tri S (fun i j l => val H i j l = c i j l)
let localOn := fun (c : ℕ → ℕ → ℕ → ℝ) (V : Finset ℕ) (r : ℕ) =>
 ∀ S : Finset ℕ, S ⊆ V → S.card ≤ r → exactOn c S
let bounded := fun (c : ℕ → ℕ → ℕ → ℝ) (V : Finset ℕ) (k : ℕ) =>
 tri V (fun i j l => |c i j l| < 1) ∧
 ∀ i ∈ V.erase 0, ∀ a : ℝ,
  (((V.erase 0).erase i).filter fun j => |c 0 (min i j) (max i j)| = a).card ≤ k
(∀ N : ℕ, 1 ≤ N → ∀ c, bounded c (Finset.range N) 1 →
 localOn c (Finset.range N) 5 → exactOn c (Finset.range N)) ∧
(∃ c, bounded c (Finset.range 5) 1 ∧ localOn c (Finset.range 5) 4 ∧
 ¬ exactOn c (Finset.range 5))) := by
  classical
  exact ⟨TL.glue, TL.example5⟩
