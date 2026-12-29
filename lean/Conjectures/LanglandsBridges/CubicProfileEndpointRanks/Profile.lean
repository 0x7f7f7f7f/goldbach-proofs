import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Coordinates

section
/- Contraction words, their local relations and reconstruction at a vertex. -/

noncomputable section
open scoped Classical
namespace EPR.EdgeOps

variable {K : Type} [Field K] {r : ℕ}

abbrev Words (r : ℕ) := List (G r)

def del (a : G r → K) (f : Words r → K) (w : Words r) : K :=
  ∑ j : Fin w.length, (-1 : K) ^ j.val * a (w.get j) * f (w.eraseIdx j.val)

theorem del_nil (a : G r → K) (f : Words r → K) : del a f [] = 0 := by
  simp [del]

theorem del_cons (a : G r → K) (f : Words r → K) (e : G r) (w : Words r) :
    del a f (e :: w) = a e * f w - del a (fun t => f (e :: t)) w := by
  simp [del, Fin.sum_univ_succ, pow_succ, sub_eq_add_neg, Finset.sum_neg_distrib]

theorem del_subF (a : G r → K) (f g : Words r → K) (w : Words r) :
    del a (fun t => f t - g t) w = del a f w - del a g w := by
  simp only [del, mul_sub, Finset.sum_sub_distrib]

theorem del_mulF (a : G r → K) (k : K) (f : Words r → K) (w : Words r) :
    del a (fun t => k * f t) w = k * del a f w := by
  simp only [del, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem del_addA (a b : G r → K) (f : Words r → K) :
    del (a + b) f = del a f + del b f := by
  funext w
  simp only [del, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem del_zeroA (f : Words r → K) : del 0 f = 0 := by
  funext w
  simp [del]

theorem del_anti (a b : G r → K) (f : Words r → K) :
    del a (del b f) = -del b (del a f) := by
  funext w
  simp only [Pi.neg_apply]
  induction w generalizing f with
  | nil => simp [del_nil]
  | cons e w ih =>
    simp only [del_cons, del_subF, del_mulF]
    rw [ih (fun t => f (e :: t))]
    ring

theorem del_map (a : G r → K) (f : Words r → K) (φ : G r → G r) :
    del a f ∘ List.map φ = del (a ∘ φ) (f ∘ List.map φ) := by
  funext w
  induction w generalizing f with
  | nil => simp [del_nil]
  | cons e w ih =>
    simp only [Function.comp_apply, List.map_cons, del_cons]
    simpa only [Function.comp_def, List.map_cons] using congrArg
      (fun t => a (φ e) * f (List.map φ w) - t) (ih (fun t => f (φ e :: t)))


def rho (p : G r) (u : I r) : I r := if u = p.2 then p.1 else u

abbrev lab (p : G r) : G r → G r := Prod.map (rho p) (rho p)

def wt (p e : G r) : K := if p.1 ≠ p.2 ∧ (e = p ∨ e = p.swap) then 1 else 0

def evw (H : Words r) (w : Words r) : K := eval w H

theorem evw_cons (p : G r) (H : Words r) :
    evw (K := K) (p :: H) = drop p (evw H) := rfl

theorem drop_del (p : G r) (f : Words r → K) :
    drop p f = del (wt p) (f ∘ List.map (lab p)) := by
  funext w
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p.1 ≠ p.2 ∧ (w.get j = p ∨ w.get j = p.swap)
  · simp only [ite_eq_left h, wt, mul_one, Function.comp_apply]
    rfl
  · simp only [ite_eq_right h, wt, mul_zero, zero_mul]

theorem drop_comp (p q : G r) (f : Words r → K) :
    drop p (drop q f) = del (wt p) (del (wt q ∘ lab p) (f ∘ List.map (lab q ∘ lab p))) := by
  rw [drop_del p, drop_del q, del_map]
  simp only [Function.comp_def, List.map_map]

theorem del_addF (a : G r → K) (f g : Words r → K) :
    del a (f + g) = del a f + del a g := by
  funext w
  simp only [del, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem del_zeroF (a : G r → K) : del a 0 = 0 := by
  funext w
  simp [del]

theorem drop_loop (i : I r) (f : Words r → K) : drop (i,i) f = 0 := by
  funext w
  simp [drop]

theorem eval_cons (w H : Words r) (p : G r) :
    eval (K := K) w (p :: H) = drop p (evw H) w := rfl

theorem wt_perm (σ : Equiv.Perm (I r)) (p : G r) :
    wt (K := K) (Prod.map σ σ p) ∘ Prod.map σ σ = wt p := by
  funext e
  rcases p with ⟨a,b⟩
  rcases e with ⟨u,v⟩
  simp [wt]

theorem rho_perm (σ : Equiv.Perm (I r)) (p : G r) :
    rho (Prod.map σ σ p) ∘ σ = σ ∘ rho p := by
  funext u
  by_cases h : u = p.2 <;> simp [rho, h]

theorem eval_perm (σ : Equiv.Perm (I r)) (H : Words r) :
    evw (K := K) (H.map (Prod.map σ σ)) ∘ List.map (Prod.map σ σ) = evw H := by
  induction H with
  | nil =>
    funext w
    simp [evw, eval]
  | cons p H ih =>
    rw [List.map_cons, evw_cons, evw_cons, drop_del, drop_del, del_map, wt_perm]
    congr 1
    rw [← ih]
    funext w
    simp only [Function.comp_apply, List.map_map, Prod.map_comp_map, rho_perm]

theorem eval_swap_first (i v : I r) (w H : Words r) :
    eval (K := K) w ((v,i)::H.map (Prod.map (Equiv.swap i v) (Equiv.swap i v))) =
      eval w ((i,v)::H) := by
  have hmap : lab (v,i) = Prod.map (Equiv.swap i v) (Equiv.swap i v) ∘ lab (i,v) := by
    rw [show lab (i,v) = Prod.map (rho (i,v)) (rho (i,v)) from rfl, Prod.map_comp_map]
    have hrho : rho (v,i) = Equiv.swap i v ∘ rho (i,v) := by
      funext u
      by_cases hu : u = i
      · subst u
        simp [rho]
      · by_cases hv : u = v
        · subst u
          simp [rho, hu]
        · simp [rho, Equiv.swap_apply_def,hu,hv]
    exact congrArg (fun m => Prod.map m m) hrho
  have hwt : wt (K := K) (v,i) = wt (i,v) := by
    funext e
    simp [wt, ne_comm, or_comm]
  rw [eval_cons,eval_cons,drop_del,drop_del,hwt]
  have hm : evw (K := K) (H.map (Prod.map (Equiv.swap i v) (Equiv.swap i v))) ∘ List.map (lab (v,i)) =
      evw H ∘ List.map (lab (i,v)) := by
    have eq := congrArg (fun k : Words r → K => k ∘ List.map (lab (i,v)))
      (eval_perm (K := K) (Equiv.swap i v) H)
    simpa only [Function.comp_def, List.map_map, hmap] using eq
  rw [hm]

end EPR.EdgeOps
end

noncomputable section
open scoped Classical
namespace EPR
open EdgeOps

variable {K : Type} [Field K] {r : ℕ} {j : ℕ} {S : Finset (I r)} {f : Words r → K}

/-- The edge span with all endpoints restricted to the surviving vertices. -/
def edgeOn (S : Finset (I r)) (j : ℕ) : Submodule K (Words r → K) :=
  Submodule.span K {f : Words r → K | ∃ w : Words r, w.length = j ∧
    (∀ p ∈ w, p.1 ∈ S ∧ p.2 ∈ S) ∧ f = eval w}

theorem edgeOn_univ (j : ℕ) : edgeOn (K := K) (Finset.univ : Finset (I r)) j = edge j := by
  simp [edgeOn,edge]

theorem edgeOn_le_edge (S : Finset (I r)) (j : ℕ) :
    edgeOn (K := K) S j ≤ edge j := by
  apply Submodule.span_mono
  rintro g ⟨w,hw,_,rfl⟩
  exact ⟨w,hw,rfl⟩

theorem edge_swap_first (hf : f ∈ edge j) (i v : I r) (H : Words r) :
    f ((v,i)::H.map (Prod.map (Equiv.swap i v) (Equiv.swap i v))) = f ((i,v)::H) := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg => obtain ⟨w,_,rfl⟩ := hg; exact eval_swap_first i v w H
  | zero => rfl
  | add f g _ _ ihf ihg => simp only [Pi.add_apply,ihf,ihg]
  | smul a f _ ih => simp only [Pi.smul_apply,ih]

theorem edge_nil_zero (hf : f ∈ edge j) (hj : j ≠ 0) : f [] = 0 := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,hw,rfl⟩ := hg
    have hne : w ≠ [] := by rintro rfl; exact hj hw.symm
    simp [eval,hne]
  | zero => rfl
  | add f g _ _ ihf ihg => simp [ihf,ihg]
  | smul a f _ ih => simp [ih]

theorem edgeOn_first_vanish (hf : f ∈ edgeOn S j) (p : G r)
    (h : ¬(p.1 ≠ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S)) (H : Words r) : f (p::H) = 0 := by
  unfold edgeOn at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,_,hs,rfl⟩ := hg
    rw [eval_cons]
    apply Finset.sum_eq_zero
    intro k _
    apply ite_eq_right
    rintro ⟨hne,hk⟩
    have hm := hs _ (List.get_mem w k)
    rcases hk with he | he <;> rw [he] at hm
    · exact h ⟨hne,hm⟩
    · exact h ⟨hne,hm.2,hm.1⟩
  | zero => rfl
  | add f g _ _ ihf ihg => simp [ihf,ihg]
  | smul a f _ ih => simp [ih]

theorem edgeOn_cons (hf : f ∈ edgeOn S j) (p : G r) :
    (fun H => f (p::H)) ∈ edgeOn (S.erase p.2) (j-1) := by
  unfold edgeOn at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,hw,hs,rfl⟩ := hg
    have eq : (fun H => eval (K := K) w (p::H)) =
        ∑ k : Fin w.length, if p.1 ≠ p.2 ∧ (w.get k = p ∨ w.get k = p.swap)
          then (-1 : K) ^ k.val • (eval (K := K) ((w.eraseIdx k.val).map (lab p))) else 0 := by
      funext H
      rw [Finset.sum_apply, eval_cons]
      apply Finset.sum_congr rfl
      intro k _
      split <;> rfl
    rw [eq]
    apply Submodule.sum_mem
    intro k _
    split
    · rename_i ha
      have hp := hs _ (List.get_mem w k)
      have hp1 : p.1 ∈ S := by
        rcases ha.2 with he | he <;> rw [he] at hp
        · exact hp.1
        · exact hp.2
      have hm (u : I r) (hu : u ∈ S) : rho p u ∈ S.erase p.2 := by
        by_cases he : u = p.2
        · simp [rho,he,ha.1,hp1]
        · simp [rho,he,hu]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨_,?_,?_,rfl⟩
      · rw [List.length_map, List.length_eraseIdx_of_lt k.isLt, hw]
      · intro e he
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
        have hq' := hs q (List.mem_of_mem_eraseIdx hq)
        exact ⟨hm q.1 hq'.1,hm q.2 hq'.2⟩
    · exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add f g _ _ ihf ihg => exact Submodule.add_mem _ ihf ihg
  | smul a f _ ih => exact Submodule.smul_mem _ a ih

end EPR
end

noncomputable section
open scoped Classical
namespace EPR.EdgeOps
variable {K : Type} [Field K] {r : ℕ} {a b i v : I r}

theorem wt_flip (a b : I r) : wt (K := K) (b,a) = wt (a,b) := by
  funext e
  simp [wt,ne_comm,or_comm]

theorem wt_gone (hab : a ≠ b) (i : I r) :
    wt (K := K) (b,i) ∘ lab (a,b) = 0 := by
  funext ⟨u,t⟩
  simp only [Function.comp_apply, wt, lab, Prod.map, rho, Prod.swap, Prod.mk.injEq, Pi.zero_apply]
  grind

theorem wt_sep (hav : a ≠ v) (hai : a ≠ i) (hbv : b ≠ v) (hbi : b ≠ i) :
    wt (K := K) (v,i) ∘ lab (a,b) = wt (v,i) := by
  funext ⟨u,t⟩
  simp only [Function.comp_apply, wt, lab, Prod.map, rho, Prod.swap, Prod.mk.injEq]
  grind

theorem wt_fork (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    wt (K := K) (a,i) ∘ lab (a,b) = wt (a,i) + wt (b,i) := by
  funext ⟨u,t⟩
  simp only [Function.comp_apply, wt, lab, Prod.map, rho, Prod.swap, Prod.mk.injEq, Pi.add_apply]
  grind

theorem lab_sep (hbv : b ≠ v) (hai : a ≠ i) (hbi : b ≠ i) :
    lab (v,i) ∘ lab (a,b) = lab (a,b) ∘ lab (v,i) := by
  unfold lab
  rw [Prod.map_comp_map, Prod.map_comp_map]
  apply congrArg (fun m => Prod.map m m)
  funext u
  simp only [rho,Function.comp_apply]
  grind

theorem lab_fork (hba : b ≠ a) (hai : a ≠ i) :
    lab (a,i) ∘ lab (a,b) = lab (a,b) ∘ lab (a,i) := by
  unfold lab
  rw [Prod.map_comp_map, Prod.map_comp_map]
  apply congrArg (fun m => Prod.map m m)
  funext u
  simp only [rho,Function.comp_apply]
  grind

theorem lab_chain (hai : a ≠ i) (hbi : b ≠ i) :
    lab (a,i) ∘ lab (a,b) = lab (a,b) ∘ lab (b,i) := by
  unfold lab
  rw [Prod.map_comp_map, Prod.map_comp_map]
  apply congrArg (fun m => Prod.map m m)
  funext u
  simp only [rho,Function.comp_apply]
  grind

theorem drop_gone (hab : a ≠ b) (i : I r) (f : Words r → K) :
    drop (a,b) (drop (b,i) f) = 0 := by
  rw [drop_comp, wt_gone hab i, del_zeroA, del_zeroF]

theorem drop_sep (hav : a ≠ v) (hai : a ≠ i) (hbv : b ≠ v) (hbi : b ≠ i) (f : Words r → K) :
    drop (a,b) (drop (v,i) f) = -drop (v,i) (drop (a,b) f) := by
  rw [drop_comp,drop_comp,wt_sep hav hai hbv hbi,wt_sep hav.symm hbv.symm hai.symm hbi.symm,
    lab_sep hbv hai hbi,del_anti]

theorem drop_fork (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) (f : Words r → K) :
    drop (a,b) (drop (a,i) f) = -drop (a,i) (drop (a,b) f) - drop (b,i) (drop (a,b) f) := by
  have hw : wt (K := K) (a,b) ∘ lab (b,i) = wt (a,b) + wt (a,i) := by
    rw [← wt_flip a b, wt_fork hbi hab.symm hai.symm,wt_flip a i]
  simp only [drop_comp, wt_fork hab hai hbi, wt_fork hai hab hbi.symm, hw, wt_flip b i,
    ← lab_fork hab.symm hai, ← lab_chain hai hbi, del_addA,del_addF]
  rw [del_anti (wt (a,b)) (wt (a,i)), del_anti (wt (a,b)) (wt (b,i)),
    del_anti (wt (a,i)) (wt (b,i))]
  abel

end EPR.EdgeOps
end

noncomputable section
open scoped Classical
namespace EPR
open EdgeOps

variable {K : Type} [Field K] {r : ℕ} {j : ℕ} {S : Finset (I r)} {f : Words r → K}
variable {a b v i : I r}

theorem edge_perm (hf : f ∈ edge j) (σ : Equiv.Perm (I r)) :
    (fun H => f (H.map (Prod.map σ σ))) ∈ edge j := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,hw,rfl⟩ := hg
    apply Submodule.subset_span
    refine ⟨w.map (Prod.map σ.symm σ.symm), by rw [List.length_map,hw], ?_⟩
    funext H
    have he := congrFun (eval_perm (K := K) σ H) (w.map (Prod.map σ.symm σ.symm))
    simpa [Function.comp_apply,List.map_map,Prod.map_comp_map, evw] using he
  | zero => exact Submodule.zero_mem _
  | add f g _ _ ihf ihg => exact Submodule.add_mem _ ihf ihg
  | smul c f _ ih => exact Submodule.smul_mem _ c ih

theorem edge_sep (hf : f ∈ edge j) (hav : a ≠ v) (hai : a ≠ i) (hbv : b ≠ v)
    (hbi : b ≠ i) (H : Words r) :
    f ((a,b)::(v,i)::H) = -f ((v,i)::(a,b)::H) := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,_,rfl⟩ := hg
    exact congrFun (drop_sep hav hai hbv hbi (evw H)) w
  | zero => simp
  | add f g _ _ ihf ihg => simp only [Pi.add_apply,ihf,ihg]; ring
  | smul c f _ ih => simp [ih]

theorem edge_fork (hf : f ∈ edge j) (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i)
    (H : Words r) :
    f ((a,b)::(a,i)::H) = -f ((a,i)::(a,b)::H) - f ((b,i)::(a,b)::H) := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,_,rfl⟩ := hg
    exact congrFun (drop_fork hab hai hbi (evw H)) w
  | zero => simp
  | add f g _ _ ihf ihg => simp only [Pi.add_apply,ihf,ihg]; ring
  | smul c f _ ih => simp [ih,mul_sub]

theorem edge_gone (hf : f ∈ edge j) (hab : a ≠ b) (i : I r) (H : Words r) :
    f ((a,b)::(b,i)::H) = 0 := by
  unfold edge at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,_,rfl⟩ := hg
    exact congrFun (drop_gone hab i (evw H)) w
  | zero => rfl
  | add f g _ _ ihf ihg => simp [ihf,ihg]
  | smul c f _ ih => simp [ih]

theorem edgeOn_first_zero (hs : 2 ≤ S.card) (hf : f ∈ edgeOn S (S.card-1))
    (i : I r) (hi : i ∈ S) (h : ∀ v : I r, v ≠ i → ∀ H, f ((v,i)::H) = 0) :
    f = 0 := by
  funext H
  induction H generalizing S f with
  | nil => exact edge_nil_zero (edgeOn_le_edge _ _ hf) (by omega)
  | cons p H ih =>
    rcases p with ⟨a,b⟩
    by_cases hp : a ≠ b ∧ a ∈ S ∧ b ∈ S
    · obtain ⟨hab,ha,hb⟩ := hp
      have he := edgeOn_le_edge _ _ hf
      by_cases hbi : b = i
      · subst b; exact h a hab H
      by_cases hai : a = i
      · subst a; rw [← edge_swap_first he i b H]; exact h b hbi _
      have hf' := edgeOn_cons hf (a,b)
      change (fun t => f ((a,b)::t)) ∈ edgeOn (S.erase b) (S.card-1-1) at hf'
      rw [← Finset.card_erase_of_mem hb] at hf'
      have hi' : i ∈ S.erase b := Finset.mem_erase.mpr ⟨Ne.symm hbi,hi⟩
      have hs' : 2 ≤ (S.erase b).card := Finset.one_lt_card.mpr
        ⟨a,Finset.mem_erase.mpr ⟨hab,ha⟩,i,hi',hai⟩
      apply ih hs' hf' hi'
      intro v hvi t
      by_cases hvb : b = v
      · subst v; exact edge_gone he hab i t
      by_cases hva : a = v
      · subst v
        simp only [edge_fork he hab hai hbi t, h a hai, h b hbi,neg_zero,sub_zero]
      · simp only [edge_sep he hva hai hvb hbi t, h v hvi, neg_zero]
    · exact edgeOn_first_vanish hf (a,b) hp H

theorem edge_first_zero (hr : 2 ≤ r) (hf : f ∈ edge (r-1)) (i : I r)
    (h : ∀ v : I r, v ≠ i → ∀ H, f ((i,v)::H) = 0) : f = 0 := by
  have hc : (Finset.univ : Finset (I r)).card = r := Finset.card_fin _
  refine edgeOn_first_zero (S := Finset.univ) (by rw [hc]; exact hr)
    (by rw [edgeOn_univ,hc]; exact hf) i (Finset.mem_univ _) ?_
  intro v hvi H
  rw [← edge_swap_first hf v i H]
  exact h v hvi _

theorem edge_after_first_zero (hf : f ∈ edge (r-1)) (p : G r) (i : I r)
    (hp : p.1 ≠ p.2) (ha : p.1 ≠ i) (hb : p.2 ≠ i)
    (h : ∀ v, v ≠ i → ∀ H, f (p::(v,i)::H) = 0) : ∀ H, f (p::H) = 0 := by
  have hi : i ∈ (Finset.univ.erase p.2 : Finset (I r)) :=
    Finset.mem_erase.mpr ⟨hb.symm,Finset.mem_univ _⟩
  have hs : 2 ≤ (Finset.univ.erase p.2 : Finset (I r)).card := Finset.one_lt_card.mpr
    ⟨p.1,Finset.mem_erase.mpr ⟨hp,Finset.mem_univ _⟩,i,hi,ha⟩
  have h' : (fun H => f (p::H)) ∈ edgeOn (Finset.univ.erase p.2)
      ((Finset.univ.erase p.2 : Finset (I r)).card - 1) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    exact edgeOn_cons (by rw [edgeOn_univ]; exact hf) _
  exact fun H => congrFun (edgeOn_first_zero hs h' i hi h) H

end EPR
end

noncomputable section
open scoped Classical
namespace EPR
open EdgeOps

variable {K : Type} [Field K] {r : ℕ} {j : ℕ} {f : Words r → K}
variable {u v i : I r}

theorem eval_star_lift (w : Words r)
    (hs : ∀ p ∈ w, p.1 ∈ (Finset.univ.erase i : Finset (I r)) ∧ p.2 ∈ Finset.univ.erase i)
    (hu : u ≠ i) (hv : v ≠ i) (H : Words r) :
    eval (K := K) ((v,i)::w) ((u,i)::H) = if u=v then eval w H else 0 := by
  have hw (a : I r) (ha : a ∈ (Finset.univ.erase i : Finset (I r))) :
      rho (u,i) a = a := by simp [rho,(Finset.mem_erase.mp ha).1]
  have hm : w.map (lab (u,i)) = w := by
    conv => rhs; rw [← List.map_id w]
    apply List.map_congr_left
    intro p hp
    have hh := hs _ hp
    exact Prod.ext (hw _ hh.1) (hw _ hh.2)
  have hz (F : Words r → K) : del (wt (u,i)) F w = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hp := hs _ (List.get_mem w k)
    have ha := (Finset.mem_erase.mp hp.1).1
    have hb := (Finset.mem_erase.mp hp.2).1
    have ht : wt (K := K) (u,i) (w.get k) = 0 := by
      unfold wt
      apply ite_eq_right
      rintro ⟨_,he | he⟩
      · exact hb (congrArg Prod.snd he)
      · exact ha (congrArg Prod.fst he)
    rw [ht, mul_zero,zero_mul]
  rw [eval_cons,drop_del,del_cons,hz,sub_zero,Function.comp_apply,hm]
  by_cases he : u = v
  · subst u; simp [wt,hv,evw]
  · simp [wt,he,Ne.symm he,hv]

theorem edge_lift_one (hv : v ≠ i) (hf : f ∈ edgeOn (Finset.univ.erase i) j) :
    ∃ g ∈ edge (j+1), ∀ u, u ≠ i → ∀ H, g ((u,i)::H) = if u=v then f H else 0 := by
  unfold edgeOn at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,hw,hs,rfl⟩ := hg
    refine ⟨eval ((v,i)::w),Submodule.subset_span ⟨_,?_,rfl⟩,?_⟩
    · rw [List.length_cons,hw]
    · exact fun _ hu H => eval_star_lift w hs hu hv H
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨F,hF,hF'⟩ := ihf
    obtain ⟨G',hG,hG'⟩ := ihg
    refine ⟨F + G',Submodule.add_mem _ hF hG,?_⟩
    intro u hu H
    simp only [Pi.add_apply,hF' u hu H,hG' u hu H]
    split <;> simp
  | smul c f _ ih =>
    obtain ⟨F,hF,hF'⟩ := ih
    refine ⟨c • F,Submodule.smul_mem _ _ hF,?_⟩
    intro u hu H
    simp only [Pi.smul_apply,hF' u hu H]
    split <;> simp

theorem edge_lift (i : I r) (F : I r → Words r → K)
    (h : ∀ v, v ≠ i → F v ∈ edgeOn (Finset.univ.erase i) j) :
    ∃ f ∈ edge (j+1), ∀ v : I r, v ≠ i → ∀ H, f ((v,i)::H) = F v H := by
  have one (v : I r) : ∃ g ∈ edge (j+1), ∀ u, u ≠ i → ∀ H,
      g ((u,i)::H) = if u=v then F v H else 0 := by
    by_cases hv : v = i
    · subst v
      refine ⟨0,Submodule.zero_mem _,?_⟩
      intro u hu H
      simp [hu]
    exact edge_lift_one hv (h v hv)
  choose g hg he using one
  refine ⟨∑ v, g v,Submodule.sum_mem _ (fun v _ => hg v),?_⟩
  intro v hv H
  simp [Finset.sum_apply, fun u => he u v hv H]

end EPR
end
end

section
/- Homogeneous coefficients of the Cartesian restriction and its converse. -/

/- The stabilizer equation is recovered from the diagonal by cubic polarization. -/
noncomputable section
namespace EPR

variable {K : Type} [Field K]

namespace Cubic

def tri (D : U → U → U → K) (x y z : V K) : K :=
  ∑ i, ∑ j, ∑ k, x i * y j * z k * D i j k

theorem swap₁₂ (D : U → U → U → K) (x y z : V K) :
    tri (fun i j k => D j i k) x y z = tri D y x z := by
  unfold tri
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem swap₂₃ (D : U → U → U → K) (x y z : V K) :
    tri (fun i j k => D i k j) x y z = tri D x z y := by
  unfold tri
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem add₁ (D : U → U → U → K) (x y z w : V K) :
    tri D (x+y) z w = tri D x z w + tri D y z w := by
  simp only [tri, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem add₂ (D : U → U → U → K) (x y z w : V K) :
    tri D x (y+z) w = tri D x y w + tri D x z w := by
  simp only [tri, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem add₃ (D : U → U → U → K) (x y z w : V K) :
    tri D x y (z+w) = tri D x y z + tri D x y w := by
  simp only [tri, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem polarize [CharZero K] (D : U → U → U → K)
    (s : ∀ i j k, D i j k = D j i k) (t : ∀ i j k, D i j k = D i k j)
    (hz : ∀ x, tri D x x x = 0) (i j k : U) : D i j k = 0 := by
  have h₁ (x y z : V K) : tri D x y z = tri D y x z := by
    rw [← swap₁₂ D x y z]
    exact congrArg (fun T => tri T x y z) (funext fun a => funext fun b => funext (s a b))
  have h₂ (x y z : V K) : tri D x y z = tri D x z y := by
    rw [← swap₂₃ D x y z]
    exact congrArg (fun T => tri T x y z) (funext fun a => funext fun b => funext (t a b))
  have h₃ (x y z : V K) : tri D x y z = 0 := by
    have he : tri D (x+y+z) (x+y+z) (x+y+z) - tri D (x+y) (x+y) (x+y) -
        tri D (x+z) (x+z) (x+z) - tri D (y+z) (y+z) (y+z) +
        tri D x x x + tri D y y y + tri D z z z = 0 := by simp only [hz, sub_zero, add_zero]
    simp only [add₁, add₂, add₃] at he
    rw [h₁ z y x, h₂ y z x, h₁ y x z, h₁ z x y, h₂ x z y] at he
    linear_combination he / 6
  have h := h₃ (fun a => if a = i then 1 else 0)
    (fun a => if a = j then 1 else 0) (fun a => if a = k then 1 else 0)
  simpa only [tri, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero] using h

def act (A : U → U → K) (i j k : U) : K := ∑ t, A i t * C t j k

theorem act_symm (A : U → U → K) (i j k : U) : act A i j k = act A i k j := by
  unfold act
  exact Finset.sum_congr rfl fun t _ => by rw [C₂₃ t j k]

theorem slice_h (x : V K) (i : U) :
    (∑ j, ∑ k, x j * x k * C i j k) = h x i := by
  simp only [h, b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [C₂₃ i j k, C₁₂ i k j]
    ring

theorem diag_C (x : V K) : tri C x x x = N x := by
  unfold tri N
  apply Finset.sum_congr rfl
  intro i _
  rw [← slice_h x i]
  simp only [Finset.mul_sum, mul_assoc]

theorem diag_act (A : U → U → K) (x : V K) :
    tri (act A) x x x = ∑ i, ∑ t, x i * A i t * h x t := by
  unfold tri act
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  simp_rw [show ∀ j : U, (∑ k, ∑ t, x i * x j * x k * (A i t * C t j k)) =
    ∑ t, ∑ k, x i * x j * x k * (A i t * C t j k) from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← slice_h x t]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def err (A : U → U → K) (d : K) (i j k : U) : K :=
  act A i j k + act A j i k + act A k i j - d * C i j k

theorem err_eq (A : U → U → K) (d : K) (i j k : U) :
    err A d i j k = (∑ t, (A i t * C t j k + A j t * C i t k + A k t * C i j t)) -
      d * C i j k := by
  simp only [err, act, Finset.sum_add_distrib]
  simp_rw [C₁₂ i _ k, C₂₃ i j _, C₁₂ i _ j]

theorem diag_err (A : U → U → K) (d : K) (x : V K) :
    tri (err A d) x x x = 3 * (∑ i, ∑ t, x i * A i t * h x t) - d * N x := by
  have he : tri (err A d) x x x =
      tri (act A) x x x + tri (fun i j k => act A j i k) x x x +
      tri (fun i j k => act A k i j) x x x - d * tri C x x x := by
    simp only [tri, err, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum, mul_left_comm _ d]
  rw [he, swap₁₂, swap₂₃ (fun i j k => act A j i k), swap₁₂, diag_C, diag_act]
  ring

end Cubic

open EPR.Cubic in
theorem stab_iff [CharZero K] (A : U → U → K) (d : K) :
    (∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k +
      A k t * C i j t)) = d * C i j k) ↔
    ∀ x : V K, 3 * (∑ i, ∑ j, x i * A i j * h x j) = d * N x := by
  constructor
  · intro ha x
    apply sub_eq_zero.mp
    rw [← diag_err]
    simp only [tri, err_eq, ha, sub_self, mul_zero, Finset.sum_const_zero]
  · intro ha i j k
    apply sub_eq_zero.mp
    rw [← err_eq]
    apply polarize
    · intro a b c
      unfold err
      rw [act_symm A c a b, C₁₂ a b c, add_comm (act A a b c)]
    · intro a b c
      unfold err
      rw [act_symm A a b c, C₂₃ a b c, add_right_comm]
    · intro x
      rw [diag_err, ha, sub_self]

end EPR
end

/- Splitting the Cartesian equation by the seven powers of a scalar. -/
noncomputable section
namespace EPR.Layers

variable {K : Type} [Field K]

theorem ev₀ (t : K) (x : V K) : ev (t • x) 0 = t ^ 3 * N x := by
  rw [← N_smul]
  rfl

theorem ev₁ (t : K) (x : V K) (i : U) : ev (t • x) (w₁ i) = (3 * t ^ 2) * h x i := by
  change (if g (w₁ i) = 0 then N (t • x) else if g (w₁ i) = 1 then
    3 * h (t • x) (idx (w₁ i)) else if g (w₁ i) = 2 then 3 * (t • x) (idx (w₁ i)) else 1) = _
  rw [g_w₁, idx_w₁, h_smul]
  simp only [one_ne_zero, ↓reduceIte, mul_assoc]

theorem ev₂ (t : K) (x : V K) (i : U) : ev (t • x) (w₂ i) = (3 * t) * x i := by
  norm_num [ev, mul_assoc]

theorem ev₃ (t : K) (x : V K) : ev (t • x) 55 = 1 := by
  norm_num [ev]

theorem sum_symm (G : M K) (hs : ∀ i j, G i j = G j i) :
    (∑ i, ∑ j, G i j) = G 0 0 + 2 * (∑ i, G 0 (w₁ i)) + 2 * (∑ i, G 0 (w₂ i)) +
      2 * G 0 55 + (∑ i, ∑ j, G (w₁ i) (w₁ j)) + 2 * (∑ i, ∑ j, G (w₁ i) (w₂ j)) +
      2 * (∑ i, G (w₁ i) 55) + (∑ i, ∑ j, G (w₂ i) (w₂ j)) +
      2 * (∑ i, G (w₂ i) 55) + G 55 55 := by
  have hs₀ (w : U → W) : (∑ i, G (w i) 0) = ∑ i, G 0 (w i) :=
    Finset.sum_congr rfl fun i _ => hs (w i) 0
  have hs₃ (w : U → W) : (∑ i, G 55 (w i)) = ∑ i, G (w i) 55 :=
    Finset.sum_congr rfl fun i _ => hs 55 (w i)
  have hs₂ : (∑ i, ∑ j, G (w₂ i) (w₁ j)) = ∑ i, ∑ j, G (w₁ i) (w₂ j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hs _ _
  simp only [sum_W, Finset.sum_add_distrib]
  rw [hs₀ w₁, hs₀ w₂, hs₃ w₁, hs₃ w₂, hs₂, hs 55 0]
  ring

theorem sum_left (F : M K) (w : U → W) (a b : K) (x : V K) :
    (∑ i, F 0 (w i) * a * (b * x i)) = a * b * (∑ i, F 0 (w i) * x i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_right (F : M K) (w : U → W) (a : K) (x : V K) :
    (∑ i, F (w i) 55 * (a * x i) * 1) = a * (∑ i, F (w i) 55 * x i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_diag (F : M K) (w : U → W) (a : K) (x : V K) :
    (∑ i, ∑ j, F (w i) (w j) * (a * x i) * (a * x j)) =
      a ^ 2 * (∑ i, ∑ j, F (w i) (w j) * x i * x j) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sum_off (F : M K) (a b : K) (x y : V K) :
    (∑ i, ∑ j, F (w₁ i) (w₂ j) * (a * x i) * (b * y j)) =
      a * b * (∑ i, ∑ j, y i * F (w₁ j) (w₂ i) * x j) := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def q₁ (F : M K) (x : V K) : K := 6 * ∑ i, F (w₂ i) 55 * x i

def q₂ (F : M K) (x : V K) : K :=
  6 * (∑ i, F (w₁ i) 55 * h x i) + 9 * ∑ i, ∑ j, F (w₂ i) (w₂ j) * x i * x j

def q₃ (F : M K) (x : V K) : K :=
  2 * F 0 55 * N x + 18 * ∑ i, ∑ j, x i * F (w₁ j) (w₂ i) * h x j

def q₄ (F : M K) (x : V K) : K :=
  6 * N x * (∑ i, F 0 (w₂ i) * x i) + 9 * ∑ i, ∑ j, F (w₁ i) (w₁ j) * h x i * h x j

def q₅ (F : M K) (x : V K) : K := 6 * N x * ∑ i, F 0 (w₁ i) * h x i

def q₆ (F : M K) (x : V K) : K := F 0 0 * N x ^ 2

theorem scaled (F : M K) (hs : ∀ i j, F i j = F j i) (x : V K) (t : K) :
    (∑ i, ∑ j, F i j * ev (t • x) i * ev (t • x) j) =
    F 55 55 + q₁ F x * t + q₂ F x * t^2 + q₃ F x * t^3 + q₄ F x * t^4 +
      q₅ F x * t^5 + q₆ F x * t^6 := by
  rw [sum_symm (fun i j => F i j * ev (t • x) i * ev (t • x) j)
    (fun i j => by rw [hs i j, mul_right_comm])]
  simp only [ev₀, ev₁, ev₂, ev₃]
  rw [sum_left F w₁ _ _ (h x), sum_left F w₂ _ _ x, sum_diag F w₁ _ (h x),
    sum_diag F w₂ _ x, sum_off F _ _ (h x) x, sum_right F w₁ _ (h x), sum_right F w₂ _ x]
  unfold q₁ q₂ q₃ q₄ q₅ q₆
  ring

variable [CharZero K]

open Polynomial in
theorem split_coef (a b c d e f g : K)
    (hz : ∀ t : K, a + b*t + c*t^2 + d*t^3 + e*t^4 + f*t^5 + g*t^6 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  let p := Polynomial.C a * X^0 + Polynomial.C b * X^1 + Polynomial.C c * X^2 +
    Polynomial.C d * X^3 + Polynomial.C e * X^4 + Polynomial.C f * X^5 + Polynomial.C g * X^6
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    simpa only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero, pow_zero, pow_one, mul_one]
      using hz t
  have he (i : ℕ) := congrArg (fun q : Polynomial K => q.coeff i) hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 0
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 1
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 2
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 3
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 4
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 5
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 6

theorem layers {F : M K} (hs : ∀ i j, F i j = F j i) :
    cart F ↔ ∀ x, F 55 55 = 0 ∧ q₁ F x = 0 ∧ q₂ F x = 0 ∧ q₃ F x = 0 ∧
      q₄ F x = 0 ∧ q₅ F x = 0 ∧ q₆ F x = 0 := by
  constructor
  · intro hf x
    apply split_coef
    intro t
    rw [← scaled F hs x t]
    exact hf _
  · intro he x
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := he x
    have hx := scaled F hs x 1
    rw [one_smul, h₀, h₁, h₂, h₃, h₄, h₅, h₆] at hx
    simpa only [zero_mul, add_zero] using hx

end EPR.Layers
end

/- Polynomial cancellation for the cubic norm and quadratic detection by its adjoint. -/
noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} [Field K]

def h_poly (i : U) : MvPolynomial U K :=
  ∑ j : U, (∑ k : U, MvPolynomial.X k * MvPolynomial.C (C k i j : K)) * MvPolynomial.X j

def N_poly : MvPolynomial U K := ∑ i : U, MvPolynomial.X i * h_poly i

theorem eval_h_poly (x : V K) (i : U) : MvPolynomial.eval x (h_poly i) = h x i := by
  simp only [h_poly, h, b, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

theorem eval_N_poly (x : V K) : MvPolynomial.eval x N_poly = N x := by
  simp only [N_poly, N, map_sum, map_mul, MvPolynomial.eval_X, eval_h_poly]

theorem N_ne_zero (K : Type) [Field K] [CharZero K] : ∃ x : V K, N x ≠ 0 := by
  let x : V K := fun i => (if i = 0 then 1 else 0) + (if i = 15 then 1 else 0) +
    (if i = 26 then 1 else 0)
  have he (f : U → K) : (∑ i, x i * f i) = f 0 + f 15 + f 26 := by
    simp only [x, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hb (i j : U) : b x i j = C 0 i j + C 15 i j + C 26 i j := he (fun k => C k i j)
  have hh (i : U) : h x i = b x i 0 + b x i 15 + b x i 26 := by
    unfold h
    simp_rw [mul_comm (b x i _)]
    exact he (b x i)
  refine ⟨x, ?_⟩
  rw [N, he (h x)]
  simp only [hh, hb]
  change (0 + 0 + 0 + (0 + 0 + 1) + (0 + 1 + 0) +
    (0 + 0 + 1 + (0 + 0 + 0) + (1 + 0 + 0)) +
    (0 + 1 + 0 + (1 + 0 + 0) + (0 + 0 + 0)) : K) ≠ 0
  norm_num

variable [CharZero K]

theorem N_pow_cancel (n : ℕ) {f : V K → K}
    (hf : ∃ P : MvPolynomial U K, ∀ x, MvPolynomial.eval x P = f x)
    (he : ∀ x : V K, N x ^ n * f x = 0) : ∀ x : V K, f x = 0 := by
  obtain ⟨P, hp⟩ := hf
  have hn : (N_poly : MvPolynomial U K) ≠ 0 := by
    obtain ⟨x, hx⟩ := N_ne_zero K
    intro hz
    apply hx
    rw [← eval_N_poly, hz, map_zero]
  have hz : (N_poly : MvPolynomial U K)^n * P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_pow, eval_N_poly, hp, he, map_zero]
  have hP : P = 0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hn)
  intro x
  rw [← hp, hP, map_zero]

theorem N_cancel {f : V K → K}
    (hf : ∃ P : MvPolynomial U K, ∀ x, MvPolynomial.eval x P = f x)
    (he : ∀ x : V K, N x * f x = 0) : ∀ x : V K, f x = 0 :=
  N_pow_cancel 1 hf (by simpa only [pow_one] using he)

theorem quad_injective (M : U → U → K) (hs : ∀ i j, M i j = M j i)
    (hz : ∀ x : V K, (∑ i, ∑ j, M i j * x i * x j) = 0) : ∀ i j, M i j = 0 := by
  intro i j
  let e : U → V K := fun a t => if t = a then 1 else 0
  have polar (x y : V K) : (∑ i, ∑ j, (M i j * x i * y j + M i j * y i * x j)) = 0 := by
    rw [show (∑ i, ∑ j, (M i j * x i * y j + M i j * y i * x j)) =
        (∑ i, ∑ j, M i j * (x + y) i * (x + y) j) -
        (∑ i, ∑ j, M i j * x i * x j) - (∑ i, ∑ j, M i j * y i * y j) by
          simp only [← Finset.sum_sub_distrib, Pi.add_apply]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
      hz, hz, hz, sub_zero, sub_zero]
  have hb := polar (e i) (e j)
  simp only [e, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hb
  rw [hs j i] at hb
  linear_combination hb / 2


theorem quad_h_injective (hh : ∀ (x : V K) (i : U), 3 * h (h x) i = 4 * N x * x i)
    (M : U → U → K) (hs : ∀ i j, M i j = M j i)
    (hz : ∀ x : V K, (∑ i, ∑ j, M i j * h x i * h x j) = 0) :
    ∀ i j, M i j = 0 := by
  apply quad_injective M hs
  apply N_pow_cancel 2
  · refine ⟨∑ i, ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X i * MvPolynomial.X j, ?_⟩
    intro x
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  intro x
  calc
    _ = (9 / 16 : K) * ∑ i, ∑ j, M i j * h (h x) i * h (h x) j := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi : h (h x) i = 4 * N x * x i / 3 := by linear_combination hh x i / 3
      have hj : h (h x) j = 4 * N x * x j / 3 := by linear_combination hh x j / 3
      rw [hi, hj]
      ring
    _ = 0 := by rw [hz, mul_zero]

end EPR
end

/- The second, third, and fourth homogeneous equations recover v, A and l.
   Subtracting their packed matrix leaves a Cartesian matrix whose remaining
   blocks are detected by the six noncentral equations. -/
noncomputable section
namespace EPR

variable {K : Type} [Field K]

namespace Layers

theorem pack_symm (v l : V K) (A : U → U → K) (i j : W) :
    pack v l A i j = pack v l A j i := by
  rcases W_cases i with rfl | ⟨a,rfl⟩ | ⟨a,rfl⟩ | rfl <;>
    rcases W_cases j with rfl | ⟨b,rfl⟩ | ⟨b,rfl⟩ | rfl <;>
    norm_num [pack, B, b_comm]

theorem pack_00 (v l : V K) (A : U → U → K) : pack v l A 0 0 = 0 := by
  norm_num [pack, B]

theorem pack_01 (v l : V K) (A : U → U → K) (i : U) : pack v l A 0 (w₁ i) = 0 := by
  norm_num [pack, B]

theorem pack_23 (v l : V K) (A : U → U → K) (i : U) : pack v l A (w₂ i) 55 = 0 := by
  norm_num [pack, B]

theorem pack_33 (v l : V K) (A : U → U → K) : pack v l A 55 55 = 0 := by
  norm_num [pack, B]

theorem sub_cart {F D : M K} (hf : cart F) (hd : cart D) : cart (F - D) := by
  intro x
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hf x, hd x, sub_self]

variable [CharZero K]

theorem pack_cart (v l : V K) (A : U → U → K) (d : K)
    (ha : ∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k +
      A k t * C i j t)) = d * C i j k) : cart (pack v l A) := by
  apply (layers (pack_symm v l A)).mpr
  intro x
  refine ⟨pack_33 v l A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [q₁, pack_23, zero_mul, Finset.sum_const_zero, mul_zero]
  · simp only [q₂, pack_13, pack_22, b_contract, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun _ _ => by ring
  · simp only [q₃, pack_03, pack_12, tr_stab A d ha]
    linear_combination 6 * ((stab_iff A d).mp ha x)
  · have he : (∑ i, ∑ j, b l i j / 10 * h x i * h x j) = (∑ i, l i * h (h x) i) / 10 := by
      rw [← b_contract l (h x)]
      simp only [div_mul_eq_mul_div, Finset.sum_div]
    simp only [q₄, pack_02, pack_11, he, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    linear_combination (3 * l i / 10) * h_h x i
  · simp only [q₅, pack_01, zero_mul, Finset.sum_const_zero, mul_zero]
  · simp only [q₆, pack_00, zero_mul]

theorem detect₀₁ (u : V K) (hz : ∀ x, N x * (∑ i, u i * h x i) = 0) :
    ∀ i, u i = 0 := by
  have h₁ : ∀ x, (∑ i, u i * h x i) = 0 := by
    apply N_cancel _ hz
    exact ⟨∑ i, MvPolynomial.C (u i) * h_poly i, fun x => by
      simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_h_poly]⟩
  have h₂ := quad_injective (b u) (b_comm u) (fun x => by rw [b_contract]; exact h₁ x)
  intro i
  rw [← b_rec u i]
  exact h₂ _ _

theorem reduced {F : M K} (hs : ∀ i j, F i j = F j i) (hf : cart F)
    (h₀₂ : ∀ i, F 0 (w₂ i) = 0) (h₀₃ : F 0 55 = 0)
    (h₁₂ : ∀ i j, F (w₁ i) (w₂ j) = 0) (h₁₃ : ∀ i, F (w₁ i) 55 = 0) :
    F = 0 := by
  have he := (layers hs).mp hf
  have h₃₃ := (he 0).1
  have h₂₃ (i : U) : F (w₂ i) 55 = 0 := by
    have hz := (he (fun a => if a = i then 1 else 0)).2.1
    simp only [q₁, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hz
    linear_combination hz / 6
  have h₂₂ : ∀ i j, F (w₂ i) (w₂ j) = 0 := by
    apply quad_injective (fun i j => F (w₂ i) (w₂ j)) (fun i j => hs _ _)
    intro x
    have hz := (he x).2.2.1
    simp only [q₂, h₁₃, zero_mul, Finset.sum_const_zero, mul_zero, zero_add] at hz
    linear_combination hz / 9
  have h₁₁ : ∀ i j, F (w₁ i) (w₁ j) = 0 := by
    apply quad_h_injective h_h (fun i j => F (w₁ i) (w₁ j)) (fun i j => hs _ _)
    intro x
    have hz := (he x).2.2.2.2.1
    simp only [q₄, h₀₂, zero_mul, Finset.sum_const_zero, mul_zero, zero_add] at hz
    linear_combination hz / 9
  have h₀₁ : ∀ i, F 0 (w₁ i) = 0 := by
    apply detect₀₁ (fun i => F 0 (w₁ i))
    intro x
    have hz := (he x).2.2.2.2.2.1
    unfold q₅ at hz
    linear_combination hz / 6
  have h₀₀ : F 0 0 = 0 := by
    obtain ⟨x,hx⟩ := N_ne_zero K
    exact (mul_eq_zero.mp (show F 0 0 * N x ^ 2 = 0 from (he x).2.2.2.2.2.2)).resolve_right
      (pow_ne_zero _ hx)
  funext a b
  change F a b = 0
  rcases W_cases a with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | rfl <;>
    rcases W_cases b with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩ | rfl <;>
    first
    | solve | simp only [h₀₀, h₀₁, h₀₂, h₀₃, h₁₁, h₁₂, h₁₃, h₂₂, h₂₃, h₃₃]
    | rw [hs]; simp only [h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃]

end Layers

open Layers in
theorem raw_iff_cart [CharZero K] {F : M K} (hs : ∀ i j, F i j = F j i) :
    raw (fun _ _ => True) F ↔ cart F := by
  rw [raw_iff_pack]
  constructor
  · rintro ⟨v,l,A,d,ha,rfl⟩
    exact pack_cart v l A d ha
  · intro hf
    let v : V K := fun i => -2 * F (w₁ i) 55 / 3
    let l : V K := fun i => -5 * F 0 (w₂ i)
    let A : U → U → K := fun i j => F (w₁ j) (w₂ i)
    let d := -F 0 55 / 3
    have ha : ∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k +
        A k t * C i j t)) = d * C i j k := by
      apply (stab_iff A d).mpr
      intro x
      have he := ((layers hs).mp hf x).2.2.2.1
      unfold q₃ at he
      unfold A d
      linear_combination he / 6
    refine ⟨v, l, A, d, ha, sub_eq_zero.mp ?_⟩
    refine reduced ?_ (sub_cart hf (pack_cart v l A d ha)) ?_ ?_ ?_ ?_
    · intro i j
      simp only [Pi.sub_apply, hs i j, pack_symm v l A i j]
    · intro i
      simp only [Pi.sub_apply, pack_02, l]
      ring
    · simp only [Pi.sub_apply, pack_03, tr_stab A d ha, d]
      ring
    · intro i j
      simp only [Pi.sub_apply, pack_12, A, sub_self]
    · intro i
      simp only [Pi.sub_apply, pack_13, v]
      ring

end EPR
end
end

section
/- Restriction, rigidity, filtered stages, and propagation across disjoint edges. -/

noncomputable section
open scoped Classical
namespace EPR
variable {K : Type} [Field K] {r n j : ℕ} {X : Y K r} {d : I r → ℕ}

theorem cut_applies (d : I r → ℕ) (X : Y K r) (c : I r → W) (h : g ∘ c = d) :
    cut d X c = X c := ite_eq_left h

theorem cut_vanishes (d : I r → ℕ) (X : Y K r) (c : I r → W) (h : g ∘ c ≠ d) :
    cut d X c = 0 := ite_eq_right h

theorem cut_idempotent (d : I r → ℕ) (X : Y K r) : cut d (cut d X) = cut d X := by
  funext c
  by_cases h : g ∘ c = d <;> simp [cut, h]

theorem top_zero (K : Type) [Field K] (r n : ℕ) : top n (0 : Y K r) := by
  refine ⟨⟨fun _ => Submodule.zero_mem _, fun _ _ _ _ => rfl⟩, ?_, fun _ _ => rfl⟩
  intro p _ _ _
  exact raw_zero _

theorem profile_comp (c : I r → W) (σ : Equiv.Perm (I r)) (hσ : d ∘ σ = d) :
    g ∘ (c ∘ σ.symm) = d ↔ g ∘ c = d := by
  constructor
  · intro hc
    funext i
    have hi := congrFun hc (σ i)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      hi.trans (congrFun hσ i)
  · intro hc
    funext i
    have hi := congrFun hσ (σ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi
    exact (congrFun hc (σ.symm i)).trans hi.symm

theorem cut_base (d : I r → ℕ) (hb : base j (fun _ => True) X) :
    base j (fun σ => d ∘ σ = d) (cut d X) := by
  constructor
  · intro c
    by_cases h : g ∘ c = d
    · rw [cut_applies _ _ _ h]
      exact hb.1 c
    · rw [cut_vanishes _ _ _ h]
      exact Submodule.zero_mem _
  · intro σ hσ c H
    by_cases h : g ∘ c = d
    · rw [cut_applies _ _ _ ((profile_comp c σ hσ).mpr h), cut_applies _ _ _ h]
      exact hb.2 σ trivial c H
    · rw [cut_vanishes _ _ _ (mt (profile_comp c σ hσ).mp h), cut_vanishes _ _ _ h]
      rfl

def away (d : I r → ℕ) (c : I r → W) (p : G r) : Prop :=
  ∀ a, a ≠ p.1 → a ≠ p.2 → g (c a) = d a

theorem away_iff (d : I r → ℕ) (c : I r → W) {p : G r} (hp : p.1 ≠ p.2)
    {i j : W} (hi : g i = d p.1) (hj : g j = d p.2) :
    g ∘ recolor c p i j = d ↔ away d c p := by
  constructor
  · intro h a ha hb
    simpa only [Function.comp_apply, recolor_else c p i j a ha hb] using congrFun h a
  · intro h
    funext a
    change g (recolor c p i j a) = d a
    by_cases ha : a = p.1
    · rw [ha, recolor_left c hp, hi]
    by_cases hb : a = p.2
    · rw [hb, recolor_right, hj]
    rw [recolor_else _ _ _ _ _ ha hb, h a ha hb]

theorem cut_test (d : I r → ℕ) (ht : test X full) :
    test (cut d X) (fun p => raw (fun i j => g i = d p.1 ∧ g j = d p.2)) := by
  intro p hp c H
  change raw (fun i j => g i = d p.1 ∧ g j = d p.2) (residue (cut d X) c p H)
  by_cases h : away d c p
  · apply raw_restrict (F := residue X c p H) (s := fun _ _ => True) (ht p hp c H)
      (fun _ _ _ => trivial)
    rintro i j ⟨hi,hj⟩
    unfold residue
    rw [cut_applies _ _ _ ((away_iff d c hp hi hj).mpr h)]
  · apply raw_restrict (raw_zero (K := K) (fun _ _ => True)) (fun _ _ _ => trivial)
    rintro i j ⟨hi,hj⟩
    unfold residue
    rw [cut_vanishes _ _ _ (mt (away_iff d c hp hi hj).mp h)]
    rfl

theorem cut_mixed (d : I r → ℕ) (ht : top n X) : mixed d (cut d X) :=
  ⟨cut_idempotent d X, cut_base d ht.1, cut_test d ht.2.1⟩

end EPR
end

noncomputable section
open scoped Classical
namespace EPR
variable {K : Type} [Field K] {r n j : ℕ} {X D : Y K r} {d e : I r → ℕ}

def central (d : I r → ℕ) : Prop := ∀ i, d i = 1 ∨ d i = 2

theorem central_sum_bounds (hd : central d) : r ≤ (∑ i, d i) ∧ (∑ i, d i) ≤ 2*r := by
  constructor
  · have h : (∑ _ : I r, 1) ≤ ∑ i, d i :=
      Finset.sum_le_sum fun i _ => by rcases hd i with h|h <;> omega
    simpa [I] using h
  · have h : (∑ i, d i) ≤ ∑ _ : I r, 2 :=
      Finset.sum_le_sum fun i _ => by rcases hd i with h|h <;> omega
    simpa [I, Nat.mul_comm] using h

theorem central_counts (hd : central d) :
    (∑ i, d i) + (∑ i, if d i = 1 then 1 else 0) = 2*r ∧
    (∑ i, d i) = r + (∑ i, if d i = 2 then 1 else 0) := by
  constructor
  · rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : I r, 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hd i with h|h <;> simp [h]
      _ = _ := by simp [I, Nat.mul_comm]
  · calc
      _ = ∑ i, (1 + if d i = 2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hd i with h|h <;> simp [h]
      _ = _ := by simp [Finset.sum_add_distrib, I]

theorem central_perm (hd : central d) (he : central e) (hs : ∑ i, d i = ∑ i, e i) :
    ∃ σ : Equiv.Perm (I r), d ∘ σ.symm = e := by
  have hc : ∀ t, Fintype.card {i // d i = t} = Fintype.card {i // e i = t} := by
    intro t
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    have ⟨hd1, hd2⟩ := central_counts hd
    have ⟨he1, he2⟩ := central_counts he
    by_cases h1 : t = 1
    · subst t
      omega
    by_cases h2 : t = 2
    · subst t
      omega
    apply Finset.sum_congr rfl
    intro i _
    have hd' := hd i
    have he' := he i
    rw [ite_eq_right (by omega : d i ≠ t), ite_eq_right (by omega : e i ≠ t)]
  let φ (t : ℕ) : {i // d i = t} ≃ {i // e i = t} := Fintype.equivOfCardEq (hc t)
  let σ := Equiv.ofFiberEquiv (f := d) (g := e) φ
  refine ⟨σ, ?_⟩
  funext i
  have h : e (σ (σ.symm i)) = d (σ.symm i) := Equiv.ofFiberEquiv_map φ _
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

def cost (c : I r → W) : ℕ := ∑ i, if mid (c i) then 0 else 1

theorem cost_le (c : I r → W) : cost c ≤ r := by
  have h : cost c ≤ ∑ _ : I r, 1 := by
    apply Finset.sum_le_sum
    intro i _
    split <;> decide
  simpa [I] using h

theorem cost_zero_iff (c : I r → W) : cost c = 0 ↔ ∀ i, mid (c i) := by
  simp [cost, Finset.sum_eq_zero_iff]

theorem cost_perm (c : I r → W) (σ : Equiv.Perm (I r)) : cost (c ∘ σ) = cost c :=
  Equiv.sum_comp σ (fun i => if mid (c i) then 0 else 1)

theorem cost_recolor_le (c : I r → W) (p : G r) {a b : W} (ha : mid a) (hb : mid b) :
    cost (recolor c p a b) ≤ cost c := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = p.2
  · subst i; simp [hb]
  by_cases hj : i = p.1
  · subst i; simp [recolor, hi, ha]
  rw [recolor_else _ _ _ _ _ hj hi]

theorem cost_recolor_lt (c : I r → W) (p : G r) {a b : W} (ha : mid a) (hb : mid b)
    (hb₀ : ¬ (mid (c p.1) ∧ mid (c p.2))) :
    cost (recolor c p a b) < cost c := by
  have h1 : mid (recolor c p a b p.1) := by
    by_cases h : p.1 = p.2
    · rw [h, recolor_right]; exact hb
    rw [recolor_left c h]; exact ha
  have h2 : mid (recolor c p a b p.2) := by rw [recolor_right]; exact hb
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : i = p.1
    · subst i; simp [h1]
    by_cases h' : i = p.2
    · subst i; simp [hb]
    rw [recolor_else _ _ _ _ _ h h']
  · by_cases h : mid (c p.1)
    · have h' : ¬ mid (c p.2) := fun he => hb₀ ⟨h, he⟩
      exact ⟨p.2, Finset.mem_univ _, by rw [ite_eq_left h2, ite_eq_right h']; decide⟩
    · exact ⟨p.1, Finset.mem_univ _, by rw [ite_eq_left h1, ite_eq_right h]; decide⟩

theorem recolor_swap (c : I r → W) (u v : I r) (hu : u ≠ v) (i j : W) :
    recolor c (u,v) i j ∘ (Equiv.swap u v).symm = recolor c (u,v) j i := by
  funext a
  by_cases ha : a = u
  · subst a; simp [recolor, hu]
  by_cases hb : a = v
  · subst a; simp [recolor, hu]
  simp [recolor,Equiv.swap_apply_def,ha,hb]

theorem residue_symm (hb : base j (fun _ => True) X) (c : I r → W) {p : G r}
    (hp : p.1 ≠ p.2) (H : List (G r)) (a b : W) :
    residue X c p H a b = residue X c p H b a := by
  obtain ⟨u,v⟩ := p
  have e := hb.2 (Equiv.swap u v) trivial (recolor c (u,v) a b) ((u,v)::H)
  rw [recolor_swap c u v hp, List.map_cons] at e
  change X _ ((Equiv.swap u v u, Equiv.swap u v v) :: _) = _ at e
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
    edge_swap_first (hb.1 (recolor c (u,v) b a))] at e
  exact e.symm

theorem test_equiv
    (raw_cart : ∀ F : M K, (∀ i j, F i j = F j i) → (raw (fun _ _ => True) F ↔ cart F))
    (hb : base j (fun _ => True) X) : test X full ↔ test X (fun _ => cart) := by
  constructor
  · intro h p hp c H
    exact (raw_cart _ (residue_symm hb c hp H)).mp (h p hp c H)
  · intro h p hp c H
    exact (raw_cart _ (residue_symm hb c hp H)).mpr (h p hp c H)

end EPR
end

/- Top-degree rigidity follows by induction on the number of noncentral labels.
   On an incident first edge the full matrix is recovered by its four central blocks. -/
noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} [Field K] {r n : ℕ} {X D : Y K r} {d : I r → ℕ}

def FirstTest (K : Type) [Field K] (r : ℕ) : Prop :=
  ∀ {f : List (G r) → K}, f ∈ edge (r-1) → ∀ i : I r,
    (∀ v, v ≠ i → ∀ H, f ((i,v) :: H) = 0) → f = 0

theorem top_profile_agree (hX : top n X) (hD : top n D)
    (hd : central d) (hn : ∑ i, d i = n) (eq : cut d X = cut d D)
    (c : I r → W) (hc : ∀ i, mid (c i)) : X c = D c := by
  by_cases hsum : ∑ i, g (c i) = n
  · obtain ⟨σ, hσ⟩ := central_perm (d := g ∘ c) hc hd (hsum.trans hn.symm)
    have h : g ∘ (c ∘ σ.symm) = d := hσ
    have ha := congrFun eq (c ∘ σ.symm)
    rw [cut_applies d X _ h, cut_applies d D _ h] at ha
    funext H
    rw [← hX.1.2 σ trivial c H, ← hD.1.2 σ trivial c H, ha]
  · rw [hX.2.2 c hsum, hD.2.2 c hsum]

variable [CharZero K]

theorem top_ext (detect : FirstTest K r)
    (hX : top n X) (hD : top n D) (h : ∀ c, (∀ i, mid (c i)) → X c = D c) :
    X = D := by
  funext c
  induction hcost : cost c using Nat.strong_induction_on generalizing c with
  | ind m ih =>
    by_cases hc : ∀ i, mid (c i)
    · exact h c hc
    push Not at hc
    obtain ⟨i,hi⟩ := hc
    apply sub_eq_zero.mp
    refine detect (Submodule.sub_mem _ (hX.1.1 c) (hD.1.1 c)) i ?_
    intro v hv H
    let p : G r := (i,v)
    have ex : raw (fun _ _ => True) (residue X c p H) := hX.2.1 p hv.symm c H
    have ed : raw (fun _ _ => True) (residue D c p H) := hD.2.1 p hv.symm c H
    have er : residue X c p H = residue D c p H := by
      refine raw_ext ex ed ?_
      intro a b ha hb
      have hlt := cost_recolor_lt c p ha hb (fun hm => hi hm.1)
      have eq := ih _ (hlt.trans_eq hcost) _ rfl
      exact congrFun eq (p :: H)
    have e := congrFun (congrFun er (c p.1)) (c p.2)
    simp only [residue, recolor_self] at e
    exact sub_eq_zero.mpr e

theorem top_outside (detect : FirstTest K r) (hs : n < r ∨ 2*r < n) (hX : top n X) :
    X = 0 := by
  apply top_ext detect hX (top_zero K r n)
  intro c hc
  apply hX.2.2 c
  have h : r ≤ (∑ i, g (c i)) ∧ (∑ i, g (c i)) ≤ 2*r :=
    central_sum_bounds (d := g ∘ c) hc
  omega

theorem top_unique (detect : FirstTest K r) (hX : top n X) (hD : top n D)
    (hd : central d) (hn : ∑ i, d i = n) (eq : cut d X = cut d D) : X = D :=
  top_ext detect hX hD (top_profile_agree hX hD hd hn eq)

end EPR
end

noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} [Field K] {r : ℕ}

def Paired (X : Y K r) (c : I r → W) (p : G r) (H : List (G r)) : Prop :=
  raw (fun i j => (mid i ∧ mid j) ∨ (i = c p.1 ∧ j = c p.2)) (residue X c p H)

def GoodAt (X : Y K r) (c : I r → W) (u : I r) : Prop :=
  ∀ v : I r, v ≠ u → ∀ H : List (G r), Paired X c (v,u) H

structure Stage (m : ℕ) (X : Y K r) : Prop where
  mem : ∀ c, X c ∈ edge (r-1)
  perm : ∀ c, cost c ≤ m → ∀ (σ : Equiv.Perm (I r)) (H : List (G r)),
    X (c ∘ σ.symm) (H.map (Prod.map σ σ)) = X c H
  pairs : ∀ c, cost c ≤ m → ∀ p : G r, p.1 ≠ p.2 → ∀ H, Paired X c p H

structure Next (m : ℕ) (X : Y K r) : Prop where
  old : Stage m X
  stars : ∀ c, cost c = m+1 → ∃ u, ¬ mid (c u) ∧
    ∀ c', (∀ a, mid (c' a) ↔ mid (c a)) → GoodAt X c' u

variable {X : Y K r} {c : I r → W} {p : G r} {H : List (G r)}

theorem paired_iff : Paired X c p H ↔
    ∃ F : M K, raw (fun _ _ => True) F ∧
      (∀ i j, mid i → mid j → F i j = residue X c p H i j) ∧
      F (c p.1) (c p.2) = X c (p :: H) := by
  constructor
  · rintro ⟨v,l,A,δ,hA,hF⟩
    refine ⟨pack v l A, raw_iff_pack.mpr ⟨v,l,A,δ,hA,rfl⟩,
      fun i j hi hj => (hF i j (Or.inl ⟨hi,hj⟩)).symm, ?_⟩
    have eq := (hF (c p.1) (c p.2) (Or.inr ⟨rfl,rfl⟩)).symm
    simp only [residue, recolor_self] at eq
    exact eq
  · rintro ⟨F,hF,hM,hc⟩
    refine raw_restrict hF (fun _ _ _ => trivial) ?_
    rintro i j (⟨hi,hj⟩|⟨rfl,rfl⟩)
    · exact (hM _ _ hi hj).symm
    · rw [residue, recolor_self, hc]

theorem Paired.mid_raw (h : Paired X c p H) :
    raw (fun i j => mid i ∧ mid j) (residue X c p H) :=
  raw_restrict h (fun _ _ hij => Or.inl hij) (fun _ _ _ => rfl)

theorem Paired.determined [CharZero K] (h : Paired X c p H)
    {F : M K} (hF : raw (fun _ _ => True) F)
    (hM : ∀ i j, mid i → mid j → F i j = residue X c p H i j) :
    F (c p.1) (c p.2) = X c (p :: H) := by
  obtain ⟨D,hD,hE,hc⟩ := paired_iff.mp h
  rw [raw_ext hF hD (fun i j hi hj => (hM i j hi hj).trans (hE i j hi hj).symm), hc]

end EPR
end

noncomputable section
open scoped Classical
namespace EPR
variable {r : ℕ}

theorem weight_recolor (c : I r → W) {p : G r} (hp : p.1 ≠ p.2) (i j : W) :
    (∑ k, g (recolor c p i j k)) =
      (∑ k ∈ (Finset.univ.erase p.1).erase p.2, g (c k)) + g i + g j := by
  have h₂ : p.2 ∈ (Finset.univ.erase p.1 : Finset (I r)) :=
    Finset.mem_erase.mpr ⟨hp.symm,Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ (fun k => g (recolor c p i j k)) (Finset.mem_univ p.1),
    ← Finset.sum_erase_add _ (fun k => g (recolor c p i j k)) h₂,
    recolor_left c hp, recolor_right,add_right_comm]
  apply congrArg (· + g j)
  apply congrArg (· + g i)
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨h₂',h₁'⟩ := Finset.mem_erase.mp hk
  rw [recolor_else _ _ _ _ _ (Finset.mem_erase.mp h₁').1 h₂']

end EPR
end

noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} {r n : ℕ} {X : Y K r} {d : I r → ℕ}

def weightCut [Zero K] (n : ℕ) (X : Y K r) (c : I r → W) : List (G r) → K :=
  if (∑ i, g (c i)) = n then X c else 0

variable [Field K]

theorem cut_weight (hn : ∑ i, d i = n) (X : Y K r) :
    cut d (weightCut n X) = cut d X := by
  funext c
  by_cases h : g ∘ c = d
  · have hc : ∑ i, g (c i) = n := by
      change ∑ i, (g ∘ c) i = n
      rw [h,hn]
    rw [cut_applies _ _ _ h,cut_applies _ _ _ h,weightCut,ite_eq_left hc]
  · rw [cut_vanishes _ _ _ h,cut_vanishes _ _ _ h]

/-- The six nonzero blocks split into three independent total degrees. -/
theorem weight_B (s n : ℕ) (v l : V K) (A : U → U → K) (i j : W) :
    B (if s+4 = n then v else 0) (if s+2 = n then l else 0)
      (if s+3 = n then A else 0) i j =
      if s + g i + g j = n then B v l A i j else 0 := by
  by_cases h02 : g i = 0 ∧ g j = 2
  · by_cases h : s+2 = n <;> simp [B,h02.1,h02.2,h]
  by_cases h03 : g i = 0 ∧ g j = 3
  · by_cases h : s+3 = n <;> simp [B,h03.1,h03.2,h]
  by_cases h11 : g i = 1 ∧ g j = 1
  · by_cases h : s+2 = n <;> simp [B,h11.1,h11.2,Nat.add_assoc,h,b]
  by_cases h12 : g i = 1 ∧ g j = 2
  · by_cases h : s+3 = n <;> simp [B,h12.1,h12.2,Nat.add_assoc,h]
  by_cases h13 : g i = 1 ∧ g j = 3
  · by_cases h : s+4 = n <;> simp [B,h13.1,h13.2,Nat.add_assoc,h]
  by_cases h22 : g i = 2 ∧ g j = 2
  · by_cases h : s+4 = n <;> simp [B,h22.1,h22.2,Nat.add_assoc,h,b]
  simp [B,h02,h03,h11,h12,h13,h22]

theorem raw_weight (s n : ℕ) {F : M K} (hf : raw (fun _ _ => True) F) :
    raw (fun _ _ => True) (fun i j => if s + g i + g j = n then F i j else 0) := by
  obtain ⟨v,l,A,δ,hA,hF⟩ := hf
  refine ⟨if s+4 = n then v else 0,if s+2 = n then l else 0,
    if s+3 = n then A else 0,if s+3 = n then δ else 0,?_,?_⟩
  · intro a b c
    by_cases h : s+3 = n
    · simpa only [ite_eq_left h] using hA a b c
    · simp [h]
  · intro i j _
    dsimp only
    rw [hF i j trivial,weight_B,weight_B]
    by_cases h : g i ≤ g j
    · simp [h]
    · simp [h,add_right_comm s (g j) (g i)]

theorem weight_top (n : ℕ) (hb : base (r-1) (fun _ => True) X) (ht : test X full) :
    top n (weightCut n X) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro c
    unfold weightCut
    split
    · exact hb.1 c
    · exact Submodule.zero_mem _
  · intro σ _ c H
    have hm : (∑ i, g ((c ∘ σ.symm) i)) = ∑ i, g (c i) :=
      Equiv.sum_comp σ.symm (fun i => g (c i))
    unfold weightCut
    rw [hm]
    split
    · exact hb.2 σ trivial c H
    · rfl
  · intro p hp c H
    let s := ∑ k ∈ (Finset.univ.erase p.1).erase p.2, g (c k)
    change raw (fun _ _ => True) (residue (weightCut n X) c p H)
    have he : residue (weightCut n X) c p H =
        (fun i j => if s + g i + g j = n then residue X c p H i j else 0) := by
      funext i j
      unfold residue weightCut
      rw [weight_recolor c hp]
      split <;> rfl
    rw [he]
    exact raw_weight s n (ht p hp c H)
  · intro c hc
    exact ite_eq_right hc

end EPR
end

noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} [Field K] {r : ℕ} {s : W → W → Prop}

theorem pack_add (v w l t : V K) (A D : U → U → K) (i j : W) :
    pack (v+w) (l+t) (A+D) i j = pack v l A i j + pack w t D i j := by
  simp only [pack, B, b, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  split_ifs <;> ring

theorem pack_smul (a : K) (v l : V K) (A : U → U → K) (i j : W) :
    pack (a • v) (a • l) (a • A) i j = a * pack v l A i j := by
  have h (w : V K) (u z : U) : b (a • w) u z = a * b w u z := by
    simp only [b, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have ht : (∑ i, a * A i i) = a * ∑ i, A i i := by
    simp [Finset.mul_sum]
  simp only [pack, B, h, ht, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem pack_comm (v l : V K) (A : U → U → K) (a b' : W) :
    pack v l A a b' = pack v l A b' a := by
  by_cases he : g a = g b'
  · unfold pack
    rw [ite_eq_left (le_of_eq he), ite_eq_left (le_of_eq he.symm)]
    unfold B
    simp only [he, b_comm l (idx a) (idx b'), b_comm v (idx a) (idx b')]
    have hle := g_le b'
    interval_cases g b' <;> simp
  · rcases lt_or_gt_of_ne he with h | h
    · exact (ite_eq_left h.le).trans (ite_eq_right (not_le.mpr h)).symm
    · exact (ite_eq_right (not_le.mpr h)).trans (ite_eq_left h.le).symm

theorem raw_add {F D : M K} (hf : raw s F) (hd : raw s D) : raw s (F+D) := by
  obtain ⟨v,l,A,δ,hA,he⟩ := hf
  obtain ⟨w,t,E,ε,hE,hg⟩ := hd
  refine ⟨v+w,l+t,A+E,δ+ε,?_,?_⟩
  · intro i j k
    rw [add_mul, ← hA, ← hE, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Pi.add_apply]
    ring
  · intro i j h
    change F i j + D i j = pack _ _ _ i j
    rw [he _ _ h, hg _ _ h, pack_add]
    rfl

theorem raw_smul {F : M K} (a : K) (hf : raw s F) : raw s (a • F) := by
  obtain ⟨v,l,A,δ,hA,he⟩ := hf
  refine ⟨a • v,a • l,a • A,a*δ,?_,?_⟩
  · intro i j k
    rw [mul_assoc, ← hA, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro i j h
    change a * F i j = pack _ _ _ i j
    rw [he _ _ h, pack_smul]
    rfl

def rawSpace (K : Type) [Field K] (s : W → W → Prop) : Submodule K (M K) :=
  Submodule.ofLinearComb {F | raw s F} ⟨0, raw_zero s⟩ fun _ hx _ hy a b =>
    raw_add (raw_smul a hx) (raw_smul b hy)

theorem raw_neg {F : M K} (hf : raw s F) : raw s (-F) := (rawSpace K s).neg_mem hf

def pixel (i j : W) : M K := fun a b => if i = a then (if j = b then 1 else 0) else 0

theorem dual_expand (L : Module.Dual K (M K)) (F : M K) :
    L F = ∑ i, ∑ j, L (pixel i j) * F i j := by
  have h : F = ∑ i, ∑ j, F i j • (pixel i j : M K) := by
    funext a b
    simp [Finset.sum_apply,pixel,mul_ite]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem edge_dual {j : ℕ} (L : Module.Dual K (M K)) (T : List (G r) → M K)
    (hT : ∀ a b, (fun H => T H a b) ∈ edge j) : (fun H => L (T H)) ∈ edge j := by
  have e : (fun H => L (T H)) =
      ∑ a, ∑ b, L (pixel a b) • (fun H => T H a b) := by
    funext H
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact dual_expand L (T H)
  rw [e]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hT a b)

theorem raw_dual {t : W → W → Prop} (L : Module.Dual K (M K)) (T : W → W → M K)
    (hT : ∀ a b, raw t (T a b)) :
    raw t (fun x y => L (fun a b => T a b x y)) := by
  have e : (fun x y => L (fun a b => T a b x y)) =
      ∑ a, ∑ b, L (pixel a b) • T a b := by
    funext x y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact dual_expand L (fun a b => T a b x y)
  rw [e]
  exact Submodule.sum_mem (rawSpace K t) fun a _ =>
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hT a b)

end EPR
end

/- A constraint with values in a linear subspace can be tested after a second
   contraction.  On disjoint edges the two linear constraints commute. -/
noncomputable section
open scoped Classical
namespace EPR
variable {K : Type} [Field K] {r : ℕ} {s : W → W → Prop}

def window (x y : W) (i j : W) : Prop := (mid i ∧ mid j) ∨ (i=x ∧ j=y)

theorem second_test {X : Y K r} (mem : ∀ c, X c ∈ edge (r-1))
    (c : I r → W) (p : G r) (i : I r) (hp : p.1 ≠ p.2) (ha : p.1 ≠ i) (hb : p.2 ≠ i)
    (hs : ∀ v, v ≠ i → ∀ H, Paired X c p ((v,i)::H)) (H : List (G r)) :
    Paired X c p H := by
  let L := rawSpace K (window (c p.1) (c p.2))
  change residue X c p H ∈ L
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).mp
  intro φ hφ
  let T : List (G r) → M K := fun w a b => X (recolor c p a b) w
  have he : (fun w => φ (T w)) ∈ edge (r-1) :=
    edge_dual φ T (fun _ _ => mem _)
  refine edge_after_first_zero he p i hp ha hb ?_ H
  intro v hv w
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (hs v hv w)

theorem raw_at_zero [CharZero K] {F : M K} {x y : W} (h : raw (window x y) F)
    (hM : ∀ a b, mid a → mid b → F a b = 0) : F x y = 0 := by
  obtain ⟨v,l,A,d,hA,hF⟩ := h
  have hp : raw (fun _ _ => True) (pack v l A) :=
    raw_iff_pack.mpr ⟨v,l,A,d,hA,rfl⟩
  have hz : pack v l A = 0 := raw_ext hp (raw_zero _) (fun a b ha hb =>
    (hF a b (Or.inl ⟨ha,hb⟩)).symm.trans (hM a b ha hb))
  exact (hF x y (Or.inr ⟨rfl,rfl⟩)).trans (congrFun (congrFun hz x) y)

theorem raw_grid [CharZero K] (T : W → W → M K) (x y : W)
    (rows : ∀ a b, s a b → raw (window x y) (T a b))
    (cols : ∀ u v, mid u → mid v → raw s (fun a b => T a b u v)) :
    raw s (fun a b => T a b x y) := by
  let D : W → W → M K := fun a b => if s a b then T a b else 0
  have hD : ∀ a b, raw (window x y) (D a b) := by
    intro a b
    by_cases hab : s a b
    · rw [show D a b = T a b from ite_eq_left hab]
      exact rows a b hab
    · rw [show D a b = 0 from ite_eq_right hab]
      exact raw_zero _
  have hcol : ∀ u v, mid u → mid v → raw s (fun a b => D a b u v) := by
    intro u v hu hv
    exact raw_restrict (cols u v hu hv) (fun _ _ h => h)
      (fun a b hab => by simp only [D, ite_eq_left hab])
  have hxy : (fun a b => D a b x y) ∈ rawSpace K s := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    apply raw_at_zero (raw_dual φ D hD) (x := x) (y := y)
    intro a b ha hb
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (hcol a b ha hb)
  exact raw_restrict (F := fun a b => D a b x y) (s := s) hxy (fun _ _ h => h)
    (fun a b hab => by simp only [D, ite_eq_left hab])

theorem paired_flip {X : Y K r} (mem : ∀ c, X c ∈ edge (r-1)) (c : I r → W)
    (a b : I r) (hab : a ≠ b) (h : ∀ H, Paired X c (b,a) H) (H : List (G r)) :
    Paired X c (a,b) H := by
  obtain ⟨F,hF,hM,hc⟩ := paired_iff.mp (h (H.map (Prod.map (Equiv.swap a b) (Equiv.swap a b))))
  obtain ⟨v,l,A,d,hA,rfl⟩ := raw_iff_pack.mp hF
  refine paired_iff.mpr ⟨pack v l A, raw_iff_pack.mpr ⟨v,l,A,d,hA,rfl⟩,?_,?_⟩
  · intro i j hi hj
    rw [pack_comm, hM j i hj hi]
    unfold residue
    rw [edge_swap_first (mem _)]
    have he : recolor c (b,a) j i = recolor c (a,b) i j :=
      Function.update_comm (β := fun _ => W) hab.symm j i c
    rw [he]
  · simp only [edge_swap_first (mem _)] at hc
    exact (pack_comm _ _ _ _ _).trans hc

end EPR
end

/- With four distinct vertices the two edge contractions anticommute.
   We can extend one pair of colours and test against linear forms on the other. -/
noncomputable section
open scoped Classical
namespace EPR
variable {K : Type} [Field K] {r m : ℕ} {X : Y K r}

theorem recolor_disjoint (c : I r → W) {a b v u : I r}
    (hav : a ≠ v) (hau : a ≠ u) (hbv : b ≠ v) (hbu : b ≠ u) (i j k l : W) :
    recolor (recolor c (a,b) i j) (v,u) k l =
    recolor (recolor c (v,u) k l) (a,b) i j := by
  unfold recolor
  simp only
  rw [Function.update_comm (β := fun _ => W) hbv,
      Function.update_comm (β := fun _ => W) hav,
      Function.update_comm (β := fun _ => W) hbu,
      Function.update_comm (β := fun _ => W) hau]

theorem recolor_star (hx : Stage m X) (c : I r → W) (hc : cost c = m+1)
    (u : I r) (hs : ∀ c', (∀ a, mid (c' a) ↔ mid (c a)) → GoodAt X c' u)
    (p : G r) (hp : p.1 ≠ p.2) (i j : W) (hij : window (c p.1) (c p.2) i j) :
    GoodAt X (recolor c p i j) u := by
  rcases hij with ⟨hi,hj⟩|⟨rfl,rfl⟩
  · by_cases h : mid (c p.1) ∧ mid (c p.2)
    · apply hs
      intro t
      by_cases ht : t = p.1
      · subst t; rw [recolor_left c hp]; exact iff_of_true hi h.1
      by_cases ht' : t = p.2
      · subst t; rw [recolor_right]; exact iff_of_true hj h.2
      rw [recolor_else _ _ _ _ _ ht ht']
    · have hlt := cost_recolor_lt c p hi hj h
      exact fun v hv H => hx.pairs _ (by omega) (v,u) hv H
  · rw [recolor_self]
    exact hs _ fun _ => Iff.rfl

theorem next_sep [CharZero K] (hx : Next m X) (c : I r → W)
    (hc : cost c = m+1) (u : I r) (hu : ¬mid (c u))
    (hs : ∀ c', (∀ a, mid (c' a) ↔ mid (c a)) → GoodAt X c' u)
    {a b v : I r} (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (hvu : v ≠ u) (hav : a ≠ v) (hbv : b ≠ v) (H : List (G r)) :
    Paired X c (a,b) ((v,u)::H) := by
  let s := window (c a) (c b)
  let T : W → W → M K := fun i j k l =>
    X (recolor (recolor c (a,b) i j) (v,u) k l) ((v,u)::(a,b)::H)
  have rows : ∀ i j, s i j → raw (window (c v) (c u)) (T i j) := by
    intro i j hij
    have e := recolor_star hx.old c hc u hs (a,b) hab i j hij v hvu ((a,b)::H)
    change raw (window (recolor c (a,b) i j v) (recolor c (a,b) i j u)) (T i j) at e
    rw [recolor_else c (a,b) i j v hav.symm hbv.symm,
        recolor_else c (a,b) i j u hau.symm hbu.symm] at e
    exact e
  have cols : ∀ k l, mid k → mid l → raw s (fun i j => T i j k l) := by
    intro k l hk hl
    have hlt := cost_recolor_lt c (v,u) hk hl (fun h => hu h.2)
    have e := hx.old.pairs (recolor c (v,u) k l) (by omega) (a,b) hab ((v,u)::H)
    change raw (window (recolor c (v,u) k l a) (recolor c (v,u) k l b))
      (residue X (recolor c (v,u) k l) (a,b) ((v,u)::H)) at e
    rw [recolor_else c (v,u) k l a hav hau, recolor_else c (v,u) k l b hbv hbu] at e
    refine raw_restrict (raw_neg e) (fun _ _ h => h) ?_
    intro i j _
    simp only [T, Pi.neg_apply, residue, recolor_disjoint c hav hau hbv hbu i j k l]
    exact edge_sep (hx.old.mem _) hav.symm hbv.symm hau.symm hbu.symm H
  have e := raw_grid T (c v) (c u) rows cols
  refine raw_restrict (raw_neg e) (fun _ _ h => h) ?_
  intro i j _
  have self : recolor (recolor c (a,b) i j) (v,u) (c v) (c u) = recolor c (a,b) i j := by
    have h := recolor_self (recolor c (a,b) i j) (v,u)
    simpa only [recolor_else c (a,b) i j v hav.symm hbv.symm,
      recolor_else c (a,b) i j u hau.symm hbu.symm] using h
  simp only [T, Pi.neg_apply, residue, self]
  exact edge_sep (hx.old.mem _) hav hau hbv hbu H

end EPR
end
end

section
/- The three-point relation and its extension from the central grades. -/

/- Three-point consistency. All arguments here work over an arbitrary
   characteristic-zero field once the listed identities of the cubic hold. -/
noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} [Field K]

def infSim (A : U → U → K) (d : K) : Prop :=
  ∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k + A k t * C i j t)) = d * C i j k

structure CubicFacts (K : Type) [Field K] : Prop where
  hh : ∀ (x : V K) (i : U), 3 * h (h x) i = 4 * N x * x i
  tr : ∀ (A : U → U → K) (d : K), infSim A d → (∑ i, A i i) = 9 * d
  stab : ∀ (A : U → U → K) (d : K), infSim A d ↔
    ∀ x : V K, 3 * (∑ i, ∑ j, x i * A i j * h x j) = d * N x

theorem infSim.scale {A : U → U → K} {d : K} (ha : infSim A d) (t : K) :
    infSim (fun i j => t * A i j) (t * d) := by
  intro i j k
  rw [mul_assoc, ← ha i j k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [CharZero K]

theorem CubicFacts.hh_div (F : CubicFacts K) (x : V K) (i : U) :
    h (h x) i = (4 / 3 * N x) * x i := by
  linear_combination F.hh x i / 3

theorem CubicFacts.N_h (F : CubicFacts K) (x : V K) : N (h x) = (4 / 3 * N x) * N x := by
  conv_lhs => unfold N
  conv_rhs => rhs; unfold N
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.hh_div]
  ring

theorem stab_transpose (F : CubicFacts K) (A : U → U → K) (d : K) (ha : infSim A d) :
    infSim (fun i j => A j i) d := by
  have H (x : V K) :
      3 * (∑ i, ∑ j, h x i * A j i * h (h x) j) = d * N (h x) := by
    rw [F.N_h x, Finset.sum_comm]
    calc
      _ = (4 / 3 * N x) * (3 * (∑ i, ∑ j, x i * A i j * h x j)) := by
        simp only [Finset.mul_sum, F.hh_div]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [(F.stab A d).mp ha x]; ring
  apply (F.stab _ d).mpr
  let f (x : V K) := 3 * (∑ i, ∑ j, x i * A j i * h x j) - d * N x
  have hp : ∃ P : MvPolynomial U K, ∀ x, MvPolynomial.eval x P = f x := by
    refine ⟨3 * (∑ i, ∑ j, MvPolynomial.X i * MvPolynomial.C (A j i) * h_poly j) -
      MvPolynomial.C d * N_poly, ?_⟩
    intro x
    simp only [f, map_sub, map_mul, map_sum, map_ofNat, MvPolynomial.eval_X,
      MvPolynomial.eval_C, eval_h_poly, eval_N_poly]
  have hz (x : V K) : N x ^ 3 * f x = 0 := by
    have he : h (h x) = (4 / 3 * N x) • x := funext (F.hh_div x)
    have hzero := H (h x)
    rw [he, N_smul] at hzero
    have scale : (∑ i, ∑ j, ((4 / 3 * N x) • x) i * A j i * h ((4 / 3 * N x) • x) j) =
        (4 / 3 * N x) ^ 3 * (∑ i, ∑ j, x i * A j i * h x j) := by
      simp only [h_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [scale] at hzero
    dsimp only [f]
    linear_combination 27 * hzero / 64
  intro x
  exact sub_eq_zero.mp (N_pow_cancel 3 hp hz x)


omit [CharZero K] in
/-- The xxx Jacobi identities are precisely the infinitesimal stabilizer
    equations. The trace assertion is needed when two distinguished ends meet. -/
theorem triple_same (R : U → U → K)
    (J : ∀ i j k, b (R k) i j + b (R i) j k + b (R j) k i = 0) : infSim R 0 := by
  intro i j k
  rw [zero_mul, ← J i j k]
  simp only [b, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [C₁₂ i t k, C₂₃ t i k, C₂₃ i j t, C₁₂ i t j]
  ring

omit [CharZero K] in
/-- Multiply xxy Jacobi by xᵢ xⱼ and sum the two equal mixed terms. -/
theorem triple_row (q : V K) (D : U → U → K)
    (J : ∀ i j, b q i j + D i j + D j i = 0) (x : V K) :
    (∑ t, q t * h x t) + 2 * (∑ i, ∑ j, x i * D i j * x j) = 0 := by
  have swapped : (∑ i, ∑ j, D j i * x i * x j) =
      ∑ i, ∑ j, x i * D i j * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← b_contract, two_mul, ← swapped]
  conv_lhs => rhs; lhs; rw [swapped]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  linear_combination x i * x j * J i j

theorem triple_contract (F : CubicFacts K) (Q : U → U → K)
    (A : U → U → U → K) (d : V K) (ha : ∀ i, infSim (A i) (d i))
    (J : ∀ i j k, b (Q k) i j + A i k j + A j k i = 0) (x : V K) :
    (∑ k, ∑ t, Q k t * h x k * h x t) * 3 + 2 * N x * (∑ i, d i * x i) = 0 := by
  have E (i : U) : 3 * (∑ k, ∑ j, x i * A i k j * x j * h x k) = d i * N x * x i := by
    have H := (F.stab _ _).mp (stab_transpose F (A i) (d i) (ha i)) x
    rw [← H, Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have J' (k : U) : (∑ t, Q k t * h x k * h x t) * 3 +
      (∑ i, 2 * (3 * ∑ j, x i * A i k j * x j * h x k)) = 0 := by
    have H := triple_row (Q k) (fun i j => A i k j) (fun i j => J i j k) x
    calc
      _ = ((∑ t, Q k t * h x t) +
          2 * (∑ i, ∑ j, x i * A i k j * x j)) * (3 * h x k) := by
        rw [add_mul]
        congr 1
        · simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        · simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [H, zero_mul]
  have H := Finset.sum_eq_zero (s := Finset.univ) (fun k _ => J' k)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm
    (f := fun k i => 2 * (3 * ∑ j, x i * A i k j * x j * h x k))] at H
  rw [← H]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Finset.mul_sum, E]
  ring

/-- The xxy equations force both the symmetric yy row and its coefficient.
    No division by a coordinate or by a possibly vanishing norm is involved. -/
theorem triple_mixed (F : CubicFacts K) (Q : U → U → K)
    (A : U → U → U → K) (d : V K) (ha : ∀ i, infSim (A i) (d i))
    (J : ∀ i j k, b (Q k) i j + A i k j + A j k i = 0) :
    ∀ i j, Q i j + Q j i = -b d i j := by
  let R (i j : U) := Q i j + Q j i + b d i j
  have comm (i j : U) : R i j = R j i := by
    unfold R
    rw [add_comm (Q i j), b_comm d i j]
  have zero (x : V K) : (∑ i, ∑ j, R i j * h x i * h x j) = 0 := by
    have symm : (∑ i, ∑ j, Q j i * h x i * h x j) = ∑ i, ∑ j, Q i j * h x i * h x j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have bsum : (∑ i, d i * h (h x) i) = (4 / 3 * N x) * ∑ i, d i * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [F.hh_div]; ring
    simp only [R, add_mul, Finset.sum_add_distrib, symm, b_contract, bsum]
    linear_combination 2 * triple_contract F Q A d ha J x / 3
  intro i j
  exact eq_neg_of_add_eq_zero_left (quad_h_injective F.hh R comm zero i j)

end EPR
end

/- A normalized row records a pair residue with the third colour fixed.
   The first quadratic block is divided by 10 so both diagonal blocks use b. -/
noncomputable section
open scoped Classical
namespace EPR

structure TriRow (K : Type) [Field K] where
  L : V K
  R : V K
  A : U → U → K
  d : K
  sim : infSim A d

namespace TriRow

variable {K : Type} [Field K]

def e (p : TriRow K) : M K := pack p.R ((10 : K) • p.L) p.A

theorem e_raw (p : TriRow K) : raw (fun _ _ => True) p.e :=
  ⟨p.R, (10 : K) • p.L, p.A, p.d, p.sim, fun _ _ _ => rfl⟩

theorem smul_b (a : K) (v : V K) (i j : U) : b (a • v) i j = a * b v i j := by
  simp only [b, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem e_comm (p : TriRow K) (a b' : W) : p.e a b' = p.e b' a := by
  by_cases he : g a = g b'
  · unfold e pack
    rw [ite_eq_left (le_of_eq he), ite_eq_left (le_of_eq he.symm)]
    unfold B
    simp only [he, b_comm ((10 : K) • p.L) (idx a) (idx b'), b_comm p.R (idx a) (idx b')]
    rcases lt_or_eq_of_le (g_le b') with hlt | h3
    · interval_cases g b' <;> simp
    · simp [h3]
  · rcases lt_or_gt_of_ne he with h | h
    · exact (ite_eq_left h.le).trans (ite_eq_right (not_le.mpr h)).symm
    · exact (ite_eq_right (not_le.mpr h)).trans (ite_eq_left h.le).symm

variable [CharZero K]

theorem of_raw {D : M K} (hr : raw (fun a b => mid a ∧ mid b) D) :
    ∃ p : TriRow K, ∀ a b, mid a → mid b → p.e a b = D a b := by
  obtain ⟨v, l, A, d, hA, hm⟩ := hr
  refine ⟨⟨(10 : K)⁻¹ • l, v, A, d, hA⟩, ?_⟩
  intro a b ha hb
  change pack v ((10 : K) • ((10 : K)⁻¹ • l)) A a b = D a b
  rw [show (10 : K) • ((10 : K)⁻¹ • l) = l by
    rw [smul_inv_smul₀ (by norm_num : (10 : K) ≠ 0)]]
  exact (hm a b ⟨ha, hb⟩).symm

theorem e11 (p : TriRow K) (i j : U) : p.e (w₁ i) (w₁ j) = b p.L i j := by
  rw [e, pack_11, smul_b]
  ring

theorem e02 (p : TriRow K) (i : U) : p.e 0 (w₂ i) = -2 * p.L i := by
  rw [raw_02 p.e_raw, e11, b_rec]

theorem e03 (F : CubicFacts K) (p : TriRow K) : p.e 0 55 = -3 * p.d := by
  rw [e, pack_03, F.tr _ _ p.sim]
  ring

omit [CharZero K] in
theorem e22 (p : TriRow K) (i j : U) : p.e (w₂ i) (w₂ j) = b p.R i j := by
  rw [e, pack_22]

omit [CharZero K] in
theorem e12 (p : TriRow K) (i j : U) : p.e (w₁ i) (w₂ j) = p.A j i := by
  rw [e, pack_12]

omit [CharZero K] in
theorem e21 (p : TriRow K) (i j : U) : p.e (w₂ i) (w₁ j) = p.A i j := by
  rw [e_comm, e12]

omit [CharZero K] in
theorem e13 (p : TriRow K) (i : U) : p.e (w₁ i) 55 = -3 * p.R i / 2 := by
  rw [e, pack_13]

omit [CharZero K] in
theorem e00 (p : TriRow K) : p.e 0 0 = 0 := by norm_num [e, pack, B]

omit [CharZero K] in
theorem e01 (p : TriRow K) (i : U) : p.e 0 (w₁ i) = 0 := by norm_num [e, pack, B]

omit [CharZero K] in
theorem e23 (p : TriRow K) (i : U) : p.e (w₂ i) 55 = 0 := by norm_num [e, pack, B]

omit [CharZero K] in
theorem e33 (p : TriRow K) : p.e 55 55 = 0 := by norm_num [e, pack, B]


omit [CharZero K] in
theorem e10 (p : TriRow K) (i : U) : p.e (w₁ i) 0 = 0 := by rw [e_comm, e01]

theorem e20 (p : TriRow K) (i : U) : p.e (w₂ i) 0 = -2 * p.L i := by rw [e_comm, e02]

theorem e30 (F : CubicFacts K) (p : TriRow K) : p.e 55 0 = -3 * p.d := by rw [e_comm, e03 F]

omit [CharZero K] in
theorem e31 (p : TriRow K) (i : U) : p.e 55 (w₁ i) = -3 * p.R i / 2 := by rw [e_comm, e13]

omit [CharZero K] in
theorem e32 (p : TriRow K) (i : U) : p.e 55 (w₂ i) = 0 := by rw [e_comm, e23]

def cyc (p : W → TriRow K) (a b c : W) : Prop :=
  (p c).e a b + (p a).e b c + (p b).e c a = 0

def central (p : W → TriRow K) : Prop :=
  ∀ a b c : W, mid a → mid b → mid c → cyc p a b c

variable {p : W → TriRow K}

theorem central.left_stab (hp : central p) :
    infSim (fun i => (p (w₁ i)).L) 0 := by
  apply triple_same
  intro i j k
  simpa only [cyc, e11] using hp _ _ _ (mid_w₁ i) (mid_w₁ j) (mid_w₁ k)

omit [CharZero K] in
theorem central.right_stab (hp : central p) :
    infSim (fun i => (p (w₂ i)).R) 0 := by
  apply triple_same
  intro i j k
  simpa only [cyc, e22] using hp _ _ _ (mid_w₂ i) (mid_w₂ j) (mid_w₂ k)

theorem central.xxy (hp : central p) (F : CubicFacts K) :
    ∀ i j, (p (w₂ i)).L j + (p (w₂ j)).L i = -b (fun s => (p (w₁ s)).d) i j := by
  apply triple_mixed F (fun i => (p (w₂ i)).L) (fun i => (p (w₁ i)).A)
    (fun i => (p (w₁ i)).d) (fun i => (p (w₁ i)).sim)
  intro i j k
  simpa only [cyc, e11, e12, e21] using hp _ _ _ (mid_w₁ i) (mid_w₁ j) (mid_w₂ k)

theorem central.yyx (hp : central p) (F : CubicFacts K) :
    ∀ i j, (p (w₁ i)).R j + (p (w₁ j)).R i = -b (fun s => (p (w₂ s)).d) i j := by
  apply triple_mixed F (fun i => (p (w₁ i)).R) (fun i k j => (p (w₂ i)).A j k)
    (fun i => (p (w₂ i)).d) (fun i => stab_transpose F _ _ (p (w₂ i)).sim)
  intro i j k
  simpa only [cyc, e22, e12, e21] using hp _ _ _ (mid_w₂ i) (mid_w₂ j) (mid_w₁ k)

/-- Complete the two extreme rows. Products 2 · 3/2 and 9 / 3 must agree. -/
def left (hp : central p) (F : CubicFacts K) : TriRow K where
  L := 0
  R := (-2 : K) • (fun i => (p (w₁ i)).d)
  A := fun i j => 2 * (p (w₁ j)).L i
  d := 0
  sim := by simpa only [mul_zero] using (stab_transpose F _ _ hp.left_stab).scale 2

def right (hp : central p) : TriRow K where
  L := (-3 / 2 : K) • (fun i => (p (w₂ i)).d)
  R := 0
  A := fun i j => 3 / 2 * (p (w₂ i)).R j
  d := 0
  sim := by simpa only [mul_zero] using hp.right_stab.scale (3 / 2)

def completed (hp : central p) (F : CubicFacts K) (a : W) : TriRow K :=
  if a = 0 then left hp F else if a = 55 then right hp else p a

theorem completed_mid (hp : central p) (F : CubicFacts K) {a : W} (ha : mid a) :
    completed hp F a = p a := by
  have hn : a ≠ 0 := fun h => not_mid_zero (h ▸ ha)
  have hl : a ≠ 55 := fun h => not_mid_last (h ▸ ha)
  rw [completed, ite_eq_right hn, ite_eq_right hl]

theorem completed_zero (hp : central p) (F : CubicFacts K) :
    completed hp F 0 = left hp F := by rw [completed, ite_eq_left rfl]

theorem completed_last (hp : central p) (F : CubicFacts K) :
    completed hp F 55 = right hp := by
  rw [completed, ite_eq_right (by decide : (55 : W) ≠ 0), ite_eq_left rfl]

end TriRow
end EPR
end

/- The local extension on all 56 colours. The scalar in the mixed xxy
   identity is also the scalar that forces consistency with two endpoints. -/
noncomputable section
open scoped Classical
namespace EPR
namespace TriRow

variable {K : Type} [Field K] [CharZero K] {p : W → TriRow K}

theorem completed_one (hp : central p) (F : CubicFacts K) (i : U) :
    completed hp F (w₁ i) = p (w₁ i) := completed_mid hp F (mid_w₁ i)

theorem completed_two (hp : central p) (F : CubicFacts K) (i : U) :
    completed hp F (w₂ i) = p (w₂ i) := completed_mid hp F (mid_w₂ i)

omit [CharZero K] in
theorem b_zero_row (i j : U) : b (0 : V K) i j = 0 := by simp [b]

theorem cyc_zero (hp : central p) (F : CubicFacts K) (a b' : W) :
    cyc (completed hp F) 0 a b' := by
  rcases W_cases a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
    rcases W_cases b' with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
    simp [cyc, completed_zero, completed_one, completed_two, completed_last, left, right,
      e00, e01, e02, e03 F, e10, e11, e12, e13, e20, e21, e22, e23, e30 F, e31, e32, e33,
      b_zero_row, smul_b, -neg_smul] <;> ring_nf
  linear_combination -2 * hp.xxy F i j

theorem cyc_last (hp : central p) (F : CubicFacts K) (a b' : W) :
    cyc (completed hp F) 55 a b' := by
  rcases W_cases a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
    rcases W_cases b' with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
    simp [cyc, completed_zero, completed_one, completed_two, completed_last, left, right,
      e00, e01, e02, e03 F, e10, e11, e12, e13, e20, e21, e22, e23, e30 F, e31, e32, e33,
      b_zero_row, smul_b, -neg_smul] <;> ring_nf
  linear_combination -3 * hp.yyx F i j / 2

omit [CharZero K] in
theorem cyc.rotate {a b c : W} (h : cyc p a b c) : cyc p b c a := by
  unfold cyc at h ⊢
  linear_combination h

theorem cases_three (a : W) : a = 0 ∨ a = 55 ∨ mid a := by
  rcases W_cases a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;> simp

theorem completed_cyc (hp : central p) (F : CubicFacts K) (a b c : W) :
    cyc (completed hp F) a b c := by
  rcases cases_three a with rfl | rfl | ha
  · exact cyc_zero hp F _ _
  · exact cyc_last hp F _ _
  rcases cases_three b with rfl | rfl | hb
  · exact (cyc_zero hp F c a).rotate.rotate
  · exact (cyc_last hp F c a).rotate.rotate
  rcases cases_three c with rfl | rfl | hc
  · exact (cyc_zero hp F a b).rotate
  · exact (cyc_last hp F a b).rotate
  unfold cyc
  rw [completed_mid hp F ha, completed_mid hp F hb, completed_mid hp F hc]
  exact hp _ _ _ ha hb hc

end TriRow

variable {K : Type} [Field K] [CharZero K]

/-- Any central three-point residue extends to full pair residues satisfying
    the three-term relation, with the original 54-colour restriction fixed. -/
theorem extend_triangle (F : CubicFacts K) (T : W → W → W → K)
    (_hs : ∀ i j k, mid i → mid j → mid k → T i j k = T j i k)
    (hj : ∀ i j k, mid i → mid j → mid k → T i j k + T j k i + T k i j = 0)
    (hr : ∀ k, mid k → raw (fun i j => mid i ∧ mid j) (fun i j => T i j k)) :
    ∃ S : W → W → W → K,
      (∀ i j k, mid i → mid j → mid k → S i j k = T i j k) ∧
      (∀ i j k, S i j k = S j i k) ∧
      (∀ i j k, S i j k + S j k i + S k i j = 0) ∧
      ∀ k, raw (fun _ _ => True) (fun i j => S i j k) := by
  have hrow (k : W) : ∃ q : TriRow K, ∀ i j, mid i → mid j → mid k → q.e i j = T i j k := by
    by_cases hk : mid k
    · obtain ⟨q, hq⟩ := TriRow.of_raw (hr k hk)
      exact ⟨q, fun i j hi hj _ => hq i j hi hj⟩
    · obtain ⟨q, _⟩ := TriRow.of_raw (hr _ (mid_w₁ 0))
      exact ⟨q, fun _ _ _ _ h => (hk h).elim⟩
  choose p hp using hrow
  have hc : TriRow.central p := by
    intro i j k hi hj' hk
    unfold TriRow.cyc
    rw [hp _ _ _ hi hj' hk, hp _ _ _ hj' hk hi, hp _ _ _ hk hi hj']
    exact hj i j k hi hj' hk
  refine ⟨fun a b c => (TriRow.completed hc F c).e a b, ?_, ?_, ?_, ?_⟩
  · intro i j k hi hj' hk
    change (TriRow.completed hc F k).e i j = T i j k
    rw [TriRow.completed_mid hc F hk]
    exact hp k i j hi hj' hk
  · exact fun _ _ _ => TriRow.e_comm _ _ _
  · exact TriRow.completed_cyc hc F
  · exact fun _ => TriRow.e_raw _

end EPR
end

/- A frame fixes the three sites, the colours outside them, and the common
   tail of the contraction word. The surviving vertex is always a. -/
noncomputable section
open scoped Classical
namespace EPR
open EdgeOps

variable {K : Type} [Field K] {r m : ℕ}

theorem edgeOn_dead_swap {S : Finset (I r)} {f : Words r → K}
    (hf : f ∈ edgeOn S m) {x y : I r} (hx : x ∉ S) (hy : y ∉ S) (H : Words r) :
    f (H.map (Prod.map (Equiv.swap x y) (Equiv.swap x y))) = f H := by
  unfold edgeOn at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w, _, hs, rfl⟩ := hg
    have fix (i : I r) (hi : i ∈ S) : Equiv.swap x y i = i := by
      have ha : i ≠ x := fun he => hx (he ▸ hi)
      have hb : i ≠ y := fun he => hy (he ▸ hi)
      simp [Equiv.swap_apply_def, ha, hb]
    have hw : w.map (Prod.map (Equiv.swap x y) (Equiv.swap x y)) = w := by
      have heq : w.map (Prod.map (Equiv.swap x y) (Equiv.swap x y)) = w.map id := by
        apply List.map_congr_left
        rintro ⟨i,j⟩ h
        obtain ⟨hi, hj⟩ := hs _ h
        exact Prod.ext (fix i hi) (fix j hj)
      simpa using heq
    have h := congrFun (eval_perm (K := K) (Equiv.swap x y) H) w
    rw [Function.comp_apply, hw] at h
    exact h
  | zero => rfl
  | add f g _ _ ihf ihg => simp only [Pi.add_apply, ihf, ihg]
  | smul a f _ ih => simp only [Pi.smul_apply, ih]

structure TriFrame (r : ℕ) where
  c : I r → W
  a : I r
  b : I r
  u : I r
  H : List (G r)
  hab : a ≠ b
  hau : a ≠ u
  hbu : b ≠ u

namespace TriFrame

variable (s : TriFrame r)

def paint (i j k : W) : I r → W := recolor (Function.update s.c s.u k) (s.a, s.b) i j

@[simp] theorem at_a (i j k : W) : s.paint i j k s.a = i := by
  simp [paint, recolor, s.hab]

@[simp] theorem at_b (i j k : W) : s.paint i j k s.b = j := by simp [paint, recolor]

@[simp] theorem at_u (i j k : W) : s.paint i j k s.u = k := by
  simp [paint, recolor, s.hau.symm, s.hbu.symm]

theorem away (i j k : W) {v : I r} (ha : v ≠ s.a) (hb : v ≠ s.b) (hu : v ≠ s.u) :
    s.paint i j k v = s.c v := by simp [paint, recolor, ha, hb, hu]

theorem paint_self : s.paint (s.c s.a) (s.c s.b) (s.c s.u) = s.c := by
  simp [paint, recolor]

theorem paint_ab (i j k x y : W) :
    recolor (s.paint i j k) (s.a, s.b) x y = s.paint x y k := by
  funext t
  by_cases ha : t = s.a
  · subst t; simp [recolor, s.hab]
  by_cases hb : t = s.b
  · subst t; simp [recolor]
  simp [paint, recolor, ha, hb]

theorem paint_au (i j k x y : W) :
    recolor (s.paint i j k) (s.a, s.u) x y = s.paint x j y := by
  funext t
  by_cases ha : t = s.a
  · subst t; simp [recolor, s.hau]
  by_cases hu : t = s.u
  · subst t; simp [recolor]
  by_cases hb : t = s.b
  · subst t; simp [recolor, ha, hu]
  simp [paint, recolor, ha, hb, hu]

theorem paint_bu (i j k x y : W) :
    recolor (s.paint i j k) (s.b, s.u) x y = s.paint i x y := by
  funext t
  by_cases hb : t = s.b
  · subst t; simp [recolor, s.hbu]
  by_cases hu : t = s.u
  · subst t; simp [recolor]
  by_cases ha : t = s.a
  · subst t; simp [recolor, hb, hu]
  simp [paint, recolor, ha, hb, hu]

theorem perm_ab (i j k : W) :
    s.paint i j k ∘ (Equiv.swap s.a s.b).symm = s.paint j i k := by
  funext t
  by_cases ha : t = s.a
  · subst t; simp
  by_cases hb : t = s.b
  · subst t; simp
  simp [paint, recolor, Equiv.swap_apply_def, ha, hb]

theorem perm_bu (i j k : W) :
    s.paint i j k ∘ (Equiv.swap s.b s.u).symm = s.paint i k j := by
  funext t
  by_cases hb : t = s.b
  · subst t; simp
  by_cases hu : t = s.u
  · subst t; simp
  by_cases ha : t = s.a
  · subst t; simp [Equiv.swap_apply_def, s.hab, s.hau]
  simp [paint, recolor, Equiv.swap_apply_def, ha, hb, hu]

def first (X : Y K r) (i j k : W) : K :=
  X (s.paint i j k) ((s.a,s.b)::(s.a,s.u)::s.H)
def second (X : Y K r) (i j k : W) : K :=
  X (s.paint i j k) ((s.a,s.u)::(s.a,s.b)::s.H)
def third (X : Y K r) (i j k : W) : K :=
  X (s.paint i j k) ((s.b,s.u)::(s.a,s.b)::s.H)

theorem sum_zero {X : Y K r} (he : ∀ c, X c ∈ edge (r-1)) (i j k : W) :
    s.first X i j k + s.second X i j k + s.third X i j k = 0 := by
  unfold first second third
  rw [edge_fork (he _) s.hab s.hau s.hbu]
  ring

end TriFrame
end EPR
end

/- Identities for the three possible first contractions in a fixed frame.
   The swap of b with u only changes two labels already eliminated in the tail. -/
noncomputable section
open scoped Classical
namespace EPR.TriFrame

variable {K : Type} [Field K] {r m : ℕ} {X : Y K r} (s : TriFrame r)

theorem low_au (hc : cost s.c = m + 1) (hu : ¬mid (s.c s.u)) {i k : W}
    (hi : mid i) (hk : mid k) : cost (s.paint i (s.c s.b) k) ≤ m := by
  have h' := s.paint_au (s.c s.a) (s.c s.b) (s.c s.u) i k
  rw [s.paint_self] at h'
  have h := cost_recolor_lt s.c (s.a,s.u) hi hk (fun hh => hu hh.2)
  rw [h', hc] at h
  exact Nat.le_of_lt_succ h

theorem low_bu (hc : cost s.c = m + 1) (hu : ¬mid (s.c s.u)) {j k : W}
    (hj : mid j) (hk : mid k) : cost (s.paint (s.c s.a) j k) ≤ m := by
  have h' := s.paint_bu (s.c s.a) (s.c s.b) (s.c s.u) j k
  rw [s.paint_self] at h'
  have h := cost_recolor_lt s.c (s.b,s.u) hj hk (fun hh => hu hh.2)
  rw [h', hc] at h
  exact Nat.le_of_lt_succ h

theorem low (hc : cost s.c = m + 1) (hu : ¬mid (s.c s.u)) {i j k : W}
    (hi : mid i) (hj : mid j) (hk : mid k) : cost (s.paint i j k) ≤ m := by
  have h := cost_recolor_le (s.paint i (s.c s.b) k) (s.a,s.b) hi hj
  rw [s.paint_ab] at h
  exact h.trans (s.low_au hc hu hi hk)

theorem high_star (hx : Stage m X) (hc : cost s.c = m + 1)
    (hs : ∀ c', (∀ a, mid (c' a) ↔ mid (s.c a)) → GoodAt X c' s.u)
    {i j : W} (hi : mid i) (hj : mid j) : GoodAt X (s.paint i j (s.c s.u)) s.u := by
  by_cases hp : mid (s.c s.a) ∧ mid (s.c s.b)
  · apply hs
    intro t
    by_cases ha : t = s.a
    · subst t; simp [hi, hp.1]
    by_cases hb : t = s.b
    · subst t; simp [hj, hp.2]
    simp [paint, recolor, ha, hb]
  · have h' := s.paint_ab (s.c s.a) (s.c s.b) (s.c s.u) i j
    rw [s.paint_self] at h'
    have h := cost_recolor_lt s.c (s.a,s.b) hi hj hp
    rw [h', hc] at h
    exact fun v hv => hx.pairs _ (Nat.le_of_lt_succ h) (v,s.u) hv

theorem swap_first (hx : Stage m X) {i j k : W} (hcost : cost (s.paint i j k) ≤ m) :
    s.first X i j k = s.first X j i k := by
  have h := hx.perm _ hcost (Equiv.swap s.a s.b) ((s.a,s.b)::(s.a,s.u)::s.H)
  rw [s.perm_ab, List.map_cons] at h
  change X _ ((Equiv.swap s.a s.b s.a, Equiv.swap s.a s.b s.b) :: _) = _ at h
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, edge_swap_first (hx.mem _)] at h
  exact h.symm

theorem second_first (hx : Stage m X) {i j k : W} (hcost : cost (s.paint i j k) ≤ m) :
    s.second X i j k = s.first X i k j := by
  have h := hx.perm _ hcost (Equiv.swap s.b s.u) ((s.a,s.u)::(s.a,s.b)::s.H)
  rw [s.perm_bu, List.map_cons, List.map_cons] at h
  let σ := Equiv.swap s.b s.u
  change X _ ((σ s.a, σ s.u)::(σ s.a, σ s.b)::s.H.map (Prod.map σ σ)) = _ at h
  have ha : σ s.a = s.a := by simp [σ, Equiv.swap_apply_def, s.hab, s.hau]
  have hb : σ s.b = s.u := Equiv.swap_apply_left _ _
  have hu : σ s.u = s.b := Equiv.swap_apply_right _ _
  rw [ha, hb, hu] at h
  have e : X (s.paint i k j) ∈ edgeOn Finset.univ (r-1) := by
    rw [edgeOn_univ]; exact hx.mem _
  have et := edgeOn_cons (edgeOn_cons e (s.a,s.b)) (s.a,s.u)
  have ht := edgeOn_dead_swap et (x := s.b) (y := s.u) (by simp) (by simp) s.H
  exact h.symm.trans ht

theorem third_second (hx : Stage m X) {i j k : W} (hcost : cost (s.paint i j k) ≤ m) :
    s.third X i j k = s.second X j i k := by
  have h := hx.perm _ hcost (Equiv.swap s.a s.b) ((s.b,s.u)::(s.a,s.b)::s.H)
  rw [s.perm_ab, List.map_cons, List.map_cons] at h
  let σ := Equiv.swap s.a s.b
  change X _ ((σ s.b, σ s.u)::(σ s.a, σ s.b)::s.H.map (Prod.map σ σ)) = _ at h
  have ha : σ s.a = s.b := Equiv.swap_apply_left _ _
  have hb : σ s.b = s.a := Equiv.swap_apply_right _ _
  have hu : σ s.u = s.u := by simp [σ, Equiv.swap_apply_def, s.hau.symm, s.hbu.symm]
  rw [ha, hb, hu] at h
  have e : X (s.paint j i k) ∈ edgeOn Finset.univ (r-1) := by
    rw [edgeOn_univ]; exact hx.mem _
  have et := edgeOn_cons e (s.a,s.u)
  exact h.symm.trans (edge_swap_first (edgeOn_le_edge _ _ et) s.a s.b s.H)

end EPR.TriFrame
end

/- At low cost the three branches arise from one middle-colour triangle.
   Its full extension will be compared to each of the actual branches. -/
noncomputable section
open scoped Classical
namespace EPR.TriFrame

variable {K : Type} [Field K] {r m : ℕ} {X : Y K r} (s : TriFrame r)

structure Model (X : Y K r) (S : W → W → W → K) : Prop where
  full : ∀ k, raw (fun _ _ => True) (fun i j => S i j k)
  sum : ∀ i j k, S i j k + S i k j + S j k i = 0
  one : ∀ i j k, mid i → mid j → mid k → S i j k = s.first X i j k
  two : ∀ i j k, mid i → mid j → mid k → S i k j = s.second X i j k
  three : ∀ i j k, mid i → mid j → mid k → S j k i = s.third X i j k

theorem middle_raw (hx : Stage m X) (hc : cost s.c = m + 1) (hu : ¬mid (s.c s.u))
    (k : W) (hk : mid k) :
    raw (fun i j => mid i ∧ mid j) (fun i j => s.first X i j k) := by
  have ht := s.low hc hu (mid_w₁ 0) (mid_w₁ 0) hk
  have hp := hx.pairs _ ht (s.a,s.b) s.hab ((s.a,s.u)::s.H)
  refine raw_restrict hp.mid_raw (fun _ _ h => h) ?_
  intro i j _
  simp only [first, residue, paint_ab]

variable [CharZero K]

theorem make_model (F : CubicFacts K) (hx : Stage m X)
    (hc : cost s.c = m + 1) (hu : ¬mid (s.c s.u)) :
    ∃ S : W → W → W → K, s.Model X S := by
  have hs (i j k : W) (hi : mid i) (hj : mid j) (hk : mid k) :
      s.first X i j k = s.first X j i k := s.swap_first hx (s.low hc hu hi hj hk)
  have hj (i j k : W) (hi : mid i) (hj : mid j) (hk : mid k) :
      s.first X i j k + s.first X j k i + s.first X k i j = 0 := by
    have ht := s.low hc hu hi hj hk
    have he := s.sum_zero hx.mem i j k
    rw [s.second_first hx ht, s.third_second hx ht,
      s.second_first hx (s.low hc hu hj hi hk), hs i k j hi hk hj] at he
    linear_combination he
  obtain ⟨S,hM,hSym,hJac,hR⟩ :=
    extend_triangle F (s.first X) hs hj (s.middle_raw hx hc hu)
  refine ⟨S,hR,?_,hM,?_,?_⟩
  · intro i j k
    rw [hSym i k j]
    linear_combination hJac i j k
  · intro i j k hi hj' hk
    rw [s.second_first hx (s.low hc hu hi hj' hk)]
    exact hM _ _ _ hi hk hj'
  · intro i j k hi hj' hk
    rw [s.third_second hx (s.low hc hu hi hj' hk), s.second_first hx (s.low hc hu hj' hi hk)]
    exact hM _ _ _ hj' hk hi

variable {s : TriFrame r} {S : W → W → W → K} {i j k : W}

theorem Model.first_step (M : s.Model X S)
    (h : Paired X (s.paint i j k) (s.a,s.b) ((s.a,s.u)::s.H)) (hk : mid k) :
    S i j k = s.first X i j k := by
  have ht := h.determined (M.full k) (by
    intro x y hx hy
    rw [residue, paint_ab]
    exact M.one x y k hx hy hk)
  simp only [at_a, at_b] at ht
  exact ht

theorem Model.second_step (M : s.Model X S)
    (h : Paired X (s.paint i j k) (s.a,s.u) ((s.a,s.b)::s.H))
    (hM : ∀ x y, mid x → mid y → S x y j = s.second X x j y) :
    S i k j = s.second X i j k := by
  have ht := h.determined (M.full j) (by
    intro x y hx hy
    rw [residue, paint_au]
    exact hM x y hx hy)
  simp only [at_a, at_u] at ht
  exact ht

theorem Model.third_step (M : s.Model X S)
    (h : Paired X (s.paint i j k) (s.b,s.u) ((s.a,s.b)::s.H))
    (hM : ∀ x y, mid x → mid y → S x y i = s.third X i x y) :
    S j k i = s.third X i j k := by
  have ht := h.determined (M.full i) (by
    intro x y hx hy
    rw [residue, paint_bu]
    exact hM x y hx hy)
  simp only [at_b, at_u] at ht
  exact ht

end EPR.TriFrame
end

/- On a fork, first recover the sides with a central spectator. Their
   three-term relation gives the side with an arbitrary spectator. The
   prescribed star can then determine both of the incident branches. -/
noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} [Field K] [CharZero K] {r m : ℕ} {X : Y K r}

namespace TriFrame
variable {s : TriFrame r} {S : W → W → W → K}

theorem Model.au_center (M : s.Model X S) (hx : Stage m X)
    (hc : cost s.c = m+1) (hu : ¬mid (s.c s.u)) (j : W) (hj : mid j ∨ j = s.c s.b)
    (i k : W) (hi : mid i) (hk : mid k) : S i k j = s.second X i j k := by
  rcases hj with h | rfl
  · exact M.two i j k hi h hk
  have hp := hx.pairs _ (s.low_au hc hu hi hk)
  have h₁ := M.first_step (hp (s.a,s.b) s.hab ((s.a,s.u)::s.H)) hk
  have h₃ := M.third_step (hp (s.b,s.u) s.hbu ((s.a,s.b)::s.H))
    (fun x y hX hY => M.three i x y hi hX hY)
  linear_combination M.sum i (s.c s.b) k - s.sum_zero hx.mem i (s.c s.b) k - h₁ - h₃

theorem Model.bu_center (M : s.Model X S) (hx : Stage m X)
    (hc : cost s.c = m+1) (hu : ¬mid (s.c s.u)) (i : W) (hi : mid i ∨ i = s.c s.a)
    (j k : W) (hj : mid j) (hk : mid k) : S j k i = s.third X i j k := by
  rcases hi with h | rfl
  · exact M.three i j k h hj hk
  have hp := hx.pairs _ (s.low_bu hc hu hj hk)
  have h₁ := M.first_step (hp (s.a,s.b) s.hab ((s.a,s.u)::s.H)) hk
  have h₂ := M.second_step (hp (s.a,s.u) s.hau ((s.a,s.b)::s.H))
    (fun x y hX hY => M.two x j y hX hj hY)
  linear_combination M.sum (s.c s.a) j k - s.sum_zero hx.mem (s.c s.a) j k - h₁ - h₂

theorem Model.match_first (M : s.Model X S) (hx : Stage m X)
    (hc : cost s.c = m+1) (hu : ¬mid (s.c s.u)) {i j k : W}
    (hi : mid i ∨ i = s.c s.a) (hj : mid j ∨ j = s.c s.b)
    (hg : GoodAt X (s.paint i j k) s.u) : S i j k = s.first X i j k := by
  have h₂ := M.second_step (hg s.a s.hau _) (M.au_center hx hc hu j hj)
  have h₃ := M.third_step (hg s.b s.hbu _) (M.bu_center hx hc hu i hi)
  linear_combination M.sum i j k - s.sum_zero hx.mem i j k - h₂ - h₃

theorem fork_paired (s : TriFrame r) (F : CubicFacts K) (hx : Stage m X)
    (hc : cost s.c = m+1) (hu : ¬mid (s.c s.u))
    (hs : ∀ c', (∀ a, mid (c' a) ↔ mid (s.c a)) → GoodAt X c' s.u) :
    Paired X s.c (s.a,s.b) ((s.a,s.u)::s.H) := by
  obtain ⟨S, M⟩ := s.make_model F hx hc hu
  apply paired_iff.mpr
  refine ⟨_, M.full (s.c s.u), ?_, ?_⟩
  · intro i j hi hj
    have h := M.match_first hx hc hu (Or.inl hi) (Or.inl hj) (s.high_star hx hc hs hi hj)
    simpa only [first, paint, Function.update_eq_self, residue] using h
  · have hs' : GoodAt X (s.paint (s.c s.a) (s.c s.b) (s.c s.u)) s.u := by
      rw [s.paint_self]
      exact hs _ (fun _ => Iff.rfl)
    have h := M.match_first hx hc hu (Or.inr rfl) (Or.inr rfl) hs'
    rw [first, paint_self] at h
    exact h

end TriFrame

theorem next_fork (F : CubicFacts K) (hx : Next m X) (c : I r → W)
    (hc : cost c = m+1) (u : I r) (hu : ¬mid (c u))
    (hs : ∀ c', (∀ a, mid (c' a) ↔ mid (c a)) → GoodAt X c' u)
    {a b : I r} (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u) (H : List (G r)) :
    Paired X c (a,b) ((a,u)::H) :=
  TriFrame.fork_paired ⟨c,a,b,u,H,hab,hau,hbu⟩ F hx.old hc hu hs

end EPR
end
end

section
/- Construction by stages, initial data from one profile and the final isomorphism. -/

noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} [Field K] [CharZero K] {T : Type}

/-- The central entries of a family of full matrices determine the other entries
by linear operations, so any common submodule constraint extends to every entry. -/
theorem raw_family_mem (L : Submodule K (T → K)) (F : T → M K)
    (hr : ∀ t, raw (fun _ _ => True) (F t))
    (hm : ∀ a b, mid a → mid b → (fun t => F t a b) ∈ L) (x y : W) :
    (fun t => F t x y) ∈ L := by
  choose v l A δ hδ he using fun t => raw_iff_pack.mp (hr t)
  have hv (a : U) : (fun t => v t a) ∈ L := by
    have h := hm (w₂ (recL a)) (w₂ (recR a)) (mid_w₂ _) (mid_w₂ _)
    simp only [he,pack_22,b_rec] at h
    exact h
  have hl (a : U) : (fun t => l t a) ∈ L := by
    have h := hm (w₁ (recL a)) (w₁ (recR a)) (mid_w₁ _) (mid_w₁ _)
    simp only [he,pack_11,b_rec] at h
    have hh : (fun t => l t a) = (10 : K) • (fun t => l t a / 10) := by
      funext t
      simp only [Pi.smul_apply,smul_eq_mul]
      field_simp
    rw [hh]
    exact L.smul_mem _ h
  have hA (a b : U) : (fun t => A t a b) ∈ L := by
    have h := hm (w₁ b) (w₂ a) (mid_w₁ _) (mid_w₂ _)
    simp only [he,pack_12] at h
    exact h
  have hdiv (f : T → K) (hf : f ∈ L) (q : K) : (fun t => f t / q) ∈ L := by
    have hh : (fun t => f t / q) = q⁻¹ • f := by
      funext t
      simp [div_eq_mul_inv,mul_comm]
    rw [hh]
    exact L.smul_mem _ hf
  have hsum (z : U → T → K) (hz : ∀ a, z a ∈ L) : (fun t => ∑ a, z a t) ∈ L := by
    have hh : (fun t => ∑ a, z a t) = ∑ a, z a := by funext t; rw [Finset.sum_apply]
    rw [hh]
    exact L.sum_mem (fun a _ => hz a)
  have hb (z : T → V K) (hz : ∀ a, (fun t => z t a) ∈ L) (a b' : U) :
      (fun t => b (z t) a b') ∈ L := by
    refine hsum (fun i t => z t i * C i a b') ?_
    intro i
    have hh : (fun t => z t i * C i a b') = (C i a b' : K) • (fun t => z t i) := by
      funext t
      exact mul_comm _ _
    rw [hh]
    exact L.smul_mem _ (hz i)
  have hB (a b' : W) : (fun t => B (v t) (l t) (A t) a b') ∈ L := by
    unfold B
    dsimp only
    split_ifs
    · exact hdiv _ (L.neg_mem (hl _)) _
    · exact hdiv _ (L.neg_mem (hsum (fun i t => A t i i) (fun i => hA i i))) _
    · exact hdiv _ (hb l hl _ _) _
    · exact hA _ _
    · exact hdiv _ (L.smul_mem (-3 : K) (hv _)) _
    · exact hb v hv _ _
    · exact L.zero_mem
  simp only [he,pack]
  split_ifs
  · exact hB _ _
  · exact hB _ _

end EPR
end

noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} [Field K] {r m : ℕ} {X : Y K r}

theorem edge_recolor_perm (c : I r → W) (p : G r) (σ : Equiv.Perm (I r)) (i j : W) :
    recolor c p i j ∘ σ.symm =
      recolor (c ∘ σ.symm) (Prod.map σ σ p) i j := by
  funext a
  simp [recolor,Function.update_apply,Equiv.symm_apply_eq]

theorem edge_recolor_twice (c : I r → W) (p : G r) (u v i j : W) :
    recolor (recolor c p u v) p i j = recolor c p i j := by
  funext a
  simp only [recolor,Function.update_apply]
  split_ifs <;> rfl

theorem edge_perm_pairs [CharZero K] (hx : Stage m X) (c : I r → W) (hc : cost c ≤ m+1)
    (p : G r) (hu : ¬ mid (c p.1)) (σ : Equiv.Perm (I r)) (H : List (G r))
    (he : Paired X c p H)
    (he' : Paired X (c ∘ σ.symm) (Prod.map σ σ p) (H.map (Prod.map σ σ))) :
    X (c ∘ σ.symm) ((p :: H).map (Prod.map σ σ)) = X c (p :: H) := by
  obtain ⟨F,hF,hm,hc'⟩ := paired_iff.mp he
  have hf (i j : W) (hi : mid i) (hj : mid j) :
      F i j = residue X (c ∘ σ.symm) (Prod.map σ σ p) (H.map (Prod.map σ σ)) i j := by
    have ht := cost_recolor_lt c p hi hj (fun h => hu h.1)
    have eq := hx.perm _ (show cost (recolor c p i j) ≤ m by omega) σ (p::H)
    rw [edge_recolor_perm,List.map_cons] at eq
    exact (hm i j hi hj).trans eq.symm
  have eq := he'.determined hF hf
  simp only [Prod.map_fst,Prod.map_snd,Function.comp_apply,Equiv.symm_apply_apply] at eq
  rw [List.map_cons]
  exact eq.symm.trans hc'

theorem stage_upgrade [CharZero K] (hr : 2 ≤ r) (hx : Next m X)
    (hp : ∀ c, cost c ≤ m+1 → ∀ p : G r, p.1 ≠ p.2 → ∀ H, Paired X c p H) :
    Stage (m+1) X := by
  refine ⟨hx.old.mem,?_,hp⟩
  intro c hc σ
  by_cases h : cost c ≤ m
  · exact hx.old.perm c h σ
  obtain ⟨u,hu,_⟩ := hx.stars c (by omega)
  have hσ : cost (c ∘ σ.symm) ≤ m+1 := by rw [cost_perm]; exact hc
  have hg := edge_perm (hx.old.mem (c ∘ σ.symm)) σ
  have eq : (fun H => X (c ∘ σ.symm) (H.map (Prod.map σ σ))) = X c := by
    apply sub_eq_zero.mp
    refine edge_first_zero hr (Submodule.sub_mem _ hg (hx.old.mem c)) u ?_
    intro v hv H
    apply sub_eq_zero.mpr
    exact edge_perm_pairs hx.old c hc (u,v) hu σ H (hp c hc _ hv.symm H)
      (hp _ hσ _ (σ.injective.ne hv.symm) _)
  exact congrFun eq

end EPR
end

noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} [Field K] {r m : ℕ} {X : Y K r}

/-- The position used for extension depends only on which positions are central. -/
def edgePivot (hr : 2 ≤ r) (s : I r → Prop) : I r :=
  if h : ∃ u, ¬ s u then Classical.choose h else ⟨0,by omega⟩

theorem edgePivot_spec (hr : 2 ≤ r) (c : I r → W) (hc : cost c = m+1) :
    ¬ mid (c (edgePivot hr (fun u => mid (c u)))) := by
  have h : ∃ u, ¬ mid (c u) := by
    by_contra! hn
    have hh := (cost_zero_iff c).mpr hn
    omega
  unfold edgePivot
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem stage_mid_data (hx : Stage m X) (c : I r → W) (hc : cost c = m+1)
    (p : G r) (hp : p.1 ≠ p.2) (hu : ¬ mid (c p.2)) (H : List (G r)) :
    ∃ F : M K, raw (fun _ _ => True) F ∧
      (∀ i j, mid i → mid j → F i j = residue X c p H i j) := by
  have hlt := cost_recolor_lt c p (mid_w₁ 0) (mid_w₁ 0) (fun h => hu h.2)
  have he := hx.pairs (recolor c p (w₁ 0) (w₁ 0)) (by omega) p hp H
  obtain ⟨F,hF,hm,_⟩ := paired_iff.mp he
  refine ⟨F,hF,?_⟩
  intro i j hi hj
  simpa only [residue,edge_recolor_twice] using hm i j hi hj

def edgePairData (X : Y K r) (c : I r → W) (p : G r) (H : List (G r)) (z : K) : Prop :=
  ∃ F : M K, raw (fun _ _ => True) F ∧
    (∀ i j, mid i → mid j → F i j = residue X c p H i j) ∧ F (c p.1) (c p.2) = z

variable [CharZero K]

theorem stage_star_data (hx : Stage m X) (c : I r → W) (hc : cost c = m+1)
    (u : I r) (hu : ¬ mid (c u)) (v : I r) :
    ∃ g ∈ edgeOn (Finset.univ.erase u) (r-1-1),
      v ≠ u → ∀ H, edgePairData X c (v,u) H (g H) := by
  by_cases hv : v = u
  · exact ⟨0,Submodule.zero_mem _,fun h => False.elim (h hv)⟩
  choose F hF hm using stage_mid_data hx c hc (v,u) hv hu
  refine ⟨fun H => F H (c v) (c u),raw_family_mem _ F hF ?_ _ _,?_⟩
  · intro a b ha hb
    have hh : (fun H => F H a b) = (fun H => X (recolor c (v,u) a b) ((v,u)::H)) :=
      funext fun H => hm H a b ha hb
    rw [hh]
    exact edgeOn_cons (by rw [edgeOn_univ]; exact hx.mem _) (v,u)
  · exact fun _ H => ⟨F H,hF H,hm H,rfl⟩

theorem stage_extend_at (hr : 2 ≤ r) (hx : Stage m X) (c : I r → W) :
    ∃ g ∈ edge (r-1), (cost c ≤ m → g = X c) ∧
      ∀ _ : cost c = m+1, ∀ v, v ≠ edgePivot hr (fun u => mid (c u)) → ∀ H,
        edgePairData X c (v,edgePivot hr (fun u => mid (c u))) H
          (g ((v,edgePivot hr (fun u => mid (c u)))::H)) := by
  by_cases hc : cost c = m+1
  · let u := edgePivot hr (fun a => mid (c a))
    have hu := edgePivot_spec hr c hc
    choose F hF he using stage_star_data hx c hc u hu
    obtain ⟨g,hg,hg'⟩ := edge_lift u F (fun v _ => hF v)
    rw [show r-1-1+1 = r-1 by omega] at hg
    refine ⟨g,hg,fun h => False.elim (by omega),?_⟩
    intro _ v hv H
    change edgePairData X c (v,u) H (g ((v,u)::H))
    rw [hg' v hv H]
    exact he v hv H
  · exact ⟨X c,hx.mem c,fun _ => rfl,fun h => False.elim (hc h)⟩

theorem make_next (hr : 2 ≤ r) (hx : Stage m X) :
    ∃ D, Next m D ∧ ∀ c, cost c ≤ m → D c = X c := by
  choose D hd he hs using stage_extend_at hr hx
  refine ⟨D,⟨⟨hd,?_,?_⟩,?_⟩,he⟩
  · intro c hc σ H
    rw [he c hc,he _ (by rw [cost_perm]; exact hc)]
    exact hx.perm c hc σ H
  · intro c hc p hp H
    obtain ⟨F,hF,hm,hc'⟩ := paired_iff.mp (hx.pairs c hc p hp H)
    refine paired_iff.mpr ⟨F,hF,?_,by rw [he c hc]; exact hc'⟩
    intro a b ha hb
    unfold residue
    rw [he _ ((cost_recolor_le c p ha hb).trans hc)]
    exact hm a b ha hb
  · intro c hc
    refine ⟨_,edgePivot_spec hr c hc,?_⟩
    intro c' h
    have hpred : (fun u => mid (c' u)) = (fun u => mid (c u)) :=
      funext fun a => propext (h a)
    have hc' : cost c' = m+1 := by
      refine Eq.trans ?_ hc
      apply Finset.sum_congr rfl
      intro a _
      simp only [h a]
    rw [← hpred]
    intro v hv H
    obtain ⟨F,hF,hm,hc''⟩ := hs c' hc' v hv H
    refine paired_iff.mpr ⟨F,hF,?_,hc''⟩
    intro a b ha hb
    have hlt := cost_recolor_lt c' (v,edgePivot hr (fun u => mid (c' u))) ha hb
      (fun hh => edgePivot_spec hr c' hc' hh.2)
    unfold residue
    rw [he _ (by omega)]
    exact hm a b ha hb

end EPR
end

noncomputable section
open scoped Classical
namespace EPR
variable {K : Type} [Field K] [CharZero K] {r n : ℕ} {X : Y K r} {d : I r → ℕ}

theorem stage_global (hx : Stage r X) : base (r-1) (fun _ => True) X ∧ test X full := by
  refine ⟨⟨hx.mem,fun σ _ c H => hx.perm c (cost_le c) σ H⟩,?_⟩
  intro p hp c H
  change raw (fun _ _ => True) (residue X c p H)
  obtain ⟨F,hF,hm,_⟩ := paired_iff.mp (hx.pairs c (cost_le _) p hp H)
  have eq : residue X c p H = F := by
    funext i j
    have hf (a b : W) (ha : mid a) (hb : mid b) :
        F a b = residue X (recolor c p i j) p H a b := by
      simpa only [residue,edge_recolor_twice] using hm a b ha hb
    have he := (hx.pairs (recolor c p i j) (cost_le _) p hp H).determined hF hf
    rw [recolor_left c hp,recolor_right] at he
    exact he.symm
  rw [eq]
  exact hF

theorem stage_iterate (hr : 2 ≤ r)
    (hstep : ∀ {m : ℕ} {D : Y K r}, Next m D →
      ∀ c, cost c ≤ m+1 → ∀ p : G r, p.1 ≠ p.2 → ∀ H, Paired D c p H)
    (hx : Stage 0 X) (m : ℕ) :
    ∃ D, Stage m D ∧ ∀ c, cost c = 0 → D c = X c := by
  induction m with
  | zero => exact ⟨X,hx,fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨Y',hy,he⟩ := ih
    obtain ⟨D,hd,h'⟩ := make_next hr hy
    exact ⟨D,stage_upgrade hr hd (hstep hd),fun c hc =>
      (h' c (by omega)).trans (he c hc)⟩

theorem stage_finish (hr : 2 ≤ r)
    (hstep : ∀ {m : ℕ} {D : Y K r}, Next m D →
      ∀ c, cost c ≤ m+1 → ∀ p : G r, p.1 ≠ p.2 → ∀ H, Paired D c p H)
    (hx : Stage 0 X) (hd : central d) (hn : ∑ i, d i = n) :
    ∃ D, top n D ∧ cut d D = cut d X := by
  obtain ⟨Y',hy,he⟩ := stage_iterate hr hstep hx r
  obtain ⟨hb,ht⟩ := stage_global hy
  refine ⟨_,weight_top n hb ht,?_⟩
  rw [cut_weight hn]
  funext c
  by_cases h : g ∘ c = d
  · rw [cut_applies _ _ _ h,cut_applies _ _ _ h]
    apply he
    rw [cost_zero_iff]
    exact (show central (g ∘ c) by rw [h]; exact hd)
  · rw [cut_vanishes _ _ _ h,cut_vanishes _ _ _ h]

end EPR
end

/- Extend one profile equivariantly along its orbit, with zero on other
   orbits. Two choices differ by a permutation fixing the given profile. -/
noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} [Field K] {r : ℕ} {d : I r → ℕ} {Z : Y K r}

def aligns (d : I r → ℕ) (c : I r → W) (σ : Equiv.Perm (I r)) : Prop :=
  ∀ i, g (c i) = d (σ i)

def spread (d : I r → ℕ) (Z : Y K r) (c : I r → W) : List (G r) → K :=
  if h : ∃ σ, aligns d c σ then
    fun H => Z (c ∘ h.choose.symm) (H.map (Prod.map h.choose h.choose))
  else 0

theorem spread_absent {c : I r → W} (hn : ¬ ∃ σ, aligns d c σ) : spread d Z c = 0 :=
  dite_eq_right hn

theorem spread_at (hz : mixed d Z) {c : I r → W} {τ : Equiv.Perm (I r)}
    (ht : aligns d c τ) (H : List (G r)) :
    spread d Z c H = Z (c ∘ τ.symm) (H.map (Prod.map τ τ)) := by
  have hex : ∃ σ, aligns d c σ := ⟨τ, ht⟩
  let σ := hex.choose
  have hs : aligns d c σ := hex.choose_spec
  let ρ : Equiv.Perm (I r) := σ.symm.trans τ
  have hρ : d ∘ ρ = d := by
    funext i
    change d (τ (σ.symm i)) = d i
    rw [← ht, hs, Equiv.apply_symm_apply]
  have hc : (c ∘ σ.symm) ∘ ρ.symm = c ∘ τ.symm := by
    funext i
    change c (σ.symm (σ (τ.symm i))) = c (τ.symm i)
    rw [Equiv.symm_apply_apply]
  have hp : ρ ∘ σ = τ := by
    funext i
    change τ (σ.symm (σ i)) = τ i
    rw [Equiv.symm_apply_apply]
  have he := hz.2.1.2 ρ hρ (c ∘ σ.symm) (H.map (Prod.map σ σ))
  rw [hc, List.map_map, Prod.map_comp_map, hp] at he
  rw [spread, dite_eq_left hex]
  exact he.symm

theorem spread_base (hz : mixed d Z) : base (r-1) (fun _ => True) (spread d Z) := by
  constructor
  · intro c
    by_cases ha : ∃ σ, aligns d c σ
    · rw [spread, dite_eq_left ha]
      exact edge_perm (hz.2.1.1 _) _
    · rw [spread_absent ha]
      exact Submodule.zero_mem _
  intro σ _ c H
  by_cases ha : ∃ τ, aligns d c τ
  · obtain ⟨τ,ht⟩ := ha
    let ρ : Equiv.Perm (I r) := σ.symm.trans τ
    have hr : aligns d (c ∘ σ.symm) ρ := fun i => ht (σ.symm i)
    have hp : ρ ∘ σ = τ := by
      funext i
      change τ (σ.symm (σ i)) = τ i
      rw [Equiv.symm_apply_apply]
    have hc : (c ∘ σ.symm) ∘ ρ.symm = c ∘ τ.symm := by
      funext i
      change c (σ.symm (σ (τ.symm i))) = c (τ.symm i)
      rw [Equiv.symm_apply_apply]
    rw [spread_at hz hr, spread_at hz ht, hc, List.map_map, Prod.map_comp_map, hp]
  · have hn : ¬ ∃ ρ, aligns d (c ∘ σ.symm) ρ := by
      rintro ⟨ρ,hr⟩
      apply ha
      refine ⟨σ.trans ρ, fun i => ?_⟩
      have h := hr (σ i)
      rw [Function.comp_apply, Equiv.symm_apply_apply] at h
      exact h
    rw [spread_absent hn, spread_absent ha]
    rfl

theorem spread_cut (hz : mixed d Z) : cut d (spread d Z) = Z := by
  funext c
  by_cases hc : g ∘ c = d
  · rw [cut_applies _ _ _ hc]
    have h : aligns d c (Equiv.refl _) := fun i => congrFun hc i
    funext H
    rw [spread_at hz h]
    have he : Prod.map (Equiv.refl (I r)) (Equiv.refl (I r)) = id :=
      funext fun _ => rfl
    rw [he, List.map_id]
    rfl
  · rw [cut_vanishes _ _ _ hc]
    have h := congrFun hz.1 c
    rw [cut_vanishes _ _ _ hc] at h
    exact h

end EPR
end

/- A single profile permutation works for a whole bidegree. The 11, 12
   and 22 blocks determine three independent pieces of the raw matrices. -/
noncomputable section
open scoped Classical
namespace EPR

variable {K : Type} [Field K] {r : ℕ} {d : I r → ℕ} {Z : Y K r}

theorem aligns_recolor (c : I r → W) (p : G r) (σ : Equiv.Perm (I r))
    {i j a b : W} (hi : g i = g a) (hj : g j = g b) :
    aligns d (recolor c p i j) σ ↔ aligns d (recolor c p a b) σ := by
  simp only [aligns, recolor, Function.update_apply, apply_ite g, hi, hj]

theorem spread_block (hz : mixed d Z) (c : I r → W) {p : G r} (hp : p.1 ≠ p.2)
    (H : List (G r)) (a b : W) :
    raw (fun i j => g i = g a ∧ g j = g b) (residue (spread d Z) c p H) := by
  by_cases h : ∃ σ, aligns d (recolor c p a b) σ
  · obtain ⟨σ,hσ⟩ := h
    have ha := hσ p.1
    have hb := hσ p.2
    rw [recolor_left c hp] at ha
    rw [recolor_right] at hb
    have hg := hz.2.2 (Prod.map σ σ p) (σ.injective.ne hp) (c ∘ σ.symm)
      (H.map (Prod.map σ σ))
    refine raw_restrict hg (fun i j hij => ⟨hij.1.trans ha, hij.2.trans hb⟩) ?_
    rintro i j ⟨hi,hj⟩
    have h' := (aligns_recolor c p σ hi hj).mpr hσ
    unfold residue
    rw [spread_at hz h', edge_recolor_perm, List.map_cons]
    rfl
  · refine raw_restrict (raw_zero (K := K) (fun _ _ => True)) (fun _ _ _ => trivial) ?_
    rintro i j ⟨hi,hj⟩
    have hn : ¬ ∃ σ, aligns d (recolor c p i j) σ := by
      rintro ⟨σ,hσ⟩
      exact h ⟨σ, (aligns_recolor c p σ hi hj).mp hσ⟩
    rw [residue, spread_absent hn]
    rfl

theorem join_blocks (F : M K) (hs : ∀ i j, F i j = F j i)
    (hb : ∀ a b, raw (fun i j => g i = g a ∧ g j = g b) F) :
    raw (fun i j => mid i ∧ mid j) F := by
  obtain ⟨_,l,_,_,_,h₁₁⟩ := hb (w₁ 0) (w₁ 0)
  obtain ⟨_,_,A,δ,hA,h₁₂⟩ := hb (w₁ 0) (w₂ 0)
  obtain ⟨v,_,_,_,_,h₂₂⟩ := hb (w₂ 0) (w₂ 0)
  simp only [g_w₁, g_w₂] at h₁₁ h₁₂ h₂₂
  have he (i j : W) (hi : g i = 1) (hj : g j = 2) : F i j = pack v l A i j := by
    rw [h₁₂ i j ⟨hi,hj⟩]
    norm_num [pack, B, hi, hj]
  refine ⟨v,l,A,δ,hA,?_⟩
  rintro i j ⟨hi,hj⟩
  change F i j = pack v l A i j
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · rw [h₁₁ i j ⟨hi,hj⟩]
    norm_num [pack, B, hi, hj]
  · exact he i j hi hj
  · rw [hs i j, pack_comm v l A i j]
    exact he j i hj hi
  · rw [h₂₂ i j ⟨hi,hj⟩]
    norm_num [pack, B, hi, hj]

theorem spread_stage (hz : mixed d Z) : Stage 0 (spread d Z) := by
  have hb := spread_base hz
  refine ⟨hb.1, fun c _ σ H => hb.2 σ trivial c H, ?_⟩
  intro c hc p hp H
  have hm := (cost_zero_iff c).mp (Nat.eq_zero_of_le_zero hc)
  have hg := join_blocks _ (residue_symm hb c hp H) (spread_block hz c hp H)
  refine raw_restrict hg ?_ (fun _ _ _ => rfl)
  rintro i j (h | ⟨rfl,rfl⟩)
  · exact h
  · exact ⟨hm _, hm _⟩

/-- The seed construction in fact needs no restriction on d. For a
    noncentral profile the middle-colour portion is identically zero. -/
theorem seed (hz : mixed d Z) (_hd : central d) :
    ∃ X, Stage 0 X ∧ cut d X = Z :=
  ⟨spread d Z, spread_stage hz, spread_cut hz⟩

end EPR
end

/- At each stage the constructed star determines all other pairs, by probing
   the second contraction at its centre. This covers even the smallest arity. -/
noncomputable section
open scoped Classical
namespace EPR
variable {K : Type} [Field K] [CharZero K] {r n m : ℕ} {X : Y K r} {d : I r → ℕ}

theorem all_pairs (hx : Next m X) (c : I r → W) (h : cost c ≤ m+1)
    (p : G r) (hp : p.1 ≠ p.2) (H : List (G r)) : Paired X c p H := by
  by_cases old : cost c ≤ m
  · exact hx.old.pairs c old p hp H
  have hc : cost c = m+1 := by omega
  obtain ⟨u,hu,hs⟩ := hx.stars c hc
  obtain ⟨a,b⟩ := p
  change a ≠ b at hp
  have star : GoodAt X c u := hs c fun _ => Iff.rfl
  by_cases hbu : b = u
  · subst b
    exact star a hp H
  by_cases hau : a = u
  · subst a
    exact paired_flip hx.old.mem c u b hp (star b hp.symm) H
  refine second_test hx.old.mem c (a,b) u hp hau hbu ?_ H
  intro v hvu t
  by_cases hbv : b = v
  · subst v
    have he : residue X c (a,b) ((b,u)::t) = 0 := by
      funext i j
      exact edge_gone (hx.old.mem _) hp u t
    unfold Paired
    rw [he]
    exact raw_zero _
  by_cases hav : a = v
  · subst v
    exact next_fork ⟨h_h,tr_stab,stab_iff⟩ hx c hc u hu hs hp hau hbu t
  exact next_sep hx c hc u hu hs hp hau hbu hvu hav hbv t

theorem lift_seed (hr : 2 ≤ r) (hx : Stage 0 X) (hd : central d) (hn : ∑ i, d i = n) :
    ∃ D, top n D ∧ cut d D = cut d X :=
  stage_finish hr (fun h => all_pairs h) hx hd hn

end EPR
end

noncomputable section
open scoped Classical
namespace EPR

theorem profile_lift {K : Type} [Field K] [CharZero K] {r n : ℕ} (hr : 2 ≤ r)
    {d : I r → ℕ} (hd : central d) (hn : (∑ i, d i) = n) {Z : Y K r} (hz : mixed d Z) :
    ∃ X, top n X ∧ cut d X = Z := by
  obtain ⟨X,hX,hcut⟩ := seed hz hd
  obtain ⟨D,hD,eq⟩ := lift_seed hr hX hd hn
  exact ⟨D,hD,eq.trans hcut⟩

end EPR
end
end
