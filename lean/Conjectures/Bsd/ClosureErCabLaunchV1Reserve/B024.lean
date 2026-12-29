import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B024Assembly
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
universe w₁ w₂
private structure CapturePack (Γ: Type w₁) where
  data: Env Γ
  holds: (j: Stage) → (Sample → Γ) → Prop
  valid: ∃ j s,Models j data s ∧ holds j s
  move: ∀ {j s},holds j s → ∀ r: Reidx j,holds r.stage (fun i => s (r i))
private abbrev wdBase: CapturePack Unit where
  data:= empty
  holds _ _:= True
  valid:= ⟨.first,_,models_empty,trivial⟩
  move _ _:= trivial
private noncomputable abbrev wdPush {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
    {I: Obj.{w₂}} (x: I)
    (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)) := by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
    CapturePack (Sigma F) where
  data:= push _ F _ b.data x
  holds j u:= b.holds j (fun i => (u i).1) ∧ Rep j x (fun i => (u i).2)
  valid:= by
    obtain ⟨j,s,m,h⟩ := b.valid
    obtain ⟨r,y,k⟩ := (hr j s h).exists_rep x
    exact ⟨_,_,models_push _ _ _ _ _ _ _ (m.reidx r) k,b.move h r,k⟩
  move h r:= ⟨b.move h.1 r,h.2.reidx r⟩
private noncomputable abbrev wdProof {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Prop)
    {p: Prop} (x: p)
    (hr: ∀ j s,b.holds j s → Tr j p (fun i => F (s i)) := by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:= 32) [tr_readProp,tr_nonempty,tr_not,rep_std,rep_readType,models_push,models_empty,rep_read]) :
    CapturePack (Subtype F) where
  data:= assumeProof _ F _ b.data x
  holds j u:= b.holds j (fun i => (u i).1)
  valid:= by
    obtain ⟨j,s,m,h⟩ := b.valid
    obtain ⟨r,_,k⟩ := reindex_of_eventually ((hr j s h).mp x)
    exact ⟨_,_,models_assumeProof _ F _ _ x _ k (m.reidx r),b.move h r⟩
  move h r:= b.move h r
private noncomputable abbrev wdRead {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
    (f: ∀ u,F u) {I: Obj.{w₂}}
    (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)) := by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
    I:= read _ F f b.data I (by
      obtain ⟨j,s,m,h⟩ := b.valid
      exact fits _ _ _ _ _ _ m (hr j s h))
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Sandwich
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {g: Scale} {I: Obj} [HFinite I] [Nonempty I] [Testable I]
theorem ravg_trap (f: I → g.R) (l: Legal f:= by assumption) :
    ∃ i j,f i ≤ ravg f ∧ ravg f ≤ f j:= by
  obtain ⟨i,m⟩ := l.exists_min
  obtain ⟨j,n⟩ := l.exists_max
  exact ⟨i,j,
    (ravg_const (I:=I) _).symm.trans_le (ravg_mono (legal_fun fun W _ _ => legal_auto (f i) W) l m),
    (ravg_mono (h:=fun _ => f j) l (legal_fun fun W _ _ => legal_auto (f j) W) n).trans_eq (ravg_const _)⟩
private theorem avgSand {f:I → g.R} {a:Scale} {x:Hy ℝ}
    (h:∀ i,AlmostEq a.v (f i).val x) (l:Legal f):AlmostEq a.v (ravg f).val x:=by
  obtain ⟨i,j,u,v⟩:=ravg_trap f l
  exact B36.anti (B35.seq (B35.le (Scale.R.val_le.mpr v)) (B35.left le_rfl (h j)))
    (B35.seq (B35.right le_rfl (h i)) (B35.le (Scale.R.val_le.mpr u)))
theorem ravg_tiny {f: I → g.R} {a: Scale} (h: ∀ i,a.Tiny (f i).val)
    (_ag: a ≤ g:= by assumption) (l: Legal f:= by assumption) : a.Tiny (ravg f).val:= by
  have e:=avgSand (x:=0) (a:=a) (f:=f) (fun i => by change a.Tiny (_-0); rw [sub_zero]; exact h i) l
  change a.Tiny (_-0) at e; rwa [sub_zero] at e
theorem ravg_near {f: I → g.R} {a: Scale} {x: (fixed ℝ)}
    (h: ∀ i,AlmostEq a.v (f i).val x)
    (_ag: a ≤ g:= by assumption) (l: Legal f:= by assumption) : AlmostEq a.v (ravg f).val x:= by
  exact avgSand h l
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.RankCircuits.Archive.ClonePM
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
namespace NSA
variable {I J: Obj.{0}}
def pprod (f: HPerm I) (g: HPerm J) : HPerm (ProdObj I J) :=
  (wdRead (wdPush (wdPush (wdPush (wdPush wdBase (fun _ => Type) I (fun j _ _ => rep_std j Type)) (fun _ => Type) J (fun j _ _ => rep_std j Type)) (fun η => η.1.2 ≃ η.1.2) f (fun _ _ h => rep_equiv h.1.2 h.1.2)) (fun η => η.1.2 ≃ η.1.2) g (fun _ _ h => rep_equiv h.1.2 h.1.2)) (fun η => (η.1.1.1.2 × η.1.1.2) ≃ (η.1.1.1.2 × η.1.1.2)) (fun η => η.1.2.prodCongr η.2) (fun _ _ h => rep_equiv (rep_prod h.1.1.1.2 h.1.1.2) (rep_prod h.1.1.1.2 h.1.1.2)))
theorem pprod_pair (f: HPerm I) (g: HPerm J) (i j) :
    pprod f g (ipair i j) = ipair (f i) (g j) := by
  refine (ask (ad (ad (ad (ad (ad (ad start I) J) f) g) i) j) _).use ?_; rintro ⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,f⟩,g⟩,i⟩,j⟩; rfl
end NSA
namespace Square.NF
variable (k: NF) {I: Obj.{0}} (J: Obj.{0})
theorem ditto_pm (f: HPerm I) :
    k.ditto J (k.pm f) = k.pm (pprod 1 f) := by
  refine (ask (ad (ad (ad (ad start k) I) J) f) _).use ?_; rintro ⟨⟨⟨⟨_,k⟩,I⟩,J⟩,f⟩; classical
  ext u v
  rcases u with ⟨u,i⟩; rcases v with ⟨v,j⟩
  simp [Pas.bundle_apply,ite_and]
theorem strand_pm (f: HPerm I) :
    k.strand J (k.pm f) = k.pm (pprod f 1) := by
  refine (ask (ad (ad (ad (ad start k) I) J) f) _).use ?_; rintro ⟨⟨⟨⟨_,k⟩,I⟩,J⟩,f⟩; classical
  ext u v
  rcases u with ⟨i,u⟩; rcases v with ⟨j,v⟩
  simp [Pas.strand_apply,and_comm (a:= i = _),ite_and]
variable {k J}
theorem Clones.clears [HFinite I] [HFinite J] {F: k.mat I I → k.mat J J}
    (f: Clones F) {A b r} (h: Clears A b r) : Clears (F A) b r:= by
  have t:=f.passes A
  generalize F A=B at t ⊢
  revert t h
  refine (ask (ad (ad (ad (ad (ad (ad (ad start k) I) J) A) B) b) r) _).use ?_; rintro ⟨⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,B⟩,b⟩,r⟩ h t
  exact t _ _ h
end Square.NF
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Crystal.Iris
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA
def focusEmb {K: Type} [Field K] {p: Nat.Primes} (v: FinEmb K p) :
    FinEmb K p:= Classical.epsilon (h:= ⟨v⟩) (fun w => ∀ x,‖w x‖ = ‖v x‖)
section
variable {K: Type} [Field K] {p: Nat.Primes}
lemma focusEmb_norm (v: FinEmb K p) :
    ∀ x,‖focusEmb v x‖ = ‖v x‖ :=
  Classical.epsilon_spec (p:= fun w: FinEmb K p => ∀ x,‖w x‖ = ‖v x‖)
    ⟨v,fun _ => rfl⟩
lemma focusEmb_eq {v w: FinEmb K p} (h: ∀ x,‖v x‖ = ‖w x‖) :
    focusEmb v = focusEmb w:= by
  simp [focusEmb,h]
structure Focus (K: Type) [Field K] where
  p: Nat.Primes
  emb: FinEmb K p
  focused: focusEmb emb = emb
namespace Focus
def here (v: FinEmb K p) : Focus K :=
  ⟨p,focusEmb v,focusEmb_eq (focusEmb_norm v)⟩
lemma here_eq {v w: FinEmb K p} (h: ∀ x,‖v x‖ = ‖w x‖) :
    here v = here w:= by simp [here,focusEmb_eq h]
variable [NumberField K]
def see (v: FinEmb K p) (σ: Gal(K/ℚ)) : Focus K :=
  here (v.comp σ.toRingEquiv.toRingHom)
def frob (i: Focus K) : Gal(K/ℚ) := frobeniusAt i.emb
variable [PlaceAPI] [IsGalois ℚ K]
lemma as_high (h: Unram K p) (v: FinEmb K p) (σ: Gal(K/ℚ)) :
    frobeniusAt v * σ = σ * (see v σ).frob:= by
  symm
  rw [←eq_inv_mul_iff_mul_eq]
  symm
  unfold frob see here
  apply PlaceAPI.eq_frobeniusAt h
  intro x hx
  rw [←map_pow,←map_sub]
  simp only [focusEmb_norm] at hx ⊢
  simpa using PlaceAPI.frobeniusAt_spec v (σ x) hx
lemma see_high (v: FinEmb K p) (σ: Gal(K/ℚ)) :
    see v (frobeniusAt v * σ) = see v σ :=
  here_eq (fun x => PlaceAPI.frobeniusAt_norm v (σ x))
end Focus
end
namespace NF
variable (k: NF)
def irises: Obj:= (readType _ (fun η => Focus η.2.K) (push _ (fun _ => Square.StationField) _ empty k))
open NSA.ShelfModel
open Filter
private theorem repIris {j:Stage} {k:NF} {K:Sample → StationField} (h:Rep j k K):
    Rep j k.irises (fun i => Focus (K i).K) :=
  rep_readType ((_ : PUnit.{1}) × StationField) (fun η => Focus η.2.K)
    (push _ (fun _ => StationField) _ empty k) (fun i => ⟨(),K i⟩)
    (models_push _ (fun _ => StationField) _ _ k _ K models_empty h)
abbrev Iris:= k.irises.El
def here {p: HPri} (v: k.fin p) : k.Iris:= (wdRead (wdPush (wdPush (wdPush wdBase (fun _ => Square.StationField) k (fun j _ h => rep_std j Square.StationField)) (fun _ => Nat.Primes) p (fun j _ h => rep_std j Nat.Primes)) (fun η => FinEmb η.1.2.K η.2) v (fun j _ h => rep_fin h.1.2 h.2)) (fun η => Focus η.1.1.2.K) (fun η => Focus.here η.2) (fun j _ h => repIris h.1.1.2))
def see {p: HPri} (v: k.fin p) (σ: k.Gal) : k.Iris:= (wdRead (wdPush (wdPush (wdPush (wdPush wdBase (fun _ => Square.StationField) k (fun j _ h => rep_std j Square.StationField)) (fun _ => Nat.Primes) p (fun j _ h => rep_std j Nat.Primes)) (fun η => FinEmb η.1.2.K η.2) v (fun j _ h => rep_fin h.1.2 h.2)) (fun η => (η.1.1.2.K ≃ₐ[ℚ] η.1.1.2.K)) σ (fun _ _ h => rep_Gal h.1.1.2)) (fun η => Focus η.1.1.1.2.K) (fun η => Focus.see η.1.2 η.2) (fun j _ h => repIris h.1.1.1.2))
variable {k}
def Iris.p (i: k.Iris) : HPrime:= (wdRead (wdPush (wdPush wdBase (fun _ => Square.StationField) k (fun j _ h => rep_std j Square.StationField)) (fun η => Focus η.2.K) i (fun j _ h => repIris h.2)) (fun _ => Nat.Primes) (fun η => η.2.p) (fun j _ h => rep_std j Nat.Primes))
private theorem repPrime {j:Stage} {K:Sample → StationField} {i:k.Iris} {a:∀ u,Focus (K u).K}
    (h:Rep j k K) (q:Rep j i a):Rep j i.p (fun u => (a u).p):=by
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) q)
def Iris.emb (i: k.Iris) : k.fin i.p:= (wdRead (wdPush (wdPush wdBase (fun _ => Square.StationField) k (fun j _ h => rep_std j Square.StationField)) (fun η => Focus η.2.K) i (fun j _ h => repIris h.2)) (fun η => FinEmb η.1.2.K η.2.p) (fun η => η.2.emb) (fun j _ h => rep_fin h.1.2 (repPrime h.1.2 h.2)))
private def fa24 {K:Type} [Field K] (v:Focus K) (x:K):ℝ:=‖v.emb x‖
private def absR24 (F:∀ L:StationField,Focus L.K → L.K → ℝ) (i: k.Iris) (x: k.K) : (fixed ℝ) := (wdRead (wdPush (wdPush (wdPush wdBase (fun _ => Square.StationField) k (fun j _ h => rep_std j Square.StationField)) (fun η => Focus η.2.K) i (fun j _ h => repIris h.2)) (fun η => η.1.2.K) x (fun j _ h => rep_K h.1.2)) (fun _ => ℝ) (fun η => F η.1.1.2 η.1.2 η.2) (fun j _ h => rep_std j ℝ))
def Iris.abs (i:k.Iris) (x:k.K):fixed ℝ:=absR24 (fun _ => fa24) i x
def Iris.frob (i: k.Iris) : k.Gal:= (wdRead (wdPush (wdPush wdBase (fun _ => Square.StationField) k (fun j _ h => rep_std j Square.StationField)) (fun η => Focus η.2.K) i (fun j _ h => repIris h.2)) (fun η => (η.1.2.K ≃ₐ[ℚ] η.1.2.K)) (fun η => η.2.frob) (fun j _ h => rep_Gal h.1.2))
private theorem irHere {j:Stage} {p:HPri} {v:k.fin p} {K:Sample → StationField} {P:Sample → Nat.Primes}
    {V:∀ i,FinEmb (K i).K (P i)} (h:Rep j k K) (l:Rep j p P) (a:Rep j v V):
    Rep j (k.here v) (fun i => Focus.here (V i)):= rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) l) a)
private theorem irSee {j:Stage} {p:HPri} {v:k.fin p} {σ:k.Gal} {K:Sample → StationField} {P:Sample → Nat.Primes}
    {V:∀ i,FinEmb (K i).K (P i)} {S:∀ i,Gal((K i).K/ℚ)}
    (h:Rep j k K) (l:Rep j p P) (a:Rep j v V) (b:Rep j σ S):
    Rep j (k.see v σ) (fun i => Focus.see (V i) (S i)):= rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) l) a) b)
private theorem irHigh {j:Stage} {p:HPri} {v:k.fin p} {σ:k.Gal} {K:Sample → StationField} {P:Sample → Nat.Primes}
    {V:∀ i,FinEmb (K i).K (P i)} {S:∀ i,Gal((K i).K/ℚ)}
    (h:Rep j k K) (l:Rep j p P) (a:Rep j v V) (b:Rep j σ S):
    Rep j (k.asHigh v 1 σ) (fun i => frobeniusAt (V i)^1*S i):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) l) a) (rep_std j (1:ℕ))) b)
private theorem irFrob {j:Stage} {K:Sample → StationField} {i:k.Iris} {a:∀ u,Focus (K u).K}
    (h:Rep j k K) (q:Rep j i a):Rep j i.frob (fun u => (a u).frob):= rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) q)
private theorem irAbsR (F:∀ L:StationField,Focus L.K → L.K → ℝ) {j:Stage} {K:Sample → StationField} {i:k.Iris} {a:∀ u,Focus (K u).K}
    {x:k.K} {X:∀ u,(K u).K} (h:Rep j k K) (q:Rep j i a) (l:Rep j x X):
    Rep j (absR24 F i x) (fun u => F (K u) (a u) (X u)):= by
  unfold absR24 wdRead
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) q) l)
private theorem irAbs {j:Stage} {K:Sample → StationField} {i:k.Iris} {a:∀ u,Focus (K u).K}
    {x:k.K} {X:∀ u,(K u).K} (h:Rep j k K) (q:Rep j i a) (l:Rep j x X):
    Rep j (i.abs x) (fun u => fa24 (a u) (X u)):=
  irAbsR (fun _ => fa24) h q l
@[simp] theorem here_p {p: HPri} (v: k.fin p) : (k.here v).p = p:= by
  obtain ⟨j,K,P,hk,hp⟩:=pair_rep_hy k p
  obtain ⟨r,V,hv⟩:=(rep_fin hk hp).exists_rep v
  exact (repPrime (hk.reidx r) (irHere (hk.reidx r) (hp.reidx r) hv)).unique (hp.reidx r)
@[simp] theorem see_p {p: HPri} (v: k.fin p) (σ) :
    (k.see v σ).p = p:= by
  obtain ⟨j,K,P,hk,hp⟩:=pair_rep_hy k p
  obtain ⟨r,V,hv⟩:=(rep_fin hk hp).exists_rep v
  obtain ⟨t,S,hs⟩:=(rep_Gal (hk.reidx r)).exists_rep σ
  have a:=(hk.reidx r).reidx t
  have b:=(hp.reidx r).reidx t
  have c:=hv.reidx t
  exact (repPrime a (irSee a b c hs)).unique b
theorem see_abs {p: HPri} (v: k.fin p) (σ) (x: k.K) :
    (k.see v σ).abs x = (wdRead (wdPush (wdPush (wdPush (wdPush (wdPush wdBase (fun _ => Square.StationField) k (fun j _ h => rep_std j Square.StationField)) (fun _ => Nat.Primes) p (fun j _ h => rep_std j Nat.Primes)) (fun η => FinEmb η.1.2.K η.2) v (fun j _ h => rep_fin h.1.2 h.2)) (fun η => (η.1.1.2.K ≃ₐ[ℚ] η.1.1.2.K)) σ (fun _ _ h => rep_Gal h.1.1.2)) (fun η => η.1.1.1.2.K) x (fun j _ h => rep_K h.1.1.1.2)) (fun _ => ℝ) (fun η => ‖η.1.1.2 (η.1.2 η.2)‖) (fun j _ h => rep_std j ℝ)) := by
  obtain ⟨j,K,P,hk,hp⟩:=pair_rep_hy k p
  obtain ⟨r,V,hv⟩:=(rep_fin hk hp).exists_rep v
  obtain ⟨t,S,hs⟩:=(rep_Gal (hk.reidx r)).exists_rep σ
  have a:=(hk.reidx r).reidx t
  have b:=(hp.reidx r).reidx t
  have c:=hv.reidx t
  obtain ⟨u,X,l⟩:=(rep_K a).exists_rep x
  refine ((irAbs (a.reidx u) ((irSee a b c hs).reidx u) l).eq_iff
    (rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (a.reidx u)) (b.reidx u)) (c.reidx u)) (hs.reidx u)) l))).mpr ?_
  filter_upwards with i
  exact focusEmb_norm _ _
@[simp] theorem see_high [PlaceAPI] {p: HPri} (v: k.fin p) (σ) :
    k.see v (k.asHigh v 1 σ) = k.see v σ:= by
  obtain ⟨j,K,P,hk,hp⟩:=pair_rep_hy k p
  obtain ⟨r,V,hv⟩:=(rep_fin hk hp).exists_rep v
  obtain ⟨t,S,hs⟩:=(rep_Gal (hk.reidx r)).exists_rep σ
  have a:=(hk.reidx r).reidx t
  have b:=(hp.reidx r).reidx t
  have c:=hv.reidx t
  apply ((irSee a b c (irHigh a b c hs)).eq_iff (irSee a b c hs)).mpr
  filter_upwards with i
  rw [pow_one];exact Focus.see_high ..
private def gm24 (σ τ:k.Gal):k.Gal:=(wdRead (wdPush (wdPush (wdPush wdBase (fun _ => Square.StationField) k (fun j _ h => rep_std j Square.StationField)) (fun η => (η.2.K ≃ₐ[ℚ] η.2.K)) σ (fun _ _ h => rep_Gal h.2)) (fun η => (η.1.2.K ≃ₐ[ℚ] η.1.2.K)) τ (fun j _ h => rep_Gal h.1.2)) (fun η => (η.1.1.2.K ≃ₐ[ℚ] η.1.1.2.K)) (fun η => η.1.2 * η.2) (fun j _ h => rep_Gal h.1.1.2))
private theorem gmrep24 {j:Stage} {K:Sample → StationField}
    {σ τ:k.Gal} {S T:∀ i,Gal((K i).K/ℚ)} (a:Rep j k K) (b:Rep j σ S) (c:Rep j τ T):
    Rep j (gm24 σ τ) (fun i => S i*T i):=by
  unfold gm24 wdRead
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) b) c)
private theorem u24 (F:StationField → Nat.Primes → Prop) {j:Stage} {p:HPri} {K:Sample → StationField} {P:Sample → Nat.Primes}
    (a:Rep j k K) (b:Rep j p P):
    Tr j (readProp _ (fun η => F η.1.2 η.2)
      (push _ (fun _ => Nat.Primes) _ (push _ (fun _ => StationField) _ empty k) p))
      (fun i => F (K i) (P i)):=tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) b)
private theorem high24 [PlaceAPI] (K:StationField) {p:Nat.Primes}
    (v:FinEmb K.K p) (σ:Gal(K.K/ℚ)) (h:Unram K.K p):
    frobeniusAt v ^ (1:ℕ) * σ=σ*(Focus.see v σ).frob:=by rw [pow_one];exact Focus.as_high h v σ
theorem asHigh_eq [PlaceAPI] {p: HPri} (v: k.fin p) (σ)
    (h: (readProp _ (fun η => Unram η.1.2.K η.2) (push _ (fun _ => Nat.Primes) _ (push _ (fun _ => Square.StationField) _ empty k) p))) :
    k.asHigh v 1 σ = gm24 σ (k.see v σ).frob := by
  obtain ⟨j,K,P,hk,hp⟩:=pair_rep_hy k p
  obtain ⟨r,V,hv⟩:=(rep_fin hk hp).exists_rep v
  obtain ⟨t,S,hs⟩:=(rep_Gal (hk.reidx r)).exists_rep σ
  have a:=(hk.reidx r).reidx t
  have b:=(hp.reidx r).reidx t
  have c:=hv.reidx t
  have u:=irFrob a (irSee a b c hs)
  have e:=(u24 (fun L => Unram L.K) a b).mp h
  apply ((irHigh a b c hs).eq_iff (gmrep24 a hs u)).mpr
  exact e.mono fun i v => high24 (K (r (t i))) (V (t i)) (S i) v
end NF
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Crystal.Litmus
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA
open ScaleSeq Growth
def sealDepth:= hnceil (100 * wickRatio^2 * pencilWidth)
lemma sealDepth_window :
    100 * wickRatio^2 * pencilWidth ≤ sealDepth ∧
    (sealDepth: (fixed ℝ)) ≤ 101 * wickRatio^2 * pencilWidth:= by
  unfold sealDepth
  have m:Grow (Q 10000000) (Q 10000000^2) 1:=by
    simpa only [one_pow] using (Grow.base_of_le (x:=Q 10000000) le_rfl).pow 2
  have e:Much 2 (Q 10000000^2) pencilWidth:=fun c =>
    Q_gap (by decide : 10000000 < 1000000000) (Grow.trans (Grow.weaken c) m)
  have b:=Much.abs_lt e
  rw [abs_of_pos (pow_pos (Q_pos _) _),abs_of_pos (Q_pos _)] at b
  have l:1≤ wickRatio^2*pencilWidth:=by
    rw [wickRatio,inv_pow,inv_mul_eq_div,le_div_iff₀ (pow_pos (Q_pos _) _),one_mul]; exact b.le
  have c (x:Hy ℝ) (p:0≤x):x≤ (hnceil x:Hy ℝ) ∧ (hnceil x:Hy ℝ)≤ x+1:=by
    obtain ⟨j,a,h⟩:=exists_rep_hy x
    have n:Rep j (hnceil x) (fun i => ⌈a i⌉₊):=
      rep_read ((_ : PUnit.{1}) × ℝ) (fun _ => ℕ) (fun u => ⌈u.2⌉₊) _ _ _ _
        (models_push _ (fun _ => ℝ) _ _ x _ a models_empty h)
    apply (tr_and _ _ _ _ (ple h (phnat n)) (ple (phnat n) (pa h (po _)))).mpr
    filter_upwards [(ple (pz _) h).mp p] with i u
    exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one u).le⟩
  have v:=c (100*wickRatio^2*pencilWidth) (by rw [mul_assoc]; exact mul_nonneg (by norm_num) (zero_le_one.trans l))
  exact ⟨v.1,v.2.trans (by linarith only [l])⟩
def sealCost :=
  pencilWidth * wickRatio * hsqrt wickRatio * Q 2000
end OAI.NumberTheory.RankCircuits.Igneous
end
end
-- OAI.NumberTheory.RankCircuits.Igneous.Huge
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq
abbrev heightS: Scale :=
  Scale.of (Cloud 649999990) (Cloud_below (by decide))
end OAI.NumberTheory.RankCircuits.Igneous
end
end
-- OAI.NumberTheory.RankCircuits.Marker.Route
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Igneous.Rack
open EC
structure Route (r: Rack) where
  g: Equiv.Perm r.Row
  level (i) : (g i).1 = i.1
namespace Route
variable {r: Rack} {E: Env} (u: Route r) (j: Job E)
def inv: Route r:= ⟨u.g⁻¹,fun i => by simpa using (u.level (u.g⁻¹ i)).symm⟩
def rebox (x: r.Letters j) : r.Letters j:= fun i =>
  ⟨x (u.g⁻¹ i),by
    have e:= (x (u.g⁻¹ i)).property
    rw [← u.inv.level i]
    exact e⟩
def inbox: Equiv.Perm (r.Letters j) where
  toFun:= u.rebox j
  invFun:= u.inv.rebox j
  left_inv:= by
    intro x; funext i
    apply Subtype.ext
    change (x (u.g⁻¹ (u.g i))).val = _
    rw [show u.g⁻¹ (u.g i) = i by simp]
  right_inv:= by
    intro x; funext i
    apply Subtype.ext
    change (x (u.g (u.g⁻¹ i))).val = _
    rw [show u.g (u.g⁻¹ i) = i by simp]
def pile: Equiv.Perm (r.Packet j) :=
  Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (Equiv.prodCongr (u.inbox j) (.refl _)))
def index: Equiv.Perm (r.Registry j) :=
  Equiv.arrowCongr (Equiv.prodCongr u.g (.refl _)) (.refl _)
def router: Equiv.Perm (r.Actor j) :=
  Equiv.prodCongr (.refl _) (Equiv.prodCongr (u.index j) (hearPod (u.pile j)))
variable {j}
theorem router_apply (a: r.Actor j) :
    u.router j a = (a.1,u.index j a.2.1,hearPod (u.pile j) a.2.2) := rfl
theorem index_apply (z: r.Registry j) (i c) :
    u.index j z (i,c) = z (u.g⁻¹ i,c) := rfl
private theorem modulate_apply (z: r.Registry j) (t b i) :
    modulate t b z i =
    r.chop j i.1 (∑ c,signal t b c • z (i,c)) := rfl
private theorem inbox_add (x y: r.Letters j) :
    u.inbox j (x+y) = u.inbox j x + u.inbox j y:= by
  funext; rfl
private theorem mod_conj (z: r.Registry j) (t b) :
    modulate t b (u.index j z) = u.inbox j (modulate t b z) := by
  funext i; apply Subtype.ext
  change _ = (modulate t b z (u.g⁻¹ i)).val
  rw [modulate_apply,modulate_apply]
  simp only [index_apply]
  rw [← u.inv.level i]
  rfl
theorem advance_conj (z: r.Registry j) (p: r.Packet j) :
    advance (u.index j z) (u.pile j p) = u.pile j (advance z p) := by
  obtain ⟨t,b,x,d,s⟩ := p
  change (t,b,u.inbox j x + modulate t b (u.index j z),d,s) =
    (t,b,u.inbox j (x + modulate t b z),d,s)
  rw [inbox_add,mod_conj]
theorem observe_router (a: r.Actor j) :
    observe (u.router j a).2 = hearPod (u.pile j) (observe a.2) := by
  have f: advance (u.index j a.2.1) * u.pile j = u.pile j * advance a.2.1 :=
    Equiv.ext (u.advance_conj _)
  simpa only [observe,router_apply,map_mul,Equiv.Perm.mul_apply] using
    DFunLike.congr_fun (congrArg hearPod f) a.2.2
theorem router_shift (x y: r.Stroke j) (h: ∀ b,u.index j (x b) = y b)
    (a: r.Actor j) :
    u.router j (actorShift x a) = actorShift y (u.router j a) := by
  simp only [actorShift_apply,router_apply]
  rw [← h]
  rfl
end Route
end Igneous.Rack
end OAI.NumberTheory.RankCircuits
namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA
namespace Rack
variable {r: Rack} {E: Env} {j: Job E}
def Binned (p: Equiv.Perm (r.Packet j)) :=
  ∃ (u: Route r) (x: r.Registry j),p = advance x * u.pile j
namespace Route
instance: One (Route r) := ⟨⟨1,fun _ => rfl⟩⟩
theorem inbox_one: (1: Route r).inbox j = 1 :=
  Equiv.ext fun _ => rfl
theorem pile_one: (1: Route r).pile j = 1 :=
  Equiv.ext fun _ => rfl
instance: Mul (Route r) :=
  ⟨fun u v => ⟨u.g * v.g,fun i => (u.level _).trans (v.level i)⟩⟩
theorem pile_mul (u v: Route r) :
    (u * v).pile j = u.pile j * v.pile j :=
  Equiv.ext fun _ => rfl
end Route
theorem binned_advance (x: r.Registry j) : Binned (advance x) :=
  ⟨1,x,by rw [Route.pile_one,mul_one]⟩
theorem route_zero: advance (0: r.Registry j) = 1 :=
  mul_left_cancel (by rw [← advance_add,zero_add,mul_one])
theorem binned_one: Binned (1: Equiv.Perm (r.Packet j)) :=
  route_zero ▸ binned_advance (0: r.Registry j)
theorem binned_pile (u: Route r) : Binned (u.pile j) :=
  ⟨u,0,by rw [route_zero,one_mul]⟩
variable {p q: Equiv.Perm (r.Packet j)}
theorem Binned.mul: Binned p → Binned q → Binned (p*q) := by
  rintro ⟨u,x,rfl⟩ ⟨v,y,rfl⟩
  refine ⟨u * v,x + u.index j y,?_⟩
  rw [Route.pile_mul,advance_add,mul_assoc,mul_assoc,← mul_assoc _ (u.pile j) (v.pile j),
    show advance (u.index j y) * u.pile j = u.pile j * advance y from Equiv.ext (u.advance_conj y),
    mul_assoc]
theorem Binned.inv (h: Binned p) : Binned p⁻¹:= by
  have e: p ^ (orderOf p - 1) = p⁻¹:= eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ,Nat.sub_add_cancel (orderOf_pos p),pow_orderOf_eq_one])
  rw [← e]
  generalize orderOf p - 1 = m
  induction m with
  | zero => rw [pow_zero]; exact binned_one
  | succ m ih => rw [pow_succ]; exact ih.mul h
end Rack
variable {E: Env}
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
private abbrev ae24 (E:EC.Env):=ad (ad start rack) (job E)
def Binned (p: HPerm (Packet E)) : Prop:= (readProp _ (fun η => Rack.Binned η.2) (push _ (fun η => Equiv.Perm (η.1.2.Packet η.2)) _ (push _ (fun _ => EC.Job E) _ (push _ (fun _ => Igneous.Rack) _ empty rack) (job E)) p))
theorem binned_advance (x: Registry E) : Binned (advance x) := by
  refine (ask (ad (ae24 E) x) _).use ?_;rintro ⟨_,x⟩;exact Rack.binned_advance x
theorem binned_one: Binned (1: HPerm (Packet E)) := by
  exact (ask (ae24 E) _).use fun _ => Rack.binned_one
end OAI.NumberTheory.RankCircuits.Igneous
end
end
-- OAI.NumberTheory.RankCircuits.Tunnel.Deck
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open ScaleSeq NSA Growth Igneous Square HX
variable (z: Archive)
instance: Fact (topS < Camp.main.G) := ⟨lt_of_lt_of_le (QS_strictMono (by decide:1260000<200000000)) VF.N36.camp⟩
instance: Fact (gS < Camp.main.G) := ⟨lt_of_lt_of_le (QS_strictMono (by decide:1000000<200000000)) VF.N36.camp⟩
example: Arena.BoxCompact (z.main.C.views topS) := inferInstance
example: Arena.BoxCompact (z.main.C.views gS) := inferInstance
abbrev Z: z.main.C.View topS :=
  (z.main.X hiSlot).volView topS ((Fact.out (p:=topS<Camp.main.G)).le)
abbrev Zg: z.main.C.View gS :=
  (z.main.X hiSlot).volView gS ((Fact.out (p:=gS<Camp.main.G)).le)
abbrev Zdrop: z.Z.Drop z.Zg :=
  z.Zg.drop (h:= topS) ⟨QS_strictMono.monotone (by decide:1000000≤1260000),(Fact.out (p:=topS<Camp.main.G)).le⟩
abbrev stageView (s: Slot) : z.main.C.View gS :=
  (z.main.X s).volView gS ((Fact.out (p:=gS<Camp.main.G)).le)
theorem legal_stageView: Legal z.stageView:= legal_fun fun _ _ s =>
  ((HX.Obj.legal_volView (g:=gS)).map (z.main.legal_X.map s)).app
    (plot_proof fun _ => (Fact.out (p:=gS<Camp.main.G)).le)
abbrev High:= z.stageView hiSlot
end OAI.NumberTheory.RankCircuits.Archive
end
end
-- OAI.NumberTheory.RankCircuits.Crystal.Neutral
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
open NSA.ShelfModel Filter
open Growth
variable {k: NF} {I J L: Obj.{0}}
def Iris.Capped (i: k.Iris) (t: (fixed ℝ)) (A: k.mat I J) :=
  ∀ x y,i.abs (A x y) ≤ t
namespace Iris
variable {i: k.Iris} {t: (fixed ℝ)} {A B: k.mat I J}
private theorem cp24 {j:Stage} {K:Sample → StationField} {X Y:Sample → Type}
    {V:∀ u,Focus (K u).K} {T:Sample → ℝ} {M:∀ u,Matrix (X u) (Y u) (K u).K}
    (a:Rep j k K) (b:Rep j I X) (c:Rep j J Y) (e:Rep j i V)
    (f:Rep j t T) (m:Rep j A M):
    Tr j (i.Capped t A) (fun u => ∀ x y,fa24 (V u) (M u x y) ≤ T u):=by
  refine tr_all _ _ _ _ b fun _ r _ h => tr_all _ _ _ _ (c.reidx r) fun _ s _ g => ?_
  have l:=(a.reidx r).reidx s
  exact ple (irAbs l ((e.reidx r).reidx s) (rep_entry l ((b.reidx r).reidx s)
    ((c.reidx r).reidx s) ((m.reidx r).reidx s) (h.reidx s) g)) ((f.reidx r).reidx s)
private theorem cbase24 (i:k.Iris) (I J:Obj.{0}) (t:fixed ℝ):
    ∃ (j:Stage) (K:Sample → StationField) (X Y:Sample → Type) (V:∀ u,Focus (K u).K) (T:Sample → ℝ),
    Rep j k K ∧ Rep j I X ∧ Rep j J Y ∧ Rep j i V ∧ Rep j t T:=by
  obtain ⟨j,_,_,a,b⟩:=pair_rep_hy k I
  obtain ⟨r,_,c⟩:=(rep_std j Type).exists_rep J
  obtain ⟨s,_,e⟩:=(repIris (a.reidx r)).exists_rep i
  obtain ⟨u,_,f⟩:=(rep_std s.stage ℝ).exists_rep t
  exact ⟨_,_,_,_,_,_,((a.reidx r).reidx s).reidx u,((b.reidx r).reidx s).reidx u,
    (c.reidx s).reidx u,e.reidx u,f⟩
lemma Capped.zero (h: 0 ≤ t) : i.Capped t (0: k.mat I J) := by
  obtain ⟨j,K,X,Y,V,T,a,b,c,e,f⟩:=cbase24 i I J t
  apply (cp24 a b c e f (rep_matrixZero a b c)).mpr
  filter_upwards [(ple (rep_std j (0:ℝ)) f).mp h] with u p
  simp [fa24,p]
lemma Capped.add (h: i.Capped t A) (g: i.Capped t B) : i.Capped t (A+B) := by
  obtain ⟨j,K,X,Y,V,T,a,b,c,e,f⟩:=cbase24 i I J t
  obtain ⟨r,_,m⟩:=(rep_mat a b c).exists_rep A
  obtain ⟨s,_,n⟩:=((rep_mat a b c).reidx r).exists_rep B
  have l:=(a.reidx r).reidx s
  have x:=(b.reidx r).reidx s
  have y:=(c.reidx r).reidx s
  have v:=(e.reidx r).reidx s
  have z:=(f.reidx r).reidx s
  have p:=m.reidx s
  apply (cp24 l x y v z (rep_matrixAdd l x y p n)).mpr
  filter_upwards [(cp24 l x y v z p).mp h,(cp24 l x y v z n).mp g] with u h g
  unfold fa24 at *
  intro x y; rw [Matrix.add_apply,map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h x y) (g x y))
lemma Capped.mul [fj: HFinite J] {u: (fixed ℝ)} {C: k.mat J L}
    (h: i.Capped t A) (g: i.Capped u C) (nonneg: 0 ≤ t) (nonneg' : 0 ≤ u) :
    i.Capped (t*u) (A*C) := by
  obtain ⟨j,K,X,Y,V,T,a,b,c,e,f⟩:=cbase24 i I J t
  obtain ⟨r,_,w⟩:=reindex_of_eventually ((rep_finite c).mp fj.out)
  obtain ⟨s,_,m⟩:=((rep_mat a b c).reidx r).exists_rep A
  obtain ⟨p,_,l⟩:=(rep_std s.stage Type).exists_rep L
  obtain ⟨q,_,n⟩:=(rep_mat (((a.reidx r).reidx s).reidx p) (((c.reidx r).reidx s).reidx p) l).exists_rep C
  obtain ⟨d,_,o⟩:=(rep_std q.stage ℝ).exists_rep u
  have a:=((((a.reidx r).reidx s).reidx p).reidx q).reidx d
  have b:=((((b.reidx r).reidx s).reidx p).reidx q).reidx d
  have c:=((((c.reidx r).reidx s).reidx p).reidx q).reidx d
  have e:=((((e.reidx r).reidx s).reidx p).reidx q).reidx d
  have f:=((((f.reidx r).reidx s).reidx p).reidx q).reidx d
  have l:=(l.reidx q).reidx d
  have m:=((m.reidx p).reidx q).reidx d
  have n:=n.reidx d
  let z i:=w (s (p (q (d i))))
  apply (cp24 a b l e (Lift.rep_map₂ (fun x y:ℝ => x*y) f o) (rep_mmul a b c l m n fj.out z)).mpr
  filter_upwards [(cp24 a b c e f m).mp h,(cp24 a c l e o n).mp g,
    (ple (rep_std _ (0:ℝ)) f).mp nonneg,(ple (rep_std _ (0:ℝ)) o).mp nonneg'] with u h g nonneg nonneg'
  letI:=z u
  unfold fa24 at *
  letI:= Fintype.ofFinite (Y (r (s (p (q (d u))))))
  intro x y; rw [Matrix.mul_apply,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg nonneg nonneg')
  intro j _; rw [map_mul,norm_mul]
  exact mul_le_mul (h x j) (g j y) (norm_nonneg _) nonneg
lemma Capped.mul₁ [HFinite J] {C: k.mat J L} (h: i.Capped 1 A) (g: i.Capped 1 C) :
    i.Capped 1 (A*C) := (mul_one (1:(fixed ℝ))) ▸ h.mul g (by simp) (by simp)
lemma Capped.one: i.Capped 1 (1: k.mat I I) := by
  classical
  obtain ⟨j,K,X,_,V,_,a,b,_,e,_⟩:=cbase24 i I I 1
  apply (cp24 a b b e (rep_std j (1:ℝ)) (rep_matrixOne a b)).mpr
  filter_upwards with u
  intro x y;unfold fa24
  rw [Matrix.one_apply]; split <;> simp
end Iris
variable [fi: HFinite I]
open Classical
instance instInvMat: Inv (k.mat I I) :=
  ⟨fun A => (wdRead (wdProof (wdPush (wdPush (wdPush wdBase (fun _ => Square.StationField) k (fun j _ _ => rep_std j StationField)) (fun _ => Type) I (fun j _ _ => rep_std j Type)) (fun η => Matrix η.2 η.2 η.1.2.K) A (fun _ _ h => rep_mat h.1.2 h.2 h.2)) (fun η => Finite η.1.2) fi.out (fun _ _ h => rep_finite h.1.2)) (fun η => Matrix η.1.1.2 η.1.1.2 η.1.1.1.2.K) (fun η => letI:= η.2; letI:= Fintype.ofFinite η.1.1.2; η.1.2⁻¹) (fun _ _ h => rep_mat h.1.1.2 h.1.2 h.1.2))⟩
variable {A B: k.mat I I}
private theorem iv24 {j:Stage} {K:Sample → StationField} {X:Sample → Type}
    {M:∀ i,Matrix (X i) (X i) (K i).K} (a:Rep j k K) (b:Rep j I X)
    (c:Rep j A M) (e:∀ i,Finite (X i)):
    Rep j A⁻¹ (fun i => letI:=e i;letI:=Fintype.ofFinite (X i);(M i)⁻¹):=
  rep_read _ _ _ _ _ _ _ (models_assumeProof _ _ _ _ fi.out _ (by exact e) (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) b) c))
private theorem ii24 (A B:k.mat I I):
    (Full A → A⁻¹*A=1) ∧ (B*A=1 → A*B=1) ∧ (B*A=1 → Full A ∧ A⁻¹=B) ∧
    (A⁻¹*A=1 → B⁻¹*B=1 → (B⁻¹*A⁻¹)*(A*B)=1) ∧ ((1:k.mat I I)*(1:k.mat I I)=1):=by
  obtain ⟨j,K,X,h,l⟩:=pair_rep_hy k I
  obtain ⟨r,_,f⟩:=reindex_of_eventually ((rep_finite l).mp fi.out)
  obtain ⟨s,M,m⟩:=(rep_mat (h.reidx r) (l.reidx r) (l.reidx r)).exists_rep A
  obtain ⟨t,N,n⟩:=(rep_mat ((h.reidx r).reidx s) ((l.reidx r).reidx s) ((l.reidx r).reidx s)).exists_rep B
  have a:=((h.reidx r).reidx s).reidx t
  have b:=((l.reidx r).reidx s).reidx t
  have c:=m.reidx t
  let e i:=f (s (t i))
  have v:=iv24 a b c e
  have o:=rep_matrixOne a b
  have w:=rep_fullCore a b c fi.out e
  have g:=(rep_mmul a b b b n c fi.out e).eq_iff o
  have u:=iv24 a b n e
  have l:=(rep_mmul a b b b v c fi.out e).eq_iff o
  have z:=(rep_mmul a b b b u n fi.out e).eq_iff o
  have y:=rep_mmul a b b b (rep_mmul a b b b u v fi.out e) (rep_mmul a b b b c n fi.out e) fi.out e
  refine ⟨fun h => ((rep_mmul a b b b v c fi.out e).eq_iff o).mpr ?_,
    fun h => ((rep_mmul a b b b c n fi.out e).eq_iff o).mpr ?_,
    fun h => (tr_and _ _ _ _ w (v.eq_iff n)).mpr ?_,
    fun h g => (y.eq_iff o).mpr ?_,((rep_mmul a b b b o o fi.out e).eq_iff o).mpr ?_⟩
  · filter_upwards [w.mp h] with i p
    letI:=e i
    letI:=Fintype.ofFinite (X (r (s (t i))))
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp p))
  · filter_upwards [g.mp h] with i p
    letI:=e i
    letI:=Fintype.ofFinite (X (r (s (t i))))
    exact mul_eq_one_comm.mp p
  · filter_upwards [g.mp h] with i p
    letI:=e i
    letI:=Fintype.ofFinite (X (r (s (t i))))
    exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr
      ⟨⟨_,_,mul_eq_one_comm.mp p,p⟩,rfl⟩,Matrix.inv_eq_left_inv p⟩
  · filter_upwards [l.mp h,z.mp g] with i p q
    letI:=e i
    letI:=Fintype.ofFinite (X (r (s (t i))))
    rw [mul_assoc,←mul_assoc _ (M (t i)),p]
    exact (congrArg (fun x => (N i)⁻¹*x) (one_mul (N i))).trans q
  · filter_upwards with i
    letI:=e i
    letI:=Fintype.ofFinite (X (r (s (t i))))
    exact one_mul _
lemma Full.inv_mul (h:Full A):A⁻¹*A=1:=(ii24 A A).1 h
lemma Full.mul_inv (h:Full A):A*A⁻¹=1:=(ii24 A A⁻¹).2.1 h.inv_mul
lemma linv_full (h:B*A=1):Full A ∧ A⁻¹=B:=(ii24 A B).2.2.1 h
lemma Full.inv_facts (h: Full A) : Full A⁻¹ ∧ A⁻¹⁻¹ = A:= linv_full h.mul_inv
lemma Full.prod_facts (h: Full A) (g: Full B) : Full (A*B) ∧ (A*B)⁻¹ = B⁻¹ * A⁻¹:= by
  have ha:= h.inv_mul
  have hb:= g.inv_mul
  apply linv_full
  exact (ii24 A B).2.2.2.1 ha hb
def Iris.Neutral (i: k.Iris) (A: k.mat I I) :=
  Full A ∧ i.Capped 1 A ∧ i.Capped 1 A⁻¹
namespace Iris
variable {i: k.Iris}
lemma Neutral.linv (h: B*A = 1) (g: i.Capped 1 A) (f: i.Capped 1 B) :
    i.Neutral A:= ⟨(linv_full h).1,g,(linv_full h).2.symm ▸ f⟩
lemma Neutral.one: i.Neutral (1: k.mat I I) := by
  refine Neutral.linv ?_ .one .one
  exact (ii24 (1:k.mat I I) 1).2.2.2.2
lemma Neutral.inv (h: i.Neutral A) : i.Neutral A⁻¹ :=
  .linv h.1.mul_inv h.2.2 h.2.1
lemma Neutral.mul (h: i.Neutral A) (g: i.Neutral B) : i.Neutral (A*B) :=
  ⟨(h.1.prod_facts g.1).1,h.2.1.mul₁ g.2.1,
    (h.1.prod_facts g.1).2.symm ▸ g.2.2.mul₁ h.2.2⟩
end Iris
def UnitAt (k: NF) (p: HPri) (A: k.mat I I) :=
  Full A ∧ k.IntegralAt p A ∧ k.IntegralAt p A⁻¹
omit fi in
lemma IntegralAt.capped {i: k.Iris} (h: k.IntegralAt i.p A) : i.Capped 1 A:= by
  obtain ⟨j,K,X,_,V,_,a,b,_,e,_⟩:=Iris.cbase24 i I I 1
  obtain ⟨r,_,m⟩:=(rep_mat a b b).exists_rep A
  have l:=a.reidx r
  have x:=b.reidx r
  have v:=e.reidx r
  apply (Iris.cp24 l x x v (rep_std _ (1:ℝ)) m).mpr
  have y:Tr r.stage (k.IntegralAt i.p A) _:=tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty l) (repPrime l v)) x) x) m)
  filter_upwards [y.mp h] with u h
  exact h (V (r u)).emb
lemma UnitAt.neutral {i: k.Iris} (h: k.UnitAt i.p A) : i.Neutral A :=
  ⟨h.1,h.2.1.capped,h.2.2.capped⟩
variable {p: HPri}
lemma UnitAt.linv (h: B*A = 1) (g: k.IntegralAt p A) (f: k.IntegralAt p B) :
    k.UnitAt p A:= ⟨(linv_full h).1,g,(linv_full h).2.symm ▸ f⟩
lemma UnitAt.inv (h: k.UnitAt p A) : k.UnitAt p A⁻¹ :=
  .linv h.1.mul_inv h.2.2 h.2.1
end OAI.NumberTheory.RankCircuits.Square.NF
end
end
-- OAI.NumberTheory.RankCircuits.Harp.Drive
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square NSA Growth Igneous
namespace Square.NF
variable {k: NF} {I J: Obj.{0}} [i: HFinite I] [HFinite J]
structure Audition (A: k.mat I I) : Prop where
  full: Full A
  mod: heightS.Mod (price A)
theorem Audition.mul {A B: k.mat I I} (a: Audition A) (b: Audition B) :
    Audition (A * B) := by
  exact ⟨(a.full.prod_facts b.full).1,Scale.Mod.of_between (a.mod.add b.mod) (price_nonneg _) (price_mul A B)⟩
theorem audition_pm (k: NF) (f: HPerm I) : Audition (k.pm f) :=
  ⟨k.full_pm f,by rw [k.price_pm]; exact heightS.mod_zero⟩
theorem audition_one (k: NF) : Audition (1: k.mat I I) := by
  rw [← k.pm_one]
  exact k.audition_pm _
theorem Clones.price_mod {F: k.mat I I → k.mat J J} (c: Clones F) {A}
    {g: Scale} (h: g.Mod (NF.price A)) : g.Mod (NF.price (F A)) := by
  exact Scale.Mod.of_between h (price_nonneg _) (c.price A)
theorem Clones.audition {F: k.mat I I → k.mat J J} (c: Clones F) {A}
    (h: Audition A) : Audition (F A) :=
  ⟨c.full h.full,c.price_mod h.mod⟩
theorem Audition.awaken {E: EC.Env} {A: ActorMat E} (h: Audition A) :
    Audition (awaken E A) := (awaken_clone E).audition h
end Square.NF
namespace Archive
open HX Arena
variable (z: Archive)
class Ukulele where
  packed: ActiveMat z.E → z.Z.carrier.End
  legal_packed: Legal packed
  packed_zero: packed 0 = 0
  packed_one: packed 1 = 1
  packed_add {A B} : heightS.Mod (NF.price A) → heightS.Mod (NF.price B) →
    packed (A+B) = packed A + packed B
  packed_mul {A B} : heightS.Mod (NF.price A) → heightS.Mod (NF.price B) →
    packed (A*B) = packed A * packed B
  packed_eq_ver {o: Obs z.main.G} {A} :
    Grow o.q.v hiSlot.mu o.unit.val →
    Much o.q.v (NF.price A / z.main.n) hiSlot.mu →
    ∀ x: z.Z.carrier.El o,
    packed A x = z.main.ver hiSlot (z.mainLift A) x
  pilotZ: ActiveMat z.E → z.Z.carrier.Aut
  legal_pilotZ: Legal pilotZ
  pilotZ_hom {A} : NF.Audition A → (pilotZ A).hom = packed A
export Ukulele (packed legal_packed packed_zero packed_one packed_add packed_mul
  packed_eq_ver pilotZ legal_pilotZ pilotZ_hom)
variable [z.Ukulele]
@[simp] theorem pilotZ_one: z.pilotZ 1 = 1:= by
  apply HX.Obj.Iso.hom_injective
  rw [z.pilotZ_hom (NF.audition_one _)]
  exact z.packed_one
theorem pilotZ_mul {A B: ActiveMat z.E} (a: NF.Audition A) (b: NF.Audition B) :
    z.pilotZ (A*B) = z.pilotZ A * z.pilotZ B:= by
  apply HX.Obj.Iso.hom_injective
  rw [HX.Obj.Iso.hom_mul,z.pilotZ_hom a,z.pilotZ_hom b,z.pilotZ_hom (a.mul b)]
  exact z.packed_mul a.mod b.mod
def driveAux (A: ActiveMat z.E) : z.Z.Aut:= z.Z.act (z.pilotZ A)
theorem legal_driveAux: Legal z.driveAux:=legal_fun fun W _ h =>
  (Arena.Obj.legal_act.map (legal_auto z.Z W)).app (z.legal_pilotZ.map h)
@[simp] theorem driveAux_one: z.driveAux 1 = 1:= by simp [driveAux]
theorem driveAux_mul {A B: ActiveMat z.E} (a: NF.Audition A) (b: NF.Audition B) :
    z.driveAux (A*B) = z.driveAux A * z.driveAux B:= by
  simp only [driveAux,z.pilotZ_mul a b]
  exact Arena.Obj.act_mul (V:= z.Z) _ _
def driveActor (A: ActorMat z.E) : z.Z.Aut:= z.driveAux (awaken z.E A)
theorem legal_driveActor: Legal z.driveActor:=legal_fun fun W _ h =>
  z.legal_driveAux.map (plot_read _ _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto _ W)) (legal_auto _ W))
      (legal_auto _ W)) h))
@[simp] theorem driveActor_one: z.driveActor 1 = 1:= by
  rw [driveActor,(awaken_clone z.E).one,driveAux_one]
theorem driveActor_mul {A B: ActorMat z.E} (a: NF.Audition A) (b: NF.Audition B) :
    z.driveActor (A*B) = z.driveActor A * z.driveActor B:= by
  rw [driveActor,(awaken_clone z.E).mul]
  exact z.driveAux_mul a.awaken b.awaken
end Archive
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Harp.Fare
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq EC Igneous Square
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
namespace Igneous.Rack
variable {E: Env} {r: Rack} {j: Job E}
theorem play_clear (u: r.Line j) {n: ℕ} {t: ℝ} (ht: 0 ≤ t)
    (h: ∀ p,(j.floatCost n t).Cost (u p)) :
    Clear (play u) (↑(Nat.card (r.Registry j) * E.purge n))
      (2*Real.log (Nat.card (r.Registry j)) + E.apron n + t) := by
  classical
  let:= Fintype.ofFinite (r.Actor j)
  rw [← soundboard_mat,← soundboard_den]
  exact (r.soundboard j).float_clear ht h
end Igneous.Rack
namespace Harp
variable (E: Env)
def pitchRange: (fixed ℝ) := hlog (hcard (Registry E))
theorem pitchRange_cost: 0 ≤ pitchRange E ∧ Much 2 (pitchRange E) (Q 600):= by
  change 0 ≤ Ramp.info (Registry E) ∧ Much 2 (Ramp.info (Registry E)) (Q 600)
  refine ⟨Ramp.info_nonneg _,?_⟩
  exact fun h => Q_gap (by decide:502<600) (Grow.trans (Grow.weaken h)
    (Grow.base_of_le (Much.abs_lt (Ramp.info_registry E)).le))
def tax (n: (fixed ℕ)) : (field E).K :=
  (field E).nn (hcard (Registry E) * purge E n)
def fare (n: (fixed ℕ)) (t: (fixed ℝ)) :=
  2 * pitchRange E + apron E n + t
variable {E}
private def b24 (F:∀ (r:Rack) (j:EC.Job E),ℕ→ℝ→ r.Line j→Prop) (n:fixed ℕ) (t:fixed ℝ) (u:Line E):=(readProp _ (fun η => F η.1.1.1.1.2 η.1.1.1.2 η.1.1.2 η.1.2 η.2) (push _ (fun η => η.1.1.1.2.ToneSpace η.1.1.2 → η.1.1.2.K) _ (push _ (fun _ => ℝ) _ (push _ (fun _ => ℕ) _ (push _ (fun _ => EC.Job E) _ (push _ (fun _ => Igneous.Rack) _ empty rack) (job E)) n) t) u))
def Billed (n: (fixed ℕ)) (t: (fixed ℝ)) (u: Line E) :=
  (readProp _ (fun η => ∀ p,(η.1.1.1.2.floatCost η.1.1.2 η.1.2).Cost (η.2 p)) (push _ (fun η => η.1.1.1.2.ToneSpace η.1.1.2 → η.1.1.2.K) _ (push _ (fun _ => ℝ) _ (push _ (fun _ => ℕ) _ (push _ (fun _ => EC.Job E) _ (push _ (fun _ => Igneous.Rack) _ empty rack) (job E)) n) t) u))
variable {n: (fixed ℕ)} {t: (fixed ℝ)} {u: Line E}
theorem Billed.mono (h: Billed n t u) {m: (fixed ℕ)} {s: (fixed ℝ)}
    (nm: n ≤ m) (ts: t ≤ s) : Billed m s u:= by
  revert h nm ts;refine (ask (ad (ad (ad (ad (ad (ae24 E) n) t) u) m) s) _).use ?_;rintro ⟨⟨⟨⟨⟨_,n⟩,t⟩,u⟩,m⟩,s⟩ h nm ts
  exact fun p => (h p).mono (Job.floatCost_mono _ nm ts)
open NSA.ShelfModel Filter
private lemma bt24 (F:∀ (r:Rack) (j:EC.Job E),ℕ→ℝ→ r.Line j→Prop) {j:Stage} {R:Sample→Rack} {B:Sample→EC.Job E} {N:Sample→ℕ} {T:Sample→ℝ}
    {U:∀ i,(R i).Line (B i)} (a:Rep j rack R) (b:Rep j (job E) B)
    (c:Rep j n N) (d:Rep j t T) (e:Rep j u U):
    Tr j (b24 F n t u) (fun i=>F (R i) (B i) (N i) (T i) (U i)):=
  tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) b) c) d) e)
private lemma ln24 (E:Env):Val (ae24 E) (Line E) (λ t=>t.1.2.Line t.2):=(im (ae24 E) (Line E)).val
private lemma tm24 (E:Env):Val (ae24 E) (ToneSpace E) (λ t=>t.1.2.ToneSpace t.2):=(im (ae24 E) (ToneSpace E)).val
private lemma fn24 (E:Env):Val (ae24 E) (field E) (λ t=>Igneous.Job.nf t.2):=by constructor;intro j s h;exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h.2)
set_option maxHeartbeats 340000 in
private lemma bmul24 (F:∀ (r:Rack) (j:EC.Job E),ℕ→ℝ→ r.Line j→Prop)
    (H:∀ (r:Rack) (j:EC.Job E) n m t s (x y:r.Line j), F r j n t x → F r j m s y → F r j (n+m) (t+s) (x*y)) (h: b24 F n t u) {m: (fixed ℕ)} {s: (fixed ℝ)} {v: Line E}
    (g: b24 F m s v) : b24 F (n+m) (t+s) (u*v) := by
  obtain ⟨j,z,w⟩:=(ad (ad (ad (ad (ad (ad (ae24 E) u ⟨_,ln24 E⟩) v ⟨_,prev (ln24 E)⟩) n ⟨_,constV⟩) m ⟨_,constV⟩) t ⟨_,constV⟩) s ⟨_,constV⟩).ok
  have i:=(tm24 E).get w.1.1.1.1.1.1
  have k:=(fn24 E).get w.1.1.1.1.1.1
  have l:=NF.rep_K k
  rcases w with ⟨⟨⟨⟨⟨⟨⟨⟨_,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩,q⟩,r⟩
  have y:=(bt24 F a b e q c).mp h
  have x:=(bt24 F a b f r d).mp g
  apply (bt24 F (u:=u*v) a b (Lift.rep_map₂ (·+·) e f) (Lift.rep_map₂ (·+·) q r)
    (opack_rep _ _ _ _ _ (fun j p => (z j).1.1.1.1.1.2 p * (z j).1.1.1.1.2 p) i l (fun p o _ hp =>
       NF.rep_fieldMul (k.reidx o) (rep_ieval (i.reidx o) (l.reidx o) (c.reidx o) hp)
         (rep_ieval (i.reidx o) (l.reidx o) (d.reidx o) hp)))).mpr
  filter_upwards [y,x] with j h g
  exact H _ _ _ _ _ _ _ _ h g
theorem Billed.mul (h:Billed n t u) {m:fixed ℕ} {s:fixed ℝ} {v:Line E}
    (g:Billed m s v):Billed (n+m) (t+s) (u*v):=by
  refine bmul24 (fun _ j n t u=>∀ p,(j.floatCost n t).Cost (u p)) ?_ h g
  intro r j n m t s x y h g p;rw [Job.floatCost_add];exact (h p).mul (g p)
theorem Billed.clears (h: Billed n t u) (ht: 0 ≤ t) :
    NF.Clears (play u) (tax E n) (fare E n t) := by
  revert h ht;refine (ask (ad (ad (ad (ae24 E) n) t) u) _).use ?_;rintro ⟨⟨⟨_,n⟩,t⟩,u⟩ h ht;exact Rack.play_clear u ht h
theorem Billed.awake (h: Billed n t u) (ht: 0 ≤ t) :
    NF.Clears (awaken E (play u)) (tax E n) (fare E n t) :=
  (awaken_clone E).clears (h.clears ht)
def Shielded (n: (fixed ℕ)) (t: (fixed ℝ)) (u: Line E) := ∀ p,Ward E n t (u p)
theorem Shielded.ringing (h: Shielded n t u) : Ringing u:= fun p => (h p).ne
theorem Shielded.billed (h: Shielded n t u) : Billed n t u:= by
  revert h;refine (ask (ad (ad (ad (ae24 E) n) t) u) _).use ?_;rintro ⟨⟨⟨_,n⟩,t⟩,u⟩ h;exact fun p => (h p).cost
theorem Shielded.mono (h: Shielded n t u) {m: (fixed ℕ)} {s: (fixed ℝ)}
    (nm: n ≤ m) (ts: t ≤ s) : Shielded m s u :=
  fun p => (h p).mono nm ts
theorem Shielded.mul (h: Shielded n t u) {m: (fixed ℕ)} {s: (fixed ℝ)} {v: Line E}
    (g: Shielded m s v) : Shielded (n+m) (t+s) (u*v) :=
  fun p => by rw [NF.row_mul]; exact (h p).mul (g p)
end Harp
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Lantern.Perusal
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Igneous
open NSA
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
namespace Rack
variable {r: Rack} {E: EC.Env} {j: EC.Job E}
abbrev Ear (r: Rack) (j: EC.Job E) := Radio.Reel r j
def hitEar: Equiv.Perm (r.Packet j) →* Equiv.Perm (r.Ear j) :=
  (Radio.repeater r j).comp ((Radio.encode r j).comp (Radio.feed r j))
def seen (a: r.Actor j) : r.Ear j:= (observe a.2).2
def satActor (b: r.Tile) (ρ: r.Registry j) (d: Radio.Dirt r) (ω: r.Ear j) :
    r.Actor j :=
  (b,packCell ρ (d,ω))
@[simp] theorem seen_satActor (b: r.Tile) (ρ: r.Registry j) (d ω) :
    seen (satActor b ρ d ω) = ω :=
  congrArg Prod.snd (observe_packCell ρ (d,ω))
def stationSeat (r: Rack) (j: EC.Job E) :
    (r.Tile × r.Registry j × Radio.Dirt r × r.Ear j) ≃ r.Actor j where
  toFun:= fun (b,ρ,d,ω) => satActor b ρ d ω
  invFun:= fun a => (a.1,a.2.1,observe a.2)
  left_inv:= by
    rintro ⟨b,ρ,d,ω⟩
    change (b,(packCell ρ (d,ω)).1,observe (packCell ρ (d,ω))) = (b,ρ,d,ω)
    exact Prod.ext rfl (Prod.ext (fst_packCell ρ (d,ω)) (observe_packCell ρ (d,ω)))
  right_inv:= fun a => Prod.ext rfl (packCell_observe _)
end Rack
abbrev Ear (E: EC.Env) := Radio.Reel E
variable {E: EC.Env} {B: Obj.{0}}
abbrev hitEar (p: HPerm (Packet E)) := Radio.hear p
theorem hitEar_mul (p q: HPerm (Packet E)) :
    hitEar (p*q) = hitEar p * hitEar q:= by
  refine (ask (ad (ad (ae24 E) p) q) _).use ?_;rintro ⟨⟨_,p⟩,q⟩;exact map_mul Rack.hitEar p q
@[simp] theorem hitEar_one: hitEar (1: HPerm (Packet E)) = 1:= by
  exact (ask (ae24 E) _).use fun _ => map_one Rack.hitEar
theorem hitEar_inv (p: HPerm (Packet E)) :
    hitEar p⁻¹ = (hitEar p)⁻¹:= by refine (ask (ad (ae24 E) p) _).use ?_;rintro ⟨_,p⟩;exact map_inv Rack.hitEar p
def seen (a: Actor E) : Ear E:= (by refine (im (ad (ae24 E) a) _).pick ?_;rintro ⟨_,a⟩;exact Rack.seen a)
theorem seen_actorShift (a: Actor E) (x: Stroke E) :
    seen (actorShift x a) = hitEar (advance (x (ifst a))) (seen a) := by
  refine (ask (ad (ad (ae24 E) a) x) _).use ?_;rintro ⟨⟨_,a⟩,x⟩
  exact congrArg (fun p => p.2) (Rack.observe_cellShift (x a.1) a.2)
theorem seen_moveActor (a: Actor E) (s: Move) :
    seen (moveActor E s a) = hitEar (movePacket E s (ifst a)) (seen a) := by
  refine (ask (ad (ad (ae24 E) a) s) _).use ?_;rintro ⟨⟨_,a⟩,s⟩
  exact congrArg (fun p => p.2) (Rack.observe_paintCell (s.paint a.1) a.2)
def satActor (b: Tile) (ρ: Registry E) (d: Radio.Dirt) (ω: Ear E) :
    Actor E :=
  (by refine (im (ad (ad (ad (ad (ae24 E) b) ρ) d) ω) _).pick ?_;rintro ⟨⟨⟨⟨_,b⟩,ρ⟩,d⟩,ω⟩;exact Rack.satActor b ρ d ω)
@[simp] theorem seen_satActor (b: Tile) (ρ: Registry E) (d ω) :
    seen (satActor b ρ d ω) = ω:= by
  refine (ask (ad (ad (ad (ad (ae24 E) b) ρ) d) ω) _).use ?_;rintro ⟨⟨⟨⟨_,b⟩,ρ⟩,d⟩,ω⟩;exact Rack.seen_satActor ..
example: Nonempty (Ear E) := inferInstance
def letterbook (E: EC.Env) : Arr (Packet E) (Letters E):= opack letters
def codon (E: EC.Env) : Arr (Packet E) (ProdObj (Marks E) (Bits E)) :=
  opack fun p => ipair (marks p) (bits p)
theorem letterbook_apply (p: Packet E) : letterbook E p = letters p:=by
  apply opack_apply;exact legal_fun fun W _ h => (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
    (legal_auto rack W)) (legal_auto (job E) W)) h))
theorem codon_apply (p: Packet E) : codon E p = ipair (marks p) (bits p) :=by
  apply opack_apply;exact legal_fun fun W _ h => (legal_ipair.map (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
    (legal_auto rack W)) (legal_auto (job E) W)) h))).app (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
    (legal_auto rack W)) (legal_auto (job E) W)) h))
end Igneous
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Reel.Into
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous
open NSA Growth
open HX
variable (z: Archive)
def into: z.Zg.Pt → z.High.Pt:= fun x => x
theorem legal_into: Legal z.into:=legal_fun fun _ _ h => h
theorem embeds_into: Arena.Embeds z.into :=
  ⟨fun _ _ => rfl,fun _ _ h => h,fun _ => rfl⟩
end OAI.NumberTheory.RankCircuits.Archive
end
end
-- OAI.NumberTheory.RankCircuits.Tunnel.DeckMass
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Igneous Square HX
namespace Square.Station
variable (c: Station) {s: Slot}
theorem dim_X {s} (hs: c.Live s) : (c.X s).dim = c.G.res s.mu :=
  c.dim_V hs.mu
theorem volumeUnit_X_eq_dim (hs: s.Good c.u) : (c.X s).volumeUnit = (c.X s).dim :=
  (c.X s).volumeUnit_eq (by
    rw [c.dim_X (c.live hs.1)]
    have g:=c.ur.trans c.rG
    have m:c.u.Mod s.mu:=hs.1.2.2.mul (c.u.mod_one.of_between s.ell_pos.le s.ell_lt.le)
    have n:c.u.Mod s.mu⁻¹:=by
      rw [Slot.mu,mul_inv]
      exact hs.2.1.mul hs.2.2
    have e:1≤c.G.v:=one_le_two.trans c.G.two_le
    apply (Scale.res_le_iff (c.G.mod_one.of_between (inv_nonneg.mpr c.G.v_pos.le)
      (inv_le_one_of_one_le₀ e)) (m.mono g.le)).mpr
    apply AlmostLE.of_le
    rw [inv_le_comm₀ c.G.v_pos s.mu_pos]
    exact le_of_not_gt fun h => g.not_ge (n.of_between c.G.v_pos.le h.le))
theorem volumeUnit_X (hs: s.Good c.u) : (c.X s).volumeUnit = c.G.res s.mu :=
  (c.volumeUnit_X_eq_dim hs).trans (c.dim_X (c.live hs.1))
end Square.Station
namespace Archive
variable (z: Archive)
theorem unit_Z: z.Z.unit = z.main.G.res hiSlot.mu :=
  z.main.volumeUnit_X z.main_slots
@[simp] theorem mass_Z: z.Z.mass = 1 :=
  HX.Obj.mass_volView _ _ (z.main.volumeUnit_X_eq_dim z.main_slots)
theorem unit_Zg: z.Zg.unit = z.main.G.res hiSlot.mu:= z.unit_Z
@[simp] theorem mass_Zg: z.Zg.mass = 1 :=
  HX.Obj.mass_volView _ _ (z.main.volumeUnit_X_eq_dim z.main_slots)
variable {s: Slot}
theorem unit_stageView (hs: s.Good z.main.u) : (z.stageView s).unit = z.main.G.res s.mu :=
  z.main.volumeUnit_X hs
theorem mass_stageView (hs: s.Good z.main.u) : (z.stageView s).mass = 1 :=
  HX.Obj.mass_volView _ _ (z.main.volumeUnit_X_eq_dim hs)
theorem unit_High: z.High.unit = z.main.G.res hiSlot.mu:= z.unit_stageView z.main_slots
@[simp] theorem mass_High: z.High.mass = 1:= z.mass_stageView z.main_slots
end Archive
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Crystal.Seal
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA
open Growth ScaleSeq Square
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
open NSA.ShelfModel Filter
abbrev Irises (E: EC.Env) := (field E).irises
abbrev Iris (E: EC.Env) := (field E).Iris
abbrev Roving (E: EC.Env) := Arr (Irises E) (ActorMat E)
variable {E: EC.Env} {I J: Obj.{0}}
def Poised (p: HPrime) (u: Roving E) :=
  ∀ i: Iris E,i.p = p → i.Neutral (u i)
def Lacquer (E: EC.Env) (A: (field E).mat I I) :=
  ∃ d: (fixed ℕ),NF.Clears A ((field E).nn d) sealCost ∧
    ∀ p: HPrime,TestPrime E p → ¬ p.nat ∣ d
def harborSize:= hnceil (Q 100000000)
def Harbor (E: EC.Env) (p: HPrime) :=
  TestPrime E p ∧ p.nat ≤ harborSize
def Varnish (E: EC.Env) [HFinite I] (A: (field E).mat I I) :=
  Lacquer E A ∧ NF.Full A ∧ ∀ p,Harbor E p → (field E).UnitAt p A
def Seal (p: HPrime) (u: Roving E) (A B: ActorMat E) :=
  Varnish E A ∧ Varnish E B ∧
  (∀ i: Iris E,i.p = p → i.Capped (p.num⁻¹ ^ sealDepth) (B * u i - A))
variable [HFinite I] [HFinite J]
theorem Lacquer.clone {A: (field E).mat I I} (h: Lacquer E A)
    {F: (field E).mat I I → (field E).mat J J} (hf: NF.Clones F) :
    Lacquer E (F A) := by
  obtain ⟨d,g,n⟩ := h; exact ⟨d,hf.clears g,n⟩
open Square.NF
private theorem rv24 {k:NF} {P I:Obj.{0}} [m:HFinite I]
    (u v:Arr P (k.mat I I)) (i:P):
    (u*v) i=u i*v i ∧ IsInternal (fun z:P => (u z)⁻¹):=by
  classical
  suffices ((u*v) i=u i*v i ∧ ∃ w:Arr P (k.mat I I),∀ z,(u z)⁻¹=w z) by
    obtain ⟨a,w,h⟩:=this;exact ⟨a,w,funext h⟩
  obtain ⟨j,K,X,h,l⟩:=pair_rep_hy k I
  obtain ⟨r,_,f⟩:=reindex_of_eventually ((rep_finite l).mp m.out)
  obtain ⟨s,T,t⟩:=(rep_std r.stage Type).exists_rep P
  have a:=(h.reidx r).reidx s
  have b:=(l.reidx r).reidx s
  have y:=rep_arr t (rep_mat a b b)
  obtain ⟨q,U,g⟩:=y.exists_rep u
  have a:=a.reidx q
  have b:=b.reidx q
  have t:=t.reidx q
  let e i:=f (s (q i))
  constructor
  · obtain ⟨d,V,n⟩:=(y.reidx q).exists_rep v
    obtain ⟨p,_,o⟩:=(t.reidx d).exists_rep i
    have a:=(a.reidx d).reidx p
    have b:=(b.reidx d).reidx p
    have t:=(t.reidx d).reidx p
    have g:=(g.reidx d).reidx p
    have n:=n.reidx p
    let l i:=e (d (p i))
    have w:Rep p.stage (u*v) (fun i x => letI:=l i;letI:=Fintype.ofFinite (X (r (s (q (d (p i))))));U (d (p i)) x*V (p i) x):=
      rep_read _ _ _ _ _ _ _ (models_assumeProof _ _ _ _ m.out _ (by exact l) (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) t) b) g) n))
    have r:=rep_mat a b b
    exact (rep_ieval t r w o).unique (rep_mmul a b b b (rep_ieval t r g o) (rep_ieval t r n o) m.out l)
  · have p:Tr q.stage (∃ w:Arr P (k.mat I I),∀ z,(u z)⁻¹=w z)
        (fun i => ∃ w:T (q i) → Matrix (X (r (s (q i)))) (X (r (s (q i)))) (K (r (s (q i)))).K,∀ z, (letI:=e i;letI:=Fintype.ofFinite (X (r (s (q i))));(U i z)⁻¹)=w z):=by
      refine tr_ex _ _ _ _ (y.reidx q) fun _ d _ n => tr_all _ _ _ _ (t.reidx d) fun _ p _ o => ?_
      have a:=(a.reidx d).reidx p
      have b:=(b.reidx d).reidx p
      have t:=(t.reidx d).reidx p
      have r:=rep_mat a b b
      exact (NF.iv24 a b (rep_ieval t r ((g.reidx d).reidx p) o) (fun i => e (d (p i)))).eq_iff
        (rep_ieval t r (n.reidx p) o)
    apply p.mpr;filter_upwards with i
    letI:=e i
    letI:=Fintype.ofFinite (X (r (s (q i))))
    exact ⟨fun z => (U i z)⁻¹,fun _ => rfl⟩
lemma roving_one (i: Iris E) : (1: Roving E) i = 1:=iconst_apply _ _
lemma roving_mul (u v: Roving E) (i: Iris E) :
    (u*v) i = u i * v i:=(rv24 u v i).1
def counter (u: Roving E) : Roving E:= opack fun i => (u i)⁻¹
lemma counter_apply (u: Roving E) (i) : counter u i = (u i)⁻¹:=(rv24 u u i).2.opack_apply i
namespace Poised
variable {p: HPrime} {u v: Roving E}
lemma one (E p) : Poised p (1: Roving E) := fun i _ => by rw [roving_one]; exact .one
lemma mul (h: Poised p u) (g: Poised p v) : Poised p (u*v) :=
  fun i e => by rw [roving_mul]; exact (h i e).mul (g i e)
lemma counter' (h: Poised p u) : Poised p (counter u) :=
  fun i e => by rw [counter_apply]; exact (h i e).inv
end Poised
end OAI.NumberTheory.RankCircuits.Igneous
namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
variable {k: NF} {I J: Obj.{0}} [HFinite I] [HFinite J] {i: k.Iris}
  {F: k.mat I I → k.mat J J} {A: k.mat I I}
lemma Clones.capped (h: Clones F) {t} (ht: 0 ≤ t) (g: i.Capped t A) :
    i.Capped t (F A) := by
  intro x y
  rcases h.entry A x y with e | ⟨u,v,e⟩
  · rw [e]
    obtain ⟨j,_,_,_,_,_,a,_,_,v,f⟩:=Iris.cbase24 i J J t
    apply (ple (irAbs a v (rep_fieldZero a)) f).mpr
    filter_upwards [(ple (rep_std j (0:ℝ)) f).mp ht] with u h
    simpa [fa24] using h
  · rw [e]; exact g u v
lemma Clones.neutral (h: Clones F) (g: i.Neutral A) : i.Neutral (F A) :=
  .linv (by rw [←h.mul,g.1.inv_mul,h.one]) (h.capped zero_le_one g.2.1)
    (h.capped zero_le_one g.2.2)
end OAI.NumberTheory.RankCircuits.Square.NF
end
end
-- OAI.NumberTheory.RankCircuits.Harp.DrivePerm
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square NSA Growth Igneous
variable (z: Archive) [z.Ukulele]
def permAux (f: HPerm (Active z.E)) : z.Z.Aut:= z.driveAux (z.k.pm f)
theorem legal_permAux: Legal z.permAux:=legal_fun fun W _ h =>
  z.legal_driveAux.map (plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto z.k W))
      (legal_auto (Active z.E) W)) h))
@[simp] theorem permAux_one: z.permAux 1 = 1:= by
  rw [permAux,NF.pm_one,driveAux_one]
theorem permAux_mul (f g) : z.permAux (f*g) = z.permAux f * z.permAux g:= by
  rw [permAux,NF.pm_mul]
  exact z.driveAux_mul (NF.audition_pm ..) (NF.audition_pm ..)
theorem permAux_inv (f) : z.permAux f⁻¹ = (z.permAux f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← permAux_mul,inv_mul_cancel,permAux_one])
def permActor (f: HPerm (Actor z.E)) : z.Z.Aut:= z.driveActor (z.k.pm f)
theorem legal_permActor: Legal z.permActor:=legal_fun fun W _ h =>
  z.legal_driveActor.map (plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto z.k W))
      (legal_auto (Actor z.E) W)) h))
@[simp] theorem permActor_one: z.permActor 1 = 1:= by
  rw [permActor,NF.pm_one,driveActor_one]
theorem permActor_mul (f g) : z.permActor (f*g) = z.permActor f * z.permActor g:= by
  rw [permActor,NF.pm_mul]
  exact z.driveActor_mul (NF.audition_pm ..) (NF.audition_pm ..)
theorem permActor_inv (f) : z.permActor f⁻¹ = (z.permActor f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← permActor_mul,inv_mul_cancel,permActor_one])
theorem permActor_eq (f) : z.permActor f = z.permAux (pprod f 1) :=
  congrArg z.driveAux (z.k.strand_pm _ f)
def motion (s: Move) := z.permActor (moveActor z.E s)
theorem legal_motion: Legal z.motion:=legal_fun fun W _ h =>
  z.legal_permActor.map (plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto rack W))
      (legal_auto (job z.E) W)) h))
@[simp] theorem motion_one: z.motion 1 = 1:= by simp [motion,moveActor_one]
theorem motion_mul (s t) : z.motion (s*t) = z.motion s * z.motion t:= by
  simp [motion,moveActor_mul,permActor_mul]
theorem motion_inv (s) : z.motion s⁻¹ = (z.motion s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← motion_mul,inv_mul_cancel,motion_one])
end OAI.NumberTheory.RankCircuits.Archive
end
end
-- OAI.NumberTheory.RankCircuits.Harp.Gleam
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square NSA EC Igneous
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
namespace Igneous.Rack
theorem play_test {E: Env} {r: Rack} {j: Job E} {p: Nat.Primes}
    (u: r.Line j) (hp: j.Test p) (σ: FinEmb j.K p) {t: ℝ}
    (h: ∀ x,‖σ (u x)‖ ≤ t) (a b) :
    ‖σ (play u a b)‖ ≤ t:= by
  classical
  let:= Fintype.ofFinite (r.Actor j)
  rw [← soundboard_mat]
  refine (r.soundboard j).finEmb_of_relPrime σ ?_ h _ _
  rw [soundboard_den,Registry,Nat.card_fun,Nat.card_eq_fintype_card (α:= Grid j.d),Grid.card]
  exact (((E.clean_coprime hp.1).pow_right j.k).pow_right _).pow_right _
end Igneous.Rack
namespace Harp
variable {E: Env}
private def mu24 {k:NF} {I:Obj.{0}} (p:HPrime) (u:Arr I k.K):Prop:=(readProp _ (fun η => ∀ (σ: FinEmb η.1.1.1.2.K η.1.1.2) x,‖σ (η.2 x)‖ = 1) (push _ (fun η => η.2 → η.1.1.2.K) _ (push _ (fun _ => Type) _ (push _ (fun _ => Nat.Primes) _ (push _ (fun _ => Square.StationField) _ empty k) p) I) u))

open NSA.ShelfModel Filter
private lemma mt24 {j:Stage} {k:NF} {p:HPrime} {I:Obj.{0}} {u:Arr I k.K}
    {K:Sample→StationField} {P:Sample→Nat.Primes} {A:Sample→Type} {U:∀ i,A i→(K i).K}
    (a:Rep j k K) (b:Rep j p P) (c:Rep j I A) (d:Rep j u U):
    Tr j (mu24 p u) (fun i=>∀ (σ:FinEmb (K i).K (P i)) x,‖σ (U i x)‖=1):=
  tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) b) c) d)
private theorem muOps24 {k:NF} {I:Obj.{0}} {p:HPrime} {u v:Arr I k.K}
    (h:mu24 p u) (g:mu24 p v):mu24 p u⁻¹ ∧ mu24 p (u*v) ∧ mu24 p (u/v):=by
  obtain ⟨j,K,P,a,b⟩:=pair_rep_hy k p
  obtain ⟨r,A,c⟩:=(rep_std j Type).exists_rep I
  have q:=rep_arr c (NF.rep_K (a.reidx r))
  obtain ⟨s,U,d⟩:=q.exists_rep u
  obtain ⟨t,V,e⟩:=(q.reidx s).exists_rep v
  have k':=a.reidx (r.comp (s.comp t))
  have p':=b.reidx (r.comp (s.comp t))
  have i:=c.reidx (s.comp t)
  have l:=NF.rep_K k'
  have f:=(mt24 k' p' i (d.reidx t)).mp h
  have g':=(mt24 k' p' i e).mp g
  refine ⟨?_,?_,?_⟩
  · apply (mt24 (u:=u⁻¹) k' p' i (opack_rep _ _ _ _ _ (fun j x=>(U (t j) x)⁻¹) i l
      (fun _ w _ z => NF.rep_fieldInv (k'.reidx w)
        (rep_ieval (i.reidx w) (l.reidx w) (d.reidx (t.comp w)) z)))).mpr
    filter_upwards [f,g'] with j a b
    intro σ x;erw [map_inv₀,norm_inv,a,inv_one]
  · apply (mt24 (u:=u*v) k' p' i (opack_rep _ _ _ _ _ (fun j x=>U (t j) x*V j x) i l
      (fun _ w _ z => NF.rep_fieldMul (k'.reidx w)
        (rep_ieval (i.reidx w) (l.reidx w) (d.reidx (t.comp w)) z)
        (rep_ieval (i.reidx w) (l.reidx w) (e.reidx w) z)))).mpr
    filter_upwards [f,g'] with j a b
    intro σ x;erw [map_mul,norm_mul,a,b,mul_one]
  · apply (mt24 (u:=u/v) k' p' i (opack_rep _ _ _ _ _ (fun j x=>U (t j) x/V j x) i l
      (fun _ w _ z => NF.rep_fieldDiv (k'.reidx w)
        (rep_ieval (i.reidx w) (l.reidx w) (d.reidx (t.comp w)) z)
        (rep_ieval (i.reidx w) (l.reidx w) (e.reidx w) z)))).mpr
    filter_upwards [f,g'] with j a b
    intro σ x;erw [map_div₀,norm_div,a,b,div_one]
def Gleams (p:HPrime) (u:Line E):=Ringing u ∧ mu24 p u
variable {p: HPrime} {u: Line E}
theorem Gleams.ringing (h: Gleams p u) : Ringing u:= h.1
theorem Gleams.inv (h: Gleams p u) : Gleams p u⁻¹:= by
  exact ⟨h.ringing.inv,(muOps24 h.2 h.2).1⟩
theorem Gleams.mul (h:Gleams p u) {v:Line E} (g:Gleams p v):Gleams p (u*v):=
  ⟨h.ringing.mul g.ringing,(muOps24 h.2 g.2).2.1⟩
theorem Gleams.div (h:Gleams p u) {v:Line E} (g:Gleams p v):Gleams p (u/v):=
  ⟨h.ringing.div g.ringing,(muOps24 h.2 g.2).2.2⟩
theorem Shielded.gleams {n t} (h: Shielded n t u) (hp: TestPrime E p) : Gleams p u:= by
  refine ⟨h.ringing,?_⟩
  revert h hp;refine (ask (ad (ad (ad (ad (ae24 E) n) t) u) p) _).use ?_;rintro ⟨⟨⟨⟨_,n⟩,t⟩,u⟩,p⟩ h hp σ x;exact (h x).unit hp σ
theorem Gleams.integral (h: Gleams p u) (hp: TestPrime E p) :
    (field E).IntegralAt p (play u) := by
  have a:=h.2;revert a hp;refine (ask (ad (ad (ae24 E) p) u) _).use ?_;rintro ⟨⟨_,p⟩,u⟩ hp h
  intro σ a b
  exact Rack.play_test u hp σ (fun x => (h σ x).le) a b
end Harp
private def ci24 {k:NF} (p:HPrime) (x:k.K):Prop:=
  readProp _ (fun t=>∀ σ:FinEmb t.1.1.2.K t.1.2,‖σ t.2‖≤1)
    (push _ (fun t=>t.1.2.K) _ (push _ (fun _=>Nat.Primes) _ (push _ (fun _=>StationField) _ empty k) p) x)
private lemma cia24 {k:NF} {p:HPrime} {I:Obj.{0}} {A:k.mat I I}:
    k.IntegralAt p A ↔ ∀ i j,ci24 p (A i j):=by
  refine (ask (ad (ad (ad (ad start k) p) I) A) _).use ?_; rintro ⟨⟨⟨⟨_,k⟩,p⟩,I⟩,A⟩
  exact ⟨fun h i j σ=>h σ i j,fun g σ i j=>g i j σ⟩
private lemma ciz24 (k:NF) (p:HPrime):ci24 p (0:k.K):=by
  refine (ask (ad (ad start k) p) _).use ?_; rintro ⟨⟨_,k⟩,p⟩ σ;rw [map_zero,norm_zero];exact zero_le_one
theorem Square.NF.Clones.preservesIntegralAt {k: NF} {p: HPrime}
    {I J: Obj.{0}} [HFinite I] [HFinite J] {F: k.mat I I → k.mat J J} (h: NF.Clones F)
    {A} (g: k.IntegralAt p A) : k.IntegralAt p (F A) := by
  apply cia24.mpr;intro i j
  rcases h.entry A i j with z | ⟨a,b,t⟩
  · rw [z];exact ciz24 _ _
  rw [t];exact cia24.mp g a b
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Tunnel.Cast
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth
variable {g: Scale} {E: EC.Env}
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
private abbrev pf24 (E:EC.Env):=ProdObj Tile (ProdObj (Registry E) (ProdObj Radio.Dirt (Ear E)))
private def seat24 (E:EC.Env):Arr (pf24 E) (Actor E):=by
  refine (im (ae24 E) _).pick ?_;rintro ⟨⟨_,r⟩,j⟩;exact (Rack.stationSeat r j).toFun
private def unseat24 (E:EC.Env):Arr (Actor E) (pf24 E):=by
  refine (im (ae24 E) _).pick ?_;rintro ⟨⟨_,r⟩,j⟩;exact (Rack.stationSeat r j).symm.toFun
private theorem sb24 (E:EC.Env):Function.Bijective (seat24 E):=by
  suffices h:Function.LeftInverse (unseat24 E) (seat24 E) ∧ Function.LeftInverse (seat24 E) (unseat24 E) from
    ⟨h.1.injective,h.2.surjective⟩
  constructor <;> intro x <;> refine (ask (ad (ae24 E) x) _).use ?_ <;> rintro ⟨⟨⟨_,r⟩,j⟩,x⟩
  · exact (Rack.stationSeat r j).symm_apply_apply x
  · exact (Rack.stationSeat r j).apply_symm_apply x
private theorem se24 (b:Tile) (ρ:Registry E) (d:Radio.Dirt) (w:Ear E):
    seat24 E (ipair b (ipair ρ (ipair d w)))=satActor b ρ d w:=by
  refine (ask (ad (ad (ad (ad (ae24 E) b) ρ) d) w) _).use ?_;rintro ⟨⟨⟨⟨_,b⟩,ρ⟩,d⟩,w⟩;rfl
private theorem sa24:Legal (@satActor E):=by
  change Legal (fun b ρ d w => satActor (E:=E) b ρ d w)
  simp_rw [← se24]
  exact legal_fun fun _ _ a => plot_fun fun _ s _ b => plot_fun fun _ t _ c =>
    plot_fun fun W u _ d => (legal_ieval_const (seat24 E)).map
      ((legal_ipair.map (((a.reindex s).reindex t).reindex u)).app
        ((legal_ipair.map ((b.reindex t).reindex u)).app ((legal_ipair.map (c.reindex u)).app d)))
private theorem cv24 {I:Obj.{0}} [Testable I] [HFinite I] [Nonempty I]:
    Legal (@ravg g I _ _):=
  (((legal_ravg.app (legal_auto I)).app (fun _ => plot_proof fun _ => (inferInstance:Testable I))).app
    (fun _ => plot_proof fun _ => (inferInstance:HFinite I))).app (fun _ => plot_proof fun _ => (inferInstance:Nonempty I))
theorem ravg_actor (f: Actor E → g.R) (l: Legal f) :
    ravg f = ravg fun b => ravg fun ρ => ravg fun d => ravg fun ω => f (satActor b ρ d ω) := by
  let k:=seat24 E
  rw [← ravg_reindex.{0,0} k (legal_ieval_const k) (sb24 E) l]
  rw [ravg_prod.{0,0}]
  rotate_left
  · exact legal_fun fun _ _ i => l.map ((legal_ieval_const k).map i)
  apply congrArg ravg; funext b
  rw [ravg_prod.{0,0}]
  rotate_left
  · exact legal_fun fun W _ i => l.map ((legal_ieval_const k).map ((legal_ipair.map (legal_auto b W)).app i))
  apply congrArg ravg; funext ρ
  rw [ravg_prod.{0,0}]
  rotate_left
  · exact legal_fun fun W _ i => l.map ((legal_ieval_const k).map ((legal_ipair.map
      (legal_auto b W)).app ((legal_ipair.map (legal_auto ρ W)).app i)))
  apply congrArg ravg; funext d
  apply congrArg ravg; funext ω
  rw [show k _ = _ from se24 b ρ d ω]
@[simp] theorem satActor_fst (b: Tile) (ρ: Registry E) (d ω) :
    ifst (satActor b ρ d ω) = b:=by refine (ask (ad (ad (ad (ad (ae24 E) b) ρ) d) ω) _).use ?_;rintro ⟨⟨⟨⟨_,b⟩,ρ⟩,d⟩,ω⟩;rfl
theorem ravg_seen (f: Tile → Ear E → g.R) (l: Legal f) :
    (ravg fun a: Actor E => f (ifst a) (seen a)) =
      ravg fun b => ravg fun ω => f b ω:= by
  rw [ravg_actor]
  · simp only [satActor_fst,seen_satActor,ravg_const]
  exact legal_fun fun W _ i => (l.map (legal_ifst.map i)).app (plot_read _ _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto rack W))
      (legal_auto (job E) W)) i))
theorem tiny_actor (f: Actor E → g.R) {a: Scale}
    (h: ∀ b ρ d,a.Tiny (ravg fun ω => f (satActor b ρ d ω)).val)
    (ag: a ≤ g:= by assumption) (l: Legal f:= by assumption) : a.Tiny (ravg f).val:= by
  rw [ravg_actor _ l]
  refine ravg_tiny (fun b => ravg_tiny (fun ρ => ravg_tiny (h b ρ) ag ?_) ag ?_) ag ?_
  · exact legal_fun fun W _ p => cv24.map (plot_fun fun F r _ q =>
      l.map ((((sa24.map (legal_auto b F)).app (legal_auto ρ F)).app (p.reindex r)).app q))
  · exact legal_fun fun _ _ p => cv24.map (plot_fun fun _ r _ q =>
      cv24.map (plot_fun fun F s _ t => l.map ((((sa24.map (legal_auto b F)).app
        ((p.reindex r).reindex s)).app (q.reindex s)).app t)))
  · exact legal_fun fun _ _ p => cv24.map (plot_fun fun _ r _ q =>
      cv24.map (plot_fun fun _ s _ t => cv24.map (plot_fun fun F v _ w =>
        l.map ((((sa24.map (((p.reindex r).reindex s).reindex v)).app
          ((q.reindex s).reindex v)).app (t.reindex v)).app w))))
end OAI.NumberTheory.RankCircuits.Igneous
end
end
-- OAI.NumberTheory.RankCircuits.VF.Ypt
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → eq24
variable {z: Archive}
private lemma gs24:gS≤pin:=QS_strictMono.monotone (by decide:1000000≤30000000)
private lemma pu24:pin≤Camp.main.u:=QS_strictMono.monotone (by decide:30000000≤200000000)
private lemma pg24:pin≤Camp.main.G:=pu24.trans N36.camp
private lemma amp24:gS.Mod amplitude:=N36.mq (by decide:1100≤1000000)
private lemma amg24:Camp.main.G.Mod amplitude:=amp24.mono (gs24.trans pg24)
def Output.Ypt (o: Output z) (s: Slot) : (z.stageView s).Pt :=
  (z.stageView s).project ((o.Y s).clip amplitude amg24) (Flag.fits_clip amp24 (Q_pos _).le)
theorem Output.legal_Ypt: Legal (@Output.Ypt z) :=legal_fun fun _ _ a => plot_fun fun W r s h =>
  ((Arena.Obj.legal_project.map (z.legal_stageView.map h)).app
    ((((Flag.legal_clip.map (z.main.legal_X.map h)).app ((Output.legal_Y.map (a.reindex r)).app h)).app
      (legal_auto amplitude W)).app (plot_proof fun _ => amg24))).app
        (plot_proof fun _ => Flag.fits_clip amp24 (Q_pos _).le)
variable [PlaceAPI] {o: Output z} {s: Slot}
namespace Dawn
theorem Ypt (d: Dawn o) (s) : (z.stageView s).Projects (o.Y s) (o.Ypt s) := by
  unfold Output.Ypt
  have b:= d.boxY s
  simp only [b.clip]
  exact (z.stageView s).projects_project _ _
variable (d: Dawn o)
include d
theorem criticalCut (hs: s.Good pin) (hw: Wide s.mu) (u) :
    eq24 (z.main.G.res gS.v) ((((o.K s.mu).cut u).leak ((o.Y s).cut u) +
     ((o.Y s).cut u).leak ((o.K s.mu).cut u)) / z.main.G.res s.mu) 0:= by
  have e:= d.ev hs hw.sized u
  rw [z.main.ev_self (z.main.live (Slot.good37 hs pu24).1)] at e
  have i: ∀ (a: (z.main.X s).Sub),(Hom.id _).image a = a:= by
    intro a
    refine le_antisymm (Hom.image_le_iff.mpr fun x h => ?_) ?_
    · simpa using h
    intro _ x h;exact Hom.mem_image.mpr ⟨x,h,by simp⟩
  rw [i] at e
  have f:= e.tiny
  have t:eq24 (z.main.G.res gS.v) ((((o.K s.mu).cut u).leak ((o.Y s).cut u)) /
      z.main.G.res s.mu) 0:=by
    apply (C38.same (gs24.trans pg24)).mpr
    rw [div_eq_mul_inv,← Scale.res_inv (hw.2.mono pg24) (C38.nz (hw.sized.2.2.mono pg24) hw.sized.1),
      Scale.R.val_mul,Scale.R.val_zero]
    change gS.Tiny (_-0)
    rw [sub_zero]
    exact (f.mul_mod (B35.resMod pg24 hw.sized.2.2)).mono gs24
  have l:= d.lengthK hs hw u
  rw [add_div]
  unfold Sub.leak at *
  rw [inf_comm ((o.Y s).cut u)]
  rw [sub_div] at t
  rw [sub_div,sub_div]
  have q:=AlmostEq.add t (AlmostEq.sub t l)
  simp only [sub_zero,add_zero] at q
  convert q using 1 <;> abel
theorem criticalD (hs: s.Good pin) (hw: Wide s.mu) :
    eq24 (z.main.G.res gS.v) ((o.K s.mu).d₁ (o.Y s) / z.main.G.res s.mu) 0:= by
  rw [Flag.d₁,Flag.over_layer,Flag.over_layer,← Piece.integral_add,← Piece.integral_div]
  apply Piece.Layer.left
  intro t
  simp only [Piece.Layer.Rule.Goal,Piece.div_val,Piece.add_val,Flag.overDensity_val,Piece.zero_val]
  rcases le_or_gt t (-amplitude) with h|h
  · left
    rw [(d.boxY s).low h,(d.boxK s.mu).low h]
    simp
  rcases le_or_gt t amplitude with k|k
  · exact Or.inr ⟨d.criticalCut hs hw _,C38.rise (gs24.trans pg24)
      (Grow.trans (Grow.of_abs_le ((abs_le.mpr ⟨h.le,k⟩).trans (le_abs_self _))) amp24)⟩
  left
  rw [(d.boxY s).high k,(d.boxK s.mu).high k]
  simp
theorem YptK (hs: s.Good pin) (hw: Wide s.mu) :
    (z.stageView s).Projects (o.K s.mu) (o.Ypt s) := by
  refine ⟨(d.boxK _).fits amp24,Eq.trans ?_ (d.Ypt s).eq⟩
  rw [(z.stageView s).project_eq]
  change gS.Tiny ((_ / (z.stageView s).unit).val)
  rw [z.unit_stageView (Slot.good37 hs pu24)]
  have p:=(C38.same (gs24.trans pg24)).mp (d.criticalD hs hw)
  rw [Scale.R.val_zero] at p
  change gS.Tiny (_-0) at p
  rwa [sub_zero] at p
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
