import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Arena

namespace Bk
noncomputable section
variable {V : Type} [ZF V] {θ j p x y a b f g k D : V}

def ListAt (k s : V) : Prop := IsFun s (omega V) (pow (pow k))
theorem ListAt_df {Γ : Ctx V} {u v : Γ.I → V} (hu : DT Γ u) (hv : DT Γ v) :
    DP Γ (fun i => ListAt (u i) (v i)) := by unfold ListAt; exact (IsFun_df hv (DT.par (omega V)) (pow_df (pow_df hu)))

def Agree (θ j p : V) := ∀ x, x ∈ arena θ → app p x = app j x
theorem agree_refl (θ j : V) : Agree θ j j := fun _ _ => rfl

structure Action (θ j : V) : Prop where
  ord : ∀ x, x ∈ θ → app j x ∈ θ
  num : ∀ x, x ∈ omega V → app j x = x
  closed : ∀ x, x ∈ arena θ → app j x ∈ arena θ
  mem : ∀ x, x ∈ arena θ → ∀ y, y ∈ arena θ → (x ∈ y ↔ app j x ∈ app j y)
  sub : ∀ x, x ∈ arena θ → ∀ y, y ∈ arena θ → (x ⊆ y ↔ app j x ⊆ app j y)
  cut : ∀ x, x ∈ arena θ → ∀ y, y ∈ arena θ →
    app j (cap x y) = cap (app j x) (app j y)
  remove : ∀ x, x ∈ arena θ → ∀ y, y ∈ arena θ →
    app j (diff x y) = diff (app j x) (app j y)
  eval : ∀ x, x ∈ arena θ → ∀ y, y ∈ arena θ →
    app j (app x y) = app (app j x) (app j y)
  maps : ∀ f, f ∈ arena θ → ∀ a, a ∈ arena θ → ∀ b, b ∈ arena θ →
    (IsFun f a b ↔ IsFun (app j f) (app j a) (app j b))
  compare : ∀ a, a ∈ arena θ → ∀ f, f ∈ arena θ → ∀ g, g ∈ arena θ →
    app j (less a f g) = less (app j a) (app j f) (app j g)
  kw : ∀ k, k ∈ θ → ∀ D, D ∈ arena θ →
    (D ∈ KW k k ↔ app j D ∈ KW (app j k) (app j k))
  kr : ∀ k, k ∈ θ → ∀ D, D ∈ arena θ →
    app j (app (kRank k k) D) = app (kRank (app j k) (app j k)) (app j D)
  lists : ∀ k, k ∈ θ → ∀ s, s ∈ arena θ →
    (ListAt k s ↔ ListAt (app j k) (app j s))

theorem control_num (V : Type) [ZF V] :
    Control (fun j => ∀ x, x ∈ omega V → app j x = x) :=
  ((control_fixed ∅).and (control_op1 (omega V) succ defSucc)).imply
    fun j h => omega_fixed (by exact (fun {Γ} {x} a => app_df (DT.par j) a)) h.1 h.2

theorem control_action (θ : V) : Control (Action θ) := by
  let U := arena θ
  have c₁ := ((control_closed θ).and (control_num V)).and (control_closed U)
  have c₂ := (control_mem U).and (control_pred2 U U (fun x y => x ⊆ y) (by exact (fun {Γ} {x y} a a_1 => DT.sub a a_1)))
  have c₃ := ((control_op2 U U cap (by exact (fun {Γ} {x y} a a_1 => cap_df a a_1))).and
    (control_op2 U U diff (by exact (fun {Γ} {x y} a a_1 => diff_df a a_1)))).and (control_op2 U U app (by exact (fun {Γ} {x y} a a_1 => app_df a a_1)))
  have c₄ := (control_pred3 U U U IsFun (by exact (fun {Γ} {x y z} a a_1 a_2 => IsFun_df a a_1 a_2))).and
    (control_op3 U U U less (by exact (fun {Γ} {x y z} a a_1 a_2 => less_df a a_1 a_2)))
  have c₅ := ((control_pred2 θ U (fun k D => D ∈ KW k k) (by exact (fun {Γ} {x y} a a_1 => DP.mem a_1 (KW_df a a)))).and
    (control_op2 θ U (fun k D => app (kRank k k) D) (by exact (fun {Γ} {x y} a a_1 => app_df (kRank_df a a) a_1)))).and
    (control_pred2 θ U ListAt (by exact (fun {Γ} {x y} a a_1 => ListAt_df a a_1)))
  refine (((c₁.and c₂).and (c₃.and c₄)).and c₅).imply ?_
  rintro j ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄,h₅⟩,⟨⟨h₆,h₇⟩,h₈⟩,h₉,h₁₀⟩,⟨h₁₁,h₁₂⟩,h₁₃⟩
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩

theorem Action.increasing (s : Action θ j) (ho : Ord θ) (hx : x ∈ θ) :
    x = app j x ∨ x ∈ app j x := by
  have all := ho.induction (fun a => a ⊆ app j a) (by exact (fun {Γ} {x} a => DT.sub a (app_df (DT.par j) a))) (by
    intro a ha ih b hb
    have hbθ := ho.mem_trans ha hb
    have hi := (s.mem _ (arena_ord ho hbθ) _ (arena_ord ho ha)).mp hb
    exact (ho.mem (s.ord a ha)).subset_mem (ho.mem hbθ) hi (ih b hb))
  exact ((ho.mem hx).subset_iff (ho.mem (s.ord x hx))).mp (all _ hx) |>.symm

theorem Action.traceLaws (s : Action θ j) (ho : Ord θ) (r : Agree θ j p)
    (hk : k ∈ θ) (ha : a ∈ θ) : TraceLaws p k a := by
  have ak := arena_ord ho hk
  have aa := arena_ord ho ha
  have af : ∀ f, IsFun f a k → f ∈ arena θ :=
    fun _ hf => arena_graph ho (ho.mem_subset ha) (ho.mem_subset hk) hf
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [r _ ak]
    exact ho.mem (s.ord k hk)
  · intro A B hA hB
    have aA := arena_sub_ord ho ha hA
    have aB := arena_sub_ord ho ha hB
    have au : cap A B ∈ arena θ :=
      arena_sub_ord ho ha (fun _ hu => hA _ (mem_cap.mp hu).1)
    rw [r _ au,r _ aA,r _ aB]
    exact s.cut A aA B aB
  · intro A hA
    have aA := arena_sub_ord ho ha hA
    have au : diff a A ∈ arena θ :=
      arena_sub_ord ho ha (fun _ hu => (mem_diff.mp hu).1)
    rw [r _ au,r _ aa,r _ aA]
    exact s.remove a aa A aA
  · intro f hf
    rw [r _ (af f hf),r _ aa,r _ ak]
    exact (s.maps f (af f hf) _ aa _ ak).mp hf
  · intro f g hf hg
    have al : less a f g ∈ arena θ :=
      arena_sub_ord ho ha (fun _ hu => (mem_less.mp hu).1)
    rw [r _ al,r _ aa,r _ (af _ hf),r _ (af _ hg)]
    exact s.compare _ aa _ (af _ hf) _ (af _ hg)

theorem Action.moveLaws (s : Action θ j) (ho : Ord θ) (r : Agree θ j p)
    (hk : k ∈ θ) (hfix : app p k = k) (hD : D ∈ KW k k) : MoveLaws p k D := by
  have ak := arena_ord ho hk
  have jk := (r k ak).symm.trans hfix
  refine ⟨hfix,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have m := ho.mem_trans hk hx
    rw [r _ (arena_ord ho m)]
    exact s.increasing ho m
  · intro A hA y hy
    have aA := arena_sub_ord ho hk hA
    have ay := arena_ord ho (ho.mem_trans hk hy)
    rw [r _ ay,r _ aA]
    exact s.mem _ ay _ aA
  · intro A hA
    have aA := arena_sub_ord ho hk hA
    rw [r _ aA]
    have u := (s.sub _ aA _ ak).mp hA
    rw [jk] at u
    exact u
  · exact fun x hx => s.traceLaws ho r hk (ho.mem_trans hk hx)
  · intro A hA x hx
    exact (s.traceLaws ho r hk hk).2.1 A x hA ((ho.mem hk).mem_subset hx)
  · intro A hA
    have aA := arena_sub_ord ho hk hA
    have aD := arena_ultra ho (ho.mem_subset hk) hD
    rw [r _ aA,r _ aD]
    exact s.mem _ aA _ aD

def Tests (θ k p : V) : Prop :=
  (∀ D, D ∈ KW k k →
    MoveLaws p k D ∧ app p D ∈ KW k k ∧
    (app (kRank k k) D ∈ θ →
      app p (app (kRank k k) D) = app (kRank k k) (app p D))) ∧
  (∀ s, ListAt k s →
    (∀ n, n ∈ omega V → app p (app s n) = app s n) → app p s = s)

theorem Tests_df {Γ : Ctx V} {u v w : Γ.I → V}
    (hu : DT Γ u) (hv : DT Γ v) (hw : DT Γ w) :
    DP Γ (fun i => Tests (u i) (v i) (w i)) := by
  unfold Tests
  exact (DP.and (DP.all (DP.imp (DP.mem DT.last (KW_df (DT.old hv) (DT.old hv))) (DP.and (MoveLaws_df (DT.old hw) (DT.old hv) DT.last) (DP.and (DP.mem (app_df (DT.old hw) DT.last) (KW_df (DT.old hv) (DT.old hv))) (DP.imp (DP.mem (app_df (kRank_df (DT.old hv) (DT.old hv)) DT.last) (DT.old hu)) (DP.eq (app_df (DT.old hw) (app_df (kRank_df (DT.old hv) (DT.old hv)) DT.last)) (app_df (kRank_df (DT.old hv) (DT.old hv)) (app_df (DT.old hw) DT.last)))))))) (DP.all (DP.imp (ListAt_df (DT.old hv) DT.last) (DP.imp (DP.all (DP.imp (DP.mem DT.last (DT.par (omega V))) (DP.eq (app_df (DT.old (DT.old hw)) (app_df (DT.old DT.last) DT.last)) (app_df (DT.old DT.last) DT.last)))) (DP.eq (app_df (DT.old hw) DT.last) DT.last)))))

theorem Action.tests (s : Action θ j) (ho : Ord θ) (r : Agree θ j p)
    (hk : k ∈ θ) (hfix : app p k = k) : Tests θ k p := by
  have ak := arena_ord ho hk
  have jk := (r k ak).symm.trans hfix
  constructor
  · intro D hD
    have aD := arena_ultra ho (ho.mem_subset hk) hD
    refine ⟨s.moveLaws ho r hk hfix hD,?_,?_⟩
    · have i := (s.kw k hk D aD).mp hD
      rw [jk,←r D aD] at i
      exact i
    · intro hb
      rw [r _ (arena_ord ho hb),r D aD,s.kr _ hk _ aD,jk]
  · intro σ hσ hall
    have aσ := arena_countable ho (ho.mem_subset hk) hσ
    have hi := (s.lists k hk σ aσ).mp hσ
    rw [jk] at hi
    rw [r _ aσ]
    apply IsFun.ext hi hσ
    intro n hn
    have an := arena_num ho hn
    have ad := arena_shelf ho _ (pow2_shelf (ho.mem_subset hk) _ (IsFun.app hσ hn))
    have he := s.eval σ aσ n an
    rw [s.num n hn,← r _ ad,hall n hn] at he
    exact he.symm

theorem Tests.reject_moved (t : Tests θ k p) (ok : Ord k)
    (wf : WFOn (KW k k) (KRel k k)) (hD : D ∈ KW k k)
    (hfix : app p D = D) : movedSet p k ∉ D := by
  intro h
  have hi : movedSet p k ∈ app p D := by rw [hfix]; exact h
  have laws := t.1 D hD
  have m := movedSet_KRel ok laws.1 hD laws.2.1 hi
  rw [hfix] at m
  exact mem_not_self _ (kRank_lt wf hD hD m)

theorem Tests.fixed (t : Tests θ k p) (ok : Ord k)
    (wf : WFOn (KW k k) (KRel k k)) (hD : D ∈ KW k k)
    (hb : app (kRank k k) D ∈ θ)
    (hfix : app p (app (kRank k k) D) = app (kRank k k) D) :
    app p D = D := by
  obtain ⟨laws,i,pr⟩ := t.1 D hD
  exact fixed_of_rank_eq ok wf laws hD i ((pr hb).symm.trans hfix)

end
end Bk
