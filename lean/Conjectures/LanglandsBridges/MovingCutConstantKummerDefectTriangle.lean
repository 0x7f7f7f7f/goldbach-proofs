import Mathlib

theorem Conjectures.LanglandsBridges.MovingCutConstantKummerDefectTriangle : (by
  classical
  exact
    ∀ (I : Type) (s : I → I)
      (A B C D : I → Type) [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
      [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (D i)]
      (a : ∀ i, A i →+ A (s i)) (b : ∀ i, B i →+ B (s i))
      (c : ∀ i, C i →+ C (s i)) (d : ∀ i, D i →+ D (s i))
      (p : ∀ i, A i →+ B i) (q : ∀ i, C i →+ D i)
      (f : ∀ i, A i →+ C i) (g : ∀ i, B i →+ D i)
      (h : ∀ i, A (s i) →+ D i),
      (∀ i x, a (s i) (a i x) = 0) → (∀ i x, b (s i) (b i x) = 0) →
      (∀ i x, c (s i) (c i x) = 0) → (∀ i x, d (s i) (d i x) = 0) →
      (∀ i x, b i (p i x) = p (s i) (a i x)) →
      (∀ i x, d i (q i x) = q (s i) (c i x)) →
      (∀ i x, c i (f i x) = f (s i) (a i x)) →
      (∀ i x, d i (g i x) = g (s i) (b i x)) →
      (∀ i x, g (s i) (p (s i) x) - q (s i) (f (s i) x) =
        d i (h i x) + h (s i) (a (s i) x)) →
      let U := fun i => C i × A (s i)
      let V := fun i => D i × B (s i)
      let P := fun i => (D i × C (s i)) × (B (s i) × A (s (s i)))
      let Q := fun i => V i × U (s i)
      let du := fun i (v : U i) => (c i v.1 + f (s i) v.2, -a (s i) v.2)
      let dv := fun i (v : V i) => (d i v.1 + g (s i) v.2, -b (s i) v.2)
      let dh := fun i (v : B i × A (s i)) => (b i v.1 + p (s i) v.2, -a (s i) v.2)
      let dk := fun i (v : D i × C (s i)) => (d i v.1 + q (s i) v.2, -c (s i) v.2)
      let sp := fun i (v : B i × A (s i)) => (g i v.1 + h i v.2, f (s i) v.2)
      let dp := fun i (v : P i) => (dk i v.1 + sp (s i) v.2, -dh (s i) v.2)
      (∀ i v, dk i (sp i v) = sp (s i) (dh i v)) ∧
      (∀ i v, dp (s i) (dp i v) = 0) ∧
      ∃ (e : ∀ i, U i →+ V i) (T : ∀ i, P i ≃+ Q i),
        let dq := fun i (v : Q i) => (dv i v.1 + e (s i) v.2, -du (s i) v.2)
        (∀ i v, dv i (e i v) = e (s i) (du i v)) ∧
        (∀ i v, dq (s i) (dq i v) = 0) ∧
        (∀ i v, T (s i) (dp i v) = dq i (T i v)) ∧
        (∀ i (v : V i), T i ((v.1,0),(v.2,0)) = (v,0)) ∧
        (∀ i (v : P i), (T i v).2 = (v.1.2,-v.2.2)) ∧
        (∀ i (v : P i), (T i v).1 = (v.1.1,v.2.1)) ∧
        (∀ (α : ∀ i, A i →+ A i) (β : ∀ i, B i →+ B i)
           (γ : ∀ i, C i →+ C i) (δ : ∀ i, D i →+ D i),
          (∀ i x, β i (p i x) = p i (α i x)) →
          (∀ i x, δ i (q i x) = q i (γ i x)) →
          (∀ i x, γ i (f i x) = f i (α i x)) →
          (∀ i x, δ i (g i x) = g i (β i x)) →
          (∀ i x, δ i (h i x) = h i (α (s i) x)) →
          let F := fun i (v : U i) => (γ i v.1, α (s i) v.2)
          let G := fun i (v : V i) => (δ i v.1, β (s i) v.2)
          (∀ i v, G i (e i v) = e i (F i v)) ∧
          (∀ i (v : P i),
            T i ((δ i v.1.1, γ (s i) v.1.2), (β (s i) v.2.1, α (s (s i)) v.2.2)) =
              (G i (T i v).1, F (s i) (T i v).2)))) := by
  intro I s A B C D _ _ _ _ a b c d p q f g h ha hb hc hd hp hq hf hg hh
    U V P Q du dv dh dk sp dp
  have hs (i : I) (x) : g (s i) (p (s i) x) =
      d i (h i x) + h (s i) (a (s i) x) + q (s i) (f (s i) x) :=
    sub_eq_iff_eq_add.mp (hh i x)
  let e : ∀ i, U i →+ V i := fun i =>
    { toFun := fun v => (q i v.1 - h i v.2, p (s i) v.2)
      map_zero' := by ext <;> simp [U,V]
      map_add' := by
        intro x y
        ext <;> simp [U,V]; abel }
  let T : ∀ i, P i ≃+ Q i := fun i =>
    { toFun := fun v => ((v.1.1,v.2.1),(v.1.2,-v.2.2))
      invFun := fun v => ((v.1.1,v.2.1),(v.1.2,-v.2.2))
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := by intro x y; ext <;> simp [P,Q,U,V,add_comm] }
  have hsp (i : I) (v : B i × A (s i)) : dk i (sp i v) = sp (s i) (dh i v) := by
    ext <;> simp [dk,sp,dh,hg,hf,hs]; abel
  have hdp (i : I) (v : P i) : dp (s i) (dp i v) = 0 := by
    ext <;> simp [dp,dk,dh,sp,ha,hb,hc,hd,hp,hq,hf,hg,hs]; abel
  refine ⟨hsp,hdp,e,T,?_⟩
  intro dq
  have ht (i : I) (v : P i) : T (s i) (dp i v) = dq i (T i v) := by
    ext <;> simp [T,dp,dk,dh,sp,dq,dv,e,du,P,Q,U,V] <;> abel
  refine ⟨?_,?_,ht,?_,?_,?_,?_⟩
  · intro i v
    ext <;> simp [du,dv,e,hq,hp,hs]; abel
  · intro i v
    obtain ⟨y,rfl⟩ := (T i).surjective v
    rw [← ht,← ht,hdp,map_zero]
  · intro i v
    ext <;> simp [T,U,V,Q]
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · intro α β γ δ hβ hδ hγ hδg hδh F G
    constructor
    · intro i v
      simp [F,G,e,hβ,hδ,hδh]
    · intro i v
      simp [T,F,G]

