import Mathlib

namespace QuadricChart
lemma roots {k : Type} [Field k] [IsAlgClosed k] (x y z : k)
    (h : x * z = y^2) : ∃ p r : k, p^2 = x ∧ p*r = y ∧ r^2 = z := by
  by_cases hx : x = 0
  · rw [hx,zero_mul] at h
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
    exact ⟨0,r,by rw [hx]; ring,by rw [zero_mul]; exact (sq_eq_zero_iff.mp h.symm).symm,hr⟩
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < 2 by decide)
  have hn : p ≠ 0 := by intro h0; rw [h0] at hp; simp [hx,eq_comm] at hp
  refine ⟨p,y/p,hp,by field_simp,?_⟩
  rw [div_pow,hp,← h]
  field_simp
set_option maxHeartbeats 3200000 in
lemma core : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let L := Fin 8 → ℤ
      let V := L → k
      let D := fun a b : L =>
        (∑ i, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let root := fun a : L => D a a = 1
      let e := fun a b : L => if b = a then (1 : k) else 0
      let ad := fun (a : L) (v : V) (b : L) =>
        if root b ∧ root (b-a) then
          (if D a (b-a) % 2 = 0 then v (b-a) else -v (b-a)) else 0
      let move := fun (a : L) (c : k) (v : V) => v + c • ad a v
      let θ : L := ![6,3,4,2,5,4,3,2]
      let η : L := ![4,2,3,2,3,2,1,0]
      let a : L := ![1,1,0,0,1,1,1,1]
      let b : L := ![1,0,1,0,1,1,1,1]
      let u : L := ![0,0,0,0,0,0,0,1]
      let B := e (-θ)
      let W := e (-η)
      ∀ (s : k) (f : Module.Dual k V), s ≠ 0 → f B ≠ 0 →
        let dx := fun v : V => s • (ad a v - ad b v)
        let X := dx B
        let U := ad u B
        let Z := (2 : k)⁻¹ • dx X
        let v := fun (x : Fin 4 → k) => x 0 • B + x 1 • X + x 2 • U + x 3 • Z
        let mark := fun w : V => (w, f w)
        let cone := fun p r h : k => v ![p^2,p*r,h,r^2]
        let G := {y : V × k | ∃ p r h : k, y = mark (cone p r h)}
        let C := {y : V × k | ∃ p r : k, y = mark (cone p r 0)}
        let line := {y : V × k | ∃ x z : k, y = (x • W, z)}
        let plane := {y : V × k | ∃ x t z : k, y = (x • W + t • U, z)}
        let inf : V × k := (0,1)
        let origin : V × k := (B,0)
        Z = s^2 • W ∧ Function.Injective v ∧
        (∀ x h : k, cone 1 x h =
          move u h (move a (x*s) (move b (-(x*s)) B))) ∧
        (∀ x : k, ∃ r : k, r^2*s^2 = x)) := by
  classical
  intro k _ _ _ L V D root e ad move θ η a b u B W s f hs _ dx X U Z v mark cone G C line plane inf origin
  let A := -θ + a
  let P := -θ + b
  let J := -θ + u
  have base (d l : L) : ad d (e l) =
      if root (l+d) ∧ root l then
        (if D d l % 2 = 0 then e (l+d) else -e (l+d)) else 0 := by
    funext z
    by_cases h : z = l+d
    · subst z
      simp only [ad,add_sub_cancel_right,e,ite_true]
      split_ifs <;> simp_all only [Pi.neg_apply,Pi.zero_apply,ite_true]
    · have ne : z - d ≠ l := fun h' => h (sub_eq_iff_eq_add.mp h')
      simp only [ad,e,if_neg ne,neg_zero,ite_self]
      split_ifs <;> simp [h]
  have la (d : L) (x y : V) : ad d (x+y) = ad d x + ad d y := by
    funext z
    simp only [ad,Pi.add_apply]
    split_ifs <;> first | rfl | exact neg_add _ _ | exact (zero_add _).symm
  have ls (d : L) (r : k) (x : V) : ad d (r • x) = r • ad d x := by
    funext z
    simp only [ad,Pi.smul_apply]
    split_ifs <;> first | rfl | exact (smul_neg r _).symm | exact (smul_zero r).symm
  have eqA : P + a = -η := by funext i; fin_cases i <;> rfl
  have eqP : A + b = -η := by funext i; fin_cases i <;> rfl
  have aB : ad a B = e A := by
    change ad a (e (-θ)) = _
    rw [base]
    rw [if_pos (show (root (-θ + a) ∧ root (-θ)) by decide),if_pos (show D a (-θ) % 2 = 0 by decide)]
  have bB : ad b B = -e P := by
    change ad b (e (-θ)) = _
    rw [base]
    rw [if_pos (show (root (-θ + b) ∧ root (-θ)) by decide),if_neg (show ¬ D b (-θ) % 2 = 0 by decide)]
  have uB : ad u B = e J := by
    change ad u (e (-θ)) = _
    rw [base]
    rw [if_pos (show (root (-θ + u) ∧ root (-θ)) by decide),if_pos (show D u (-θ) % 2 = 0 by decide)]
  have aA : ad a (e A) = 0 := by
    change ad a (e (A)) = _
    rw [base]
    rw [if_neg (show ¬ (root (A+a) ∧ root (A)) by decide)]
  have aP : ad a (e P) = W := by
    change ad a (e (P)) = _
    rw [base,eqA]
    rw [if_pos (show (root (-η) ∧ root (P)) by decide),if_pos (show D a (P) % 2 = 0 by decide)]
  have bA : ad b (e A) = -W := by
    change ad b (e (A)) = _
    rw [base,eqP]
    rw [if_pos (show (root (-η) ∧ root (A)) by decide),if_neg (show ¬ D b (A) % 2 = 0 by decide)]
  have bP : ad b (e P) = 0 := by
    change ad b (e (P)) = _
    rw [base]
    rw [if_neg (show ¬ (root (P+b) ∧ root (P)) by decide)]
  have uA : ad u (e A) = 0 := by
    change ad u (e (A)) = _
    rw [base]
    rw [if_neg (show ¬ (root (A+u) ∧ root (A)) by decide)]
  have uP : ad u (e P) = 0 := by
    change ad u (e (P)) = _
    rw [base]
    rw [if_neg (show ¬ (root (P+u) ∧ root (P)) by decide)]
  have uW : ad u W = 0 := by
    change ad u (e (-η)) = _
    rw [base]
    rw [if_neg (show ¬ (root (-η+u) ∧ root (-η)) by decide)]
  have eX : X = s • (e A + e P) := by
    dsimp only [X,dx]
    rw [aB,bB,sub_neg_eq_add]
  have eZ : Z = s^2 • W := by
    have h2 : (2 : k) ≠ 0 := by 
      have ht : ((2:ℕ):k) ≠ 0 := fun hh => (by decide : ¬ (3:ℕ) ∣ 2) ((CharP.cast_eq_zero_iff k 3 2).mp hh)
      simpa using ht
    dsimp only [Z,dx]
    rw [eX,ls,ls,la,la,aA,aP,bA,bP]
    simp only [zero_add,add_zero,smul_neg,sub_neg_eq_add,← add_smul,← mul_smul]
    congr 1
    field_simp
    <;> ring
  refine ⟨eZ,?_,?_,?_⟩
  · intro x y h
    simp only [v,eX,eZ,uB,U,B,W] at h
    have n00 : (-θ) ≠ (A) := by decide
    have n01 : (-θ) ≠ (P) := by decide
    have n02 : (-θ) ≠ (J) := by decide
    have n03 : (-θ) ≠ (-η) := by decide
    have h0 := congrFun h (-θ)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,ite_true,if_neg n00,if_neg n01,if_neg n02,if_neg n03,mul_zero,mul_one,add_zero,zero_add] at h0
    have n10 : (A) ≠ (-θ) := by decide
    have n11 : (A) ≠ (P) := by decide
    have n12 : (A) ≠ (J) := by decide
    have n13 : (A) ≠ (-η) := by decide
    have h1 := congrFun h (A)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,ite_true,if_neg n10,if_neg n11,if_neg n12,if_neg n13,mul_zero,mul_one,add_zero,zero_add] at h1
    have n20 : (J) ≠ (-θ) := by decide
    have n21 : (J) ≠ (A) := by decide
    have n22 : (J) ≠ (P) := by decide
    have n23 : (J) ≠ (-η) := by decide
    have h2 := congrFun h (J)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,ite_true,if_neg n20,if_neg n21,if_neg n22,if_neg n23,mul_zero,mul_one,add_zero,zero_add] at h2
    have n30 : (-η) ≠ (-θ) := by decide
    have n31 : (-η) ≠ (A) := by decide
    have n32 : (-η) ≠ (P) := by decide
    have n33 : (-η) ≠ (J) := by decide
    have h3 := congrFun h (-η)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,ite_true,if_neg n30,if_neg n31,if_neg n32,if_neg n33,mul_zero,mul_one,add_zero,zero_add] at h3
    funext i
    fin_cases i
    · exact h0
    · exact mul_right_cancel₀ hs h1
    · exact h2
    · exact mul_right_cancel₀ (pow_ne_zero 2 hs) h3
  · intro x h
    change (1:k)^2 • B + (1*x) • X + h • U + x^2 • Z = _
    have ln (d : L) (x : V) : ad d (-x) = -ad d x := by
      simpa only [neg_one_smul] using ls d (-1:k) x
    simp only [eX,eZ,U,uB,move,la,ls,ln,aB,bB,aP,uA,uP,uW,neg_zero,smul_zero]
    module
  · intro x
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (x/s^2) (show 0 < 2 by decide)
    exact ⟨r,by rw [hr]; field_simp⟩
end QuadricChart


namespace QuadricChart
set_option maxHeartbeats 1500000 in
lemma matrix (k : Type) [Field k] :
        ∀ (K : Type) [Field K] [Algebra (PowerSeries k) K]
          [IsFractionRing (PowerSeries k) K],
          let inc := algebraMap (PowerSeries k) K
          let t := inc PowerSeries.X
          let c := fun y : k => inc (PowerSeries.C y)
          let reg := fun w : K => ∃ a : PowerSeries k, inc a = w
          let M := Matrix (Fin 2) (Fin 2) K
          let same := fun g h : M => ∀ i j, reg ((g.adjugate * h) i j)
          let upper := fun y : k => (!![t, c y; 0, t⁻¹] : M)
          let lower := fun z : k => (!![1, 0; c z / t, 1] : M)
          (∀ y, (upper y).det = 1 ∧ (lower y).det = 1) ∧
          (∀ y z, (same (upper y) (upper z) ↔ y = z)) ∧
          (∀ y z, (same (lower y) (lower z) ↔ y = z)) ∧
          (∀ y z, (same (upper y) (lower z) ↔ y*z = 1)) := by
  classical
  intro K _ _ _ inc t c reg M same upper lower
  have hi : Function.Injective inc := IsFractionRing.injective (PowerSeries k) K
  have ht : t ≠ 0 := (map_ne_zero_iff inc hi).mpr PowerSeries.X_ne_zero
  have z : reg 0 := ⟨0,map_zero inc⟩
  have o : reg 1 := ⟨1,map_one inc⟩
  have tr : reg t := ⟨_,rfl⟩
  have cr (x : k) : reg (c x) := ⟨_,rfl⟩
  have neg (x : k) : reg (-c x) := ⟨-PowerSeries.C x,map_neg inc _⟩
  have test (x : k) : reg (c x / t) ↔ x = 0 := by
    constructor
    · rintro ⟨a,ha⟩
      have hh : a * PowerSeries.X = PowerSeries.C x :=
        hi (by rw [map_mul]; exact (eq_div_iff ht).mp ha)
      simpa using (congrArg PowerSeries.constantCoeff hh).symm
    · rintro rfl
      simpa [c] using z
  have inj (x y : k) : reg ((c y - c x) / t) ↔ x = y := by
    have h := test (y-x)
    simpa only [c,map_sub,sub_eq_zero,eq_comm] using h
  have cross (x y : k) : reg ((1 - c x * c y) / t) ↔ x*y = 1 := by
    have h := test (1-x*y)
    rw [sub_eq_zero] at h
    simpa only [c,map_sub,map_mul,map_one] using h.trans eq_comm
  have uu (y w : k) : (upper y).adjugate * upper w =
      (!![1, (c w - c y)/t; 0, 1] : M) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper, Matrix.adjugate_fin_two, Matrix.mul_apply,Fin.sum_univ_succ,ht] <;>
      field_simp <;> ring
  have ll (y w : k) : (lower y).adjugate * lower w =
      (!![1, 0; (c w - c y)/t, 1] : M) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lower, Matrix.adjugate_fin_two, Matrix.mul_apply,Fin.sum_univ_succ,ht] <;>
      ring
  have ul (y w : k) : (upper y).adjugate * lower w =
      (!![(1-c y*c w)/t, -c y; c w, t] : M) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper,lower, Matrix.adjugate_fin_two, Matrix.mul_apply,Fin.sum_univ_succ,ht] <;>
      field_simp <;> ring
  refine ⟨?_,?_,?_,?_⟩
  · intro y
    simp [upper,lower,Matrix.det_fin_two,ht]
  · intro y w
    simp only [same,uu]
    constructor
    · intro h
      exact (inj y w).mp (h 0 1)
    · intro h i j
      have H := (inj y w).mpr h
      fin_cases i <;> fin_cases j <;> first | exact o | exact z | exact H
  · intro y w
    simp only [same,ll]
    constructor
    · intro h
      exact (inj y w).mp (h 1 0)
    · intro h i j
      have H := (inj y w).mpr h
      fin_cases i <;> fin_cases j <;> first | exact o | exact z | exact H
  · intro y w
    simp only [same,ul]
    constructor
    · intro h
      exact (cross y w).mp (h 0 0)
    · intro h i j
      have H := (cross y w).mpr h
      fin_cases i <;> fin_cases j <;> first | exact tr | exact cr w | exact neg y | exact H
end QuadricChart


set_option maxHeartbeats 1700000 in
theorem Conjectures.LanglandsBridges.AdjointQuadricGraphIntersection : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let L := Fin 8 → ℤ
      let V := L → k
      let D := fun a b : L =>
        (∑ i, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let root := fun a : L => D a a = 1
      let e := fun a b : L => if b = a then (1 : k) else 0
      let ad := fun (a : L) (v : V) (b : L) =>
        if root b ∧ root (b-a) then
          (if D a (b-a) % 2 = 0 then v (b-a) else -v (b-a)) else 0
      let move := fun (a : L) (c : k) (v : V) => v + c • ad a v
      let θ : L := ![6,3,4,2,5,4,3,2]
      let η : L := ![4,2,3,2,3,2,1,0]
      let a : L := ![1,1,0,0,1,1,1,1]
      let b : L := ![1,0,1,0,1,1,1,1]
      let u : L := ![0,0,0,0,0,0,0,1]
      let B := e (-θ)
      let W := e (-η)
      ∀ (s : k) (f : Module.Dual k V), s ≠ 0 → f B ≠ 0 →
        let dx := fun v : V => s • (ad a v - ad b v)
        let X := dx B
        let U := ad u B
        let Z := (2 : k)⁻¹ • dx X
        let v := fun (x : Fin 4 → k) => x 0 • B + x 1 • X + x 2 • U + x 3 • Z
        let mark := fun w : V => (w, f w)
        let cone := fun p r h : k => v ![p^2,p*r,h,r^2]
        let G := {y : V × k | ∃ p r h : k, y = mark (cone p r h)}
        let C := {y : V × k | ∃ p r : k, y = mark (cone p r 0)}
        let line := {y : V × k | ∃ x z : k, y = (x • W, z)}
        let plane := {y : V × k | ∃ x t z : k, y = (x • W + t • U, z)}
        let inf : V × k := (0,1)
        let origin : V × k := (B,0)
        Z = s^2 • W ∧ Function.Injective v ∧
        (∀ x h : k, cone 1 x h =
          move u h (move a (x*s) (move b (-(x*s)) B))) ∧
        (∀ y, (y ∈ G ↔ (∃ x : Fin 4 → k,
          x 0 * x 3 = (x 1)^2 ∧ y = mark (v x)))) ∧
        (∀ y, (y ∈ C ↔ (∃ x : Fin 4 → k,
          x 0 * x 3 = (x 1)^2 ∧ x 2 = 0 ∧ y = mark (v x)))) ∧
        (∀ w : V, ((∃ r h : k, w = cone 0 r h) ↔
          (∃ x t : k, w = x • W + t • U))) ∧
        inf ∉ G ∧ inf ∉ C ∧ inf ∈ line ∧ inf ∈ plane ∧
        origin ∉ G ∧ origin ∉ C ∧ origin ∉ line ∧ origin ∉ plane ∧
        C ∩ line = Set.range (fun x : k => x • mark W) ∧
        ∀ (K : Type) [Field K] [Algebra (PowerSeries k) K]
          [IsFractionRing (PowerSeries k) K],
          let inc := algebraMap (PowerSeries k) K
          let t := inc PowerSeries.X
          let c := fun y : k => inc (PowerSeries.C y)
          let reg := fun w : K => ∃ a : PowerSeries k, inc a = w
          let M := Matrix (Fin 2) (Fin 2) K
          let same := fun g h : M => ∀ i j, reg ((g.adjugate * h) i j)
          let upper := fun y : k => (!![t, c y; 0, t⁻¹] : M)
          let lower := fun z : k => (!![1, 0; c z / t, 1] : M)
          (∀ y, (upper y).det = 1 ∧ (lower y).det = 1) ∧
          (∀ y z, (same (upper y) (upper z) ↔ y = z)) ∧
          (∀ y z, (same (lower y) (lower z) ↔ y = z)) ∧
          (∀ y z, (same (upper y) (lower z) ↔ y*z = 1))) := by
  classical
  intro k _ _ _ L V D root e ad move θ η a b u B W s f hs hf dx X U Z v mark cone G C line plane inf origin
  obtain ⟨hZ,hv,hmove,hroot⟩ := QuadricChart.core k s f hs hf
  change Z = s^2 • W at hZ
  change Function.Injective v at hv
  have coord (p r h : k) : cone p r h = p^2 • B + (p*r) • X + h • U + r^2 • Z := rfl
  have atzero (r h : k) : cone 0 r h = (r^2*s^2) • W + h • U := by
    rw [coord,hZ]
    simp [mul_smul,add_comm]
  have base : B = cone 1 0 0 := by simp [coord]
  have gc : C ⊆ G := by
    rintro _ ⟨p,r,rfl⟩
    exact ⟨p,r,0,rfl⟩
  have lp : line ⊆ plane := by
    rintro _ ⟨x,z,rfl⟩
    exact ⟨x,0,z,by simp⟩
  have hg : inf ∉ G := by
    rintro ⟨p,r,h,eq⟩
    have eq1 : (0 : V) = cone p r h := congrArg Prod.fst eq
    have eq2 : (1 : k) = f (cone p r h) := congrArg Prod.snd eq
    rw [← eq1,map_zero] at eq2
    exact one_ne_zero eq2
  have ho : origin ∉ G := by
    rintro ⟨p,r,h,eq⟩
    have eq1 : B = cone p r h := congrArg Prod.fst eq
    have eq2 : (0 : k) = f (cone p r h) := congrArg Prod.snd eq
    exact hf ((congrArg f eq1).trans eq2.symm)
  have hi : inf ∈ line := ⟨0,1,by simp [inf]⟩
  have hp : origin ∉ plane := by
    rintro ⟨x,t,z,eq⟩
    obtain ⟨r,hr⟩ := hroot x
    have eq1 : B = x • W + t • U := congrArg Prod.fst eq
    have he : cone 1 0 0 = cone 0 r t := by rw [← base,eq1,atzero,hr]
    have hh : (1:k)^2 = 0^2 := congrFun (hv he) 0
    norm_num at hh
  refine ⟨hZ,hv,hmove,?_,?_,?_,hg,fun h => hg (gc h),hi,lp hi,ho,fun h => ho (gc h),
    fun h => hp (lp h),hp,?_,QuadricChart.matrix k⟩
  · intro y
    constructor
    · rintro ⟨p,r,h,eq⟩
      refine ⟨![p^2,p*r,h,r^2],?_,eq⟩
      change p^2 * r^2 = (p*r)^2
      ring
    · rintro ⟨x,hx,eq⟩
      obtain ⟨p,r,hp',hr,hs'⟩ := QuadricChart.roots _ _ _ hx
      refine ⟨p,r,x 2,eq.trans ?_⟩
      apply congrArg mark
      apply congrArg v
      rw [hp',hr,hs']
      funext i
      fin_cases i <;> rfl
  · intro y
    constructor
    · rintro ⟨p,r,eq⟩
      refine ⟨![p^2,p*r,0,r^2],?_,rfl,eq⟩
      change p^2 * r^2 = (p*r)^2
      ring
    · rintro ⟨x,hx,h2,eq⟩
      obtain ⟨p,r,hp',hr,hs'⟩ := QuadricChart.roots _ _ _ hx
      refine ⟨p,r,eq.trans ?_⟩
      apply congrArg mark
      apply congrArg v
      rw [hp',hr,hs',← h2]
      funext i
      fin_cases i <;> rfl
  · intro w
    constructor
    · rintro ⟨r,h,rfl⟩
      exact ⟨r^2*s^2,h,atzero r h⟩
    · rintro ⟨x,t,rfl⟩
      obtain ⟨r,hr⟩ := hroot x
      exact ⟨r,t,by rw [atzero,hr]⟩
  · ext y
    constructor
    · rintro ⟨⟨p,r,h⟩,⟨x,z,hx⟩⟩
      have hw : cone p r 0 = x • W := congrArg Prod.fst (h.symm.trans hx)
      refine ⟨x,?_⟩
      rw [h,hw]
      simp [mark,Prod.smul_mk]
    · rintro ⟨x,rfl⟩
      obtain ⟨r,hr⟩ := hroot x
      refine ⟨⟨0,r,?_⟩,⟨x,x • f W,rfl⟩⟩
      rw [atzero,hr,zero_smul,add_zero]
      simp [mark,Prod.smul_mk]
