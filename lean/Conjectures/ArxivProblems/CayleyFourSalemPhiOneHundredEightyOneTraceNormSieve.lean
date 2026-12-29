import Mathlib

open Polynomial

noncomputable def P114 : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * P114 l

def N114 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => N114 l n

noncomputable def M114 : Polynomial ℤ := P114 [-1, 45, 1035, -15180, -178365, 1533939, 12271512, -73629072, -450978066, 2054455634, 10272278170, -37353738800, -158753389900, 476260169700, 1768966344600, -4481381406320, -14844575908435, 32308782859535, 96926348578605, -183649923622620, -505037289962205, 841728816603675, 2142582442263900, -3167295784216200, -7522327487513475, 9929472283517787, 22150361247847371, -26252279997448736, -55317304280338408, 59132290782430712, 118264581564861424, -114449595062769120, -218169540588403635, 191724747789809255, 349615716557887465, -279692573246309972, -489462003181042451, 357174975294274221, 601557853127198688, -401038568751465792, -651687674221131912, 397370533061665800, 624439409096903400, -348524321356411200, -530707489338171600, 271250494550621040, 400978991944396320, -187692294101632320, -269807672771096460, 115631859759041340, 161884603662657876, -63484158299081520, -86680293062207460, 31074067324187580, 41432089765583440, -13559593014190944, -17675898036356052, 5271759063474612, 6726037425812436, -1824010149372864, -2280012686716080, 560658857389200, 687259244541600, -152724276564800, -183746395242025, 36749279048405, 43430966148115, -7778680504140, -9036996468045, 1440680596355, 1646492110120, -231900297200, -260887834350, 32164253550, 35641470150, -3801756816, -4151918628, 377447148, 406481544, -30872016, -32801517, 2024785, 2123555, -102340, -105995, 3741, 3828, -88, -89, 1, 1]

noncomputable def H114 : Polynomial ℤ := P114 [-6839447730858454557453725, 307775147888630455085417625, -6847997040522027625650542145, 100437289927656405176207951460, -1092255527963263406291261474025, 9393397540484065294104848676615, -66536565911762129166576011331528, 399219395470572774999456067989168, -2070950614003596270309678357295626, 9434330574905271898077423627680074, -38209038828366351187213565589381518, 138941959375877640680776602143205520, -457350616278930567240889650277790620, 1372051848836791701722668950833371860, -3773142584301177179737339597782480840, 9558627880229648855334593647715618128, -22403034094288239504690454001876648935, 48759544793450874216090988121731530035, -98873521386719828271517836127156078695, 187339303680100727251296952661979938580, -332527264032178790871052095566262481545, 554212106720297984785086825943770802575, -869105349175012748867522503372531108500, 1284764429215236237456337613681132943000, -1793317015779600581449471318415243570775, 2367178460829072767513302140308121513423, -2958973076036340959391627484433761824129, 3506931053080107803723410351921495495264, -3945297434715121279188837114702396672328, 4217386912971336539822550019164630925592, -4287676694854192148819591533945861733840, 4149364543407282724664120839302446839200, -3825195438453588761799738187006866035655, 3361535385307699214914921437066639849515, -2817757602390277283090446032177215906075, 2254206081912221826472356825741772724860, -1721962979238502784110832015394038141351, 1256567579444312842459255795017271076121, -876290548823007640136055262643948325792, 584193699215338426757370175095965550528, -372423483249778247057828499605787431784, 227087489786450150645017377808406970600, -132467702375429254542922073119986665400, 73935461790937258349537901276271627200, -39488258001977853891234430503478669200, 20182887423233125322186486701777986480, -9872064500494463472805659250928899680, 4620966361933578646845202202562463680, -2069807849616082102234701947961328860, 887060506978320900957729406269140940, -363694807861111569391512737972757372, 142625414847494733094710877636375440, -53484530567810524911127003712670420, 19173699637516980628517227746051660, -6568767468408595215037623697034480, 2149778444206449343103222300847648, -671805763814515419840824763784452, 200363122541171265566561771655012, -56999853826367687572627408630524, 15457587478337000019695568442176, -3993210098570391686954773092336, 981936909484522545972485186640, -229646535282670590907606556640, 51032563396149020201690345920, -10764681341375185141952468005, 2152936268275037028390493601, -407753081112696128488509785, 73030402587348560326300260, -12350729849331063721951545, 1968956932502053636832855, -295343539875297754949240, 41597681672577148584400, -5488582998466650856950, 676674616249313119350, -77726138352744316050, 8290788090959393712, -818169877422320148, 74379079765665468, -6198256644719256, 470753669219184, -32364314951769, 1997797219245, -109635200905, 5283624140, -220151615, 7770057, -225852, 5192, -89, 1]

theorem F114 : ∀ l : List ℤ, ((l.map C).foldr (fun a b => a + X * b) 0) = P114 l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [P114, ih]

theorem C114 : ∀ (l : List ℤ) (n : ℕ), (P114 l).coeff n = N114 l n := by
  intro l
  induction l with
  | nil => intro n; simp [P114, N114]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [P114, N114]
    | succ n =>
      show (C a + X * P114 l).coeff (n + 1) = N114 l n
      rw [coeff_add, coeff_X_mul, ih, coeff_C]
      simp

theorem D114 : ∀ l : List ℤ, (P114 l).natDegree ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => simp [P114]
  | cons a l ih =>
    cases l with
    | nil => simp [P114]
    | cons b l =>
      show (C a + X * P114 (b :: l)).natDegree ≤ l.length + 1
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · have hc0 : (C a).natDegree ≤ 0 := by simp
        omega
      · refine le_trans natDegree_mul_le ?_
        have hx : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih
        omega

theorem E114 : ∀ l : List ℤ, eval 2 (P114 l) = l.foldr (fun a b => a + 2 * b) 0 := by
  intro l
  induction l with
  | nil => simp [P114]
  | cons a l ih => simp [P114, ih]

theorem HC114_0 : M114.coeff 0 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 0 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_1 : M114.coeff 1 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 1 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_2 : M114.coeff 2 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 2 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_3 : M114.coeff 3 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 3 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_4 : M114.coeff 4 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 4 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_5 : M114.coeff 5 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 5 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_6 : M114.coeff 6 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 6 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_7 : M114.coeff 7 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 7 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_8 : M114.coeff 8 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 8 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_9 : M114.coeff 9 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 9 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_10 : M114.coeff 10 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 10 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_11 : M114.coeff 11 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 11 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_12 : M114.coeff 12 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 12 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_13 : M114.coeff 13 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 13 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_14 : M114.coeff 14 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 14 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_15 : M114.coeff 15 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 15 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_16 : M114.coeff 16 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 16 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_17 : M114.coeff 17 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 17 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_18 : M114.coeff 18 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 18 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_19 : M114.coeff 19 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 19 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_20 : M114.coeff 20 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 20 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_21 : M114.coeff 21 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 21 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_22 : M114.coeff 22 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 22 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_23 : M114.coeff 23 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 23 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_24 : M114.coeff 24 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 24 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_25 : M114.coeff 25 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 25 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_26 : M114.coeff 26 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 26 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_27 : M114.coeff 27 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 27 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_28 : M114.coeff 28 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 28 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_29 : M114.coeff 29 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 29 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_30 : M114.coeff 30 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 30 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_31 : M114.coeff 31 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 31 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_32 : M114.coeff 32 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 32 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_33 : M114.coeff 33 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 33 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_34 : M114.coeff 34 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 34 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_35 : M114.coeff 35 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 35 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_36 : M114.coeff 36 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 36 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_37 : M114.coeff 37 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 37 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_38 : M114.coeff 38 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 38 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_39 : M114.coeff 39 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 39 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_40 : M114.coeff 40 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 40 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_41 : M114.coeff 41 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 41 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_42 : M114.coeff 42 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 42 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_43 : M114.coeff 43 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 43 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_44 : M114.coeff 44 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 44 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_45 : M114.coeff 45 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 45 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_46 : M114.coeff 46 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 46 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_47 : M114.coeff 47 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 47 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_48 : M114.coeff 48 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 48 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_49 : M114.coeff 49 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 49 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_50 : M114.coeff 50 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 50 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_51 : M114.coeff 51 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 51 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_52 : M114.coeff 52 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 52 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_53 : M114.coeff 53 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 53 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_54 : M114.coeff 54 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 54 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_55 : M114.coeff 55 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 55 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_56 : M114.coeff 56 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 56 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_57 : M114.coeff 57 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 57 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_58 : M114.coeff 58 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 58 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_59 : M114.coeff 59 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 59 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_60 : M114.coeff 60 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 60 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_61 : M114.coeff 61 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 61 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_62 : M114.coeff 62 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 62 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_63 : M114.coeff 63 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 63 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_64 : M114.coeff 64 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 64 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_65 : M114.coeff 65 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 65 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_66 : M114.coeff 66 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 66 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_67 : M114.coeff 67 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 67 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_68 : M114.coeff 68 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 68 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_69 : M114.coeff 69 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 69 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_70 : M114.coeff 70 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 70 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_71 : M114.coeff 71 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 71 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_72 : M114.coeff 72 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 72 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_73 : M114.coeff 73 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 73 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_74 : M114.coeff 74 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 74 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_75 : M114.coeff 75 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 75 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_76 : M114.coeff 76 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 76 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_77 : M114.coeff 77 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 77 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_78 : M114.coeff 78 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 78 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_79 : M114.coeff 79 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 79 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_80 : M114.coeff 80 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 80 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_81 : M114.coeff 81 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 81 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_82 : M114.coeff 82 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 82 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_83 : M114.coeff 83 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 83 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_84 : M114.coeff 84 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 84 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_85 : M114.coeff 85 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 85 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_86 : M114.coeff 86 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 86 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_87 : M114.coeff 87 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 87 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_88 : M114.coeff 88 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 88 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_89 : M114.coeff 89 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 89 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HC114_90 : M114.coeff 90 = ((X - C (2 : ℤ)) ^ 90 + C 181 * H114).coeff 90 := by
  simp only [M114, H114, C114, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N114, Nat.choose_eq_factorial_div_factorial]

theorem HD1_114 : M114.natDegree ≤ 90 := by
  have hh := D114 [-1, 45, 1035, -15180, -178365, 1533939, 12271512, -73629072, -450978066, 2054455634, 10272278170, -37353738800, -158753389900, 476260169700, 1768966344600, -4481381406320, -14844575908435, 32308782859535, 96926348578605, -183649923622620, -505037289962205, 841728816603675, 2142582442263900, -3167295784216200, -7522327487513475, 9929472283517787, 22150361247847371, -26252279997448736, -55317304280338408, 59132290782430712, 118264581564861424, -114449595062769120, -218169540588403635, 191724747789809255, 349615716557887465, -279692573246309972, -489462003181042451, 357174975294274221, 601557853127198688, -401038568751465792, -651687674221131912, 397370533061665800, 624439409096903400, -348524321356411200, -530707489338171600, 271250494550621040, 400978991944396320, -187692294101632320, -269807672771096460, 115631859759041340, 161884603662657876, -63484158299081520, -86680293062207460, 31074067324187580, 41432089765583440, -13559593014190944, -17675898036356052, 5271759063474612, 6726037425812436, -1824010149372864, -2280012686716080, 560658857389200, 687259244541600, -152724276564800, -183746395242025, 36749279048405, 43430966148115, -7778680504140, -9036996468045, 1440680596355, 1646492110120, -231900297200, -260887834350, 32164253550, 35641470150, -3801756816, -4151918628, 377447148, 406481544, -30872016, -32801517, 2024785, 2123555, -102340, -105995, 3741, 3828, -88, -89, 1, 1]
  simpa [M114] using hh

theorem HDH114 : H114.natDegree ≤ 89 := by
  have hh := D114 [-6839447730858454557453725, 307775147888630455085417625, -6847997040522027625650542145, 100437289927656405176207951460, -1092255527963263406291261474025, 9393397540484065294104848676615, -66536565911762129166576011331528, 399219395470572774999456067989168, -2070950614003596270309678357295626, 9434330574905271898077423627680074, -38209038828366351187213565589381518, 138941959375877640680776602143205520, -457350616278930567240889650277790620, 1372051848836791701722668950833371860, -3773142584301177179737339597782480840, 9558627880229648855334593647715618128, -22403034094288239504690454001876648935, 48759544793450874216090988121731530035, -98873521386719828271517836127156078695, 187339303680100727251296952661979938580, -332527264032178790871052095566262481545, 554212106720297984785086825943770802575, -869105349175012748867522503372531108500, 1284764429215236237456337613681132943000, -1793317015779600581449471318415243570775, 2367178460829072767513302140308121513423, -2958973076036340959391627484433761824129, 3506931053080107803723410351921495495264, -3945297434715121279188837114702396672328, 4217386912971336539822550019164630925592, -4287676694854192148819591533945861733840, 4149364543407282724664120839302446839200, -3825195438453588761799738187006866035655, 3361535385307699214914921437066639849515, -2817757602390277283090446032177215906075, 2254206081912221826472356825741772724860, -1721962979238502784110832015394038141351, 1256567579444312842459255795017271076121, -876290548823007640136055262643948325792, 584193699215338426757370175095965550528, -372423483249778247057828499605787431784, 227087489786450150645017377808406970600, -132467702375429254542922073119986665400, 73935461790937258349537901276271627200, -39488258001977853891234430503478669200, 20182887423233125322186486701777986480, -9872064500494463472805659250928899680, 4620966361933578646845202202562463680, -2069807849616082102234701947961328860, 887060506978320900957729406269140940, -363694807861111569391512737972757372, 142625414847494733094710877636375440, -53484530567810524911127003712670420, 19173699637516980628517227746051660, -6568767468408595215037623697034480, 2149778444206449343103222300847648, -671805763814515419840824763784452, 200363122541171265566561771655012, -56999853826367687572627408630524, 15457587478337000019695568442176, -3993210098570391686954773092336, 981936909484522545972485186640, -229646535282670590907606556640, 51032563396149020201690345920, -10764681341375185141952468005, 2152936268275037028390493601, -407753081112696128488509785, 73030402587348560326300260, -12350729849331063721951545, 1968956932502053636832855, -295343539875297754949240, 41597681672577148584400, -5488582998466650856950, 676674616249313119350, -77726138352744316050, 8290788090959393712, -818169877422320148, 74379079765665468, -6198256644719256, 470753669219184, -32364314951769, 1997797219245, -109635200905, 5283624140, -220151615, 7770057, -225852, 5192, -89, 1]
  simpa [H114] using hh

theorem HD2_114 : ((X - C (2 : ℤ)) ^ 90 + C (181 : ℤ) * H114).natDegree ≤ 90 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_pow_le ?_
    have hx : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
    omega
  · refine le_trans (natDegree_C_mul_le (181 : ℤ) _) ?_
    have hh := HDH114
    omega

theorem HDG114 : ∀ n : ℕ, ¬ n < 91 → M114.coeff n = ((X - C (2 : ℤ)) ^ 90 + C (181 : ℤ) * H114).coeff n := by
  intro n hn
  have h1 := HD1_114
  have h2 := HD2_114
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem HM114 : M114 = (X - C (2 : ℤ)) ^ 90 + C 181 * H114 := by
  ext n
  by_cases hn : n < 91
  ·
    by_cases h0_91 : n < 45
    ·
      by_cases h0_45 : n < 22
      ·
        by_cases h0_22 : n < 11
        ·
          by_cases h0_11 : n < 5
          ·
            by_cases h0_5 : n < 2
            ·
              by_cases h0_2 : n < 1
              ·
                have hnk : n = 0 := by omega
                subst hnk
                exact HC114_0
              ·
                have hnk : n = 1 := by omega
                subst hnk
                exact HC114_1
            ·
              by_cases h2_5 : n < 3
              ·
                have hnk : n = 2 := by omega
                subst hnk
                exact HC114_2
              ·
                by_cases h3_5 : n < 4
                ·
                  have hnk : n = 3 := by omega
                  subst hnk
                  exact HC114_3
                ·
                  have hnk : n = 4 := by omega
                  subst hnk
                  exact HC114_4
          ·
            by_cases h5_11 : n < 8
            ·
              by_cases h5_8 : n < 6
              ·
                have hnk : n = 5 := by omega
                subst hnk
                exact HC114_5
              ·
                by_cases h6_8 : n < 7
                ·
                  have hnk : n = 6 := by omega
                  subst hnk
                  exact HC114_6
                ·
                  have hnk : n = 7 := by omega
                  subst hnk
                  exact HC114_7
            ·
              by_cases h8_11 : n < 9
              ·
                have hnk : n = 8 := by omega
                subst hnk
                exact HC114_8
              ·
                by_cases h9_11 : n < 10
                ·
                  have hnk : n = 9 := by omega
                  subst hnk
                  exact HC114_9
                ·
                  have hnk : n = 10 := by omega
                  subst hnk
                  exact HC114_10
        ·
          by_cases h11_22 : n < 16
          ·
            by_cases h11_16 : n < 13
            ·
              by_cases h11_13 : n < 12
              ·
                have hnk : n = 11 := by omega
                subst hnk
                exact HC114_11
              ·
                have hnk : n = 12 := by omega
                subst hnk
                exact HC114_12
            ·
              by_cases h13_16 : n < 14
              ·
                have hnk : n = 13 := by omega
                subst hnk
                exact HC114_13
              ·
                by_cases h14_16 : n < 15
                ·
                  have hnk : n = 14 := by omega
                  subst hnk
                  exact HC114_14
                ·
                  have hnk : n = 15 := by omega
                  subst hnk
                  exact HC114_15
          ·
            by_cases h16_22 : n < 19
            ·
              by_cases h16_19 : n < 17
              ·
                have hnk : n = 16 := by omega
                subst hnk
                exact HC114_16
              ·
                by_cases h17_19 : n < 18
                ·
                  have hnk : n = 17 := by omega
                  subst hnk
                  exact HC114_17
                ·
                  have hnk : n = 18 := by omega
                  subst hnk
                  exact HC114_18
            ·
              by_cases h19_22 : n < 20
              ·
                have hnk : n = 19 := by omega
                subst hnk
                exact HC114_19
              ·
                by_cases h20_22 : n < 21
                ·
                  have hnk : n = 20 := by omega
                  subst hnk
                  exact HC114_20
                ·
                  have hnk : n = 21 := by omega
                  subst hnk
                  exact HC114_21
      ·
        by_cases h22_45 : n < 33
        ·
          by_cases h22_33 : n < 27
          ·
            by_cases h22_27 : n < 24
            ·
              by_cases h22_24 : n < 23
              ·
                have hnk : n = 22 := by omega
                subst hnk
                exact HC114_22
              ·
                have hnk : n = 23 := by omega
                subst hnk
                exact HC114_23
            ·
              by_cases h24_27 : n < 25
              ·
                have hnk : n = 24 := by omega
                subst hnk
                exact HC114_24
              ·
                by_cases h25_27 : n < 26
                ·
                  have hnk : n = 25 := by omega
                  subst hnk
                  exact HC114_25
                ·
                  have hnk : n = 26 := by omega
                  subst hnk
                  exact HC114_26
          ·
            by_cases h27_33 : n < 30
            ·
              by_cases h27_30 : n < 28
              ·
                have hnk : n = 27 := by omega
                subst hnk
                exact HC114_27
              ·
                by_cases h28_30 : n < 29
                ·
                  have hnk : n = 28 := by omega
                  subst hnk
                  exact HC114_28
                ·
                  have hnk : n = 29 := by omega
                  subst hnk
                  exact HC114_29
            ·
              by_cases h30_33 : n < 31
              ·
                have hnk : n = 30 := by omega
                subst hnk
                exact HC114_30
              ·
                by_cases h31_33 : n < 32
                ·
                  have hnk : n = 31 := by omega
                  subst hnk
                  exact HC114_31
                ·
                  have hnk : n = 32 := by omega
                  subst hnk
                  exact HC114_32
        ·
          by_cases h33_45 : n < 39
          ·
            by_cases h33_39 : n < 36
            ·
              by_cases h33_36 : n < 34
              ·
                have hnk : n = 33 := by omega
                subst hnk
                exact HC114_33
              ·
                by_cases h34_36 : n < 35
                ·
                  have hnk : n = 34 := by omega
                  subst hnk
                  exact HC114_34
                ·
                  have hnk : n = 35 := by omega
                  subst hnk
                  exact HC114_35
            ·
              by_cases h36_39 : n < 37
              ·
                have hnk : n = 36 := by omega
                subst hnk
                exact HC114_36
              ·
                by_cases h37_39 : n < 38
                ·
                  have hnk : n = 37 := by omega
                  subst hnk
                  exact HC114_37
                ·
                  have hnk : n = 38 := by omega
                  subst hnk
                  exact HC114_38
          ·
            by_cases h39_45 : n < 42
            ·
              by_cases h39_42 : n < 40
              ·
                have hnk : n = 39 := by omega
                subst hnk
                exact HC114_39
              ·
                by_cases h40_42 : n < 41
                ·
                  have hnk : n = 40 := by omega
                  subst hnk
                  exact HC114_40
                ·
                  have hnk : n = 41 := by omega
                  subst hnk
                  exact HC114_41
            ·
              by_cases h42_45 : n < 43
              ·
                have hnk : n = 42 := by omega
                subst hnk
                exact HC114_42
              ·
                by_cases h43_45 : n < 44
                ·
                  have hnk : n = 43 := by omega
                  subst hnk
                  exact HC114_43
                ·
                  have hnk : n = 44 := by omega
                  subst hnk
                  exact HC114_44
    ·
      by_cases h45_91 : n < 68
      ·
        by_cases h45_68 : n < 56
        ·
          by_cases h45_56 : n < 50
          ·
            by_cases h45_50 : n < 47
            ·
              by_cases h45_47 : n < 46
              ·
                have hnk : n = 45 := by omega
                subst hnk
                exact HC114_45
              ·
                have hnk : n = 46 := by omega
                subst hnk
                exact HC114_46
            ·
              by_cases h47_50 : n < 48
              ·
                have hnk : n = 47 := by omega
                subst hnk
                exact HC114_47
              ·
                by_cases h48_50 : n < 49
                ·
                  have hnk : n = 48 := by omega
                  subst hnk
                  exact HC114_48
                ·
                  have hnk : n = 49 := by omega
                  subst hnk
                  exact HC114_49
          ·
            by_cases h50_56 : n < 53
            ·
              by_cases h50_53 : n < 51
              ·
                have hnk : n = 50 := by omega
                subst hnk
                exact HC114_50
              ·
                by_cases h51_53 : n < 52
                ·
                  have hnk : n = 51 := by omega
                  subst hnk
                  exact HC114_51
                ·
                  have hnk : n = 52 := by omega
                  subst hnk
                  exact HC114_52
            ·
              by_cases h53_56 : n < 54
              ·
                have hnk : n = 53 := by omega
                subst hnk
                exact HC114_53
              ·
                by_cases h54_56 : n < 55
                ·
                  have hnk : n = 54 := by omega
                  subst hnk
                  exact HC114_54
                ·
                  have hnk : n = 55 := by omega
                  subst hnk
                  exact HC114_55
        ·
          by_cases h56_68 : n < 62
          ·
            by_cases h56_62 : n < 59
            ·
              by_cases h56_59 : n < 57
              ·
                have hnk : n = 56 := by omega
                subst hnk
                exact HC114_56
              ·
                by_cases h57_59 : n < 58
                ·
                  have hnk : n = 57 := by omega
                  subst hnk
                  exact HC114_57
                ·
                  have hnk : n = 58 := by omega
                  subst hnk
                  exact HC114_58
            ·
              by_cases h59_62 : n < 60
              ·
                have hnk : n = 59 := by omega
                subst hnk
                exact HC114_59
              ·
                by_cases h60_62 : n < 61
                ·
                  have hnk : n = 60 := by omega
                  subst hnk
                  exact HC114_60
                ·
                  have hnk : n = 61 := by omega
                  subst hnk
                  exact HC114_61
          ·
            by_cases h62_68 : n < 65
            ·
              by_cases h62_65 : n < 63
              ·
                have hnk : n = 62 := by omega
                subst hnk
                exact HC114_62
              ·
                by_cases h63_65 : n < 64
                ·
                  have hnk : n = 63 := by omega
                  subst hnk
                  exact HC114_63
                ·
                  have hnk : n = 64 := by omega
                  subst hnk
                  exact HC114_64
            ·
              by_cases h65_68 : n < 66
              ·
                have hnk : n = 65 := by omega
                subst hnk
                exact HC114_65
              ·
                by_cases h66_68 : n < 67
                ·
                  have hnk : n = 66 := by omega
                  subst hnk
                  exact HC114_66
                ·
                  have hnk : n = 67 := by omega
                  subst hnk
                  exact HC114_67
      ·
        by_cases h68_91 : n < 79
        ·
          by_cases h68_79 : n < 73
          ·
            by_cases h68_73 : n < 70
            ·
              by_cases h68_70 : n < 69
              ·
                have hnk : n = 68 := by omega
                subst hnk
                exact HC114_68
              ·
                have hnk : n = 69 := by omega
                subst hnk
                exact HC114_69
            ·
              by_cases h70_73 : n < 71
              ·
                have hnk : n = 70 := by omega
                subst hnk
                exact HC114_70
              ·
                by_cases h71_73 : n < 72
                ·
                  have hnk : n = 71 := by omega
                  subst hnk
                  exact HC114_71
                ·
                  have hnk : n = 72 := by omega
                  subst hnk
                  exact HC114_72
          ·
            by_cases h73_79 : n < 76
            ·
              by_cases h73_76 : n < 74
              ·
                have hnk : n = 73 := by omega
                subst hnk
                exact HC114_73
              ·
                by_cases h74_76 : n < 75
                ·
                  have hnk : n = 74 := by omega
                  subst hnk
                  exact HC114_74
                ·
                  have hnk : n = 75 := by omega
                  subst hnk
                  exact HC114_75
            ·
              by_cases h76_79 : n < 77
              ·
                have hnk : n = 76 := by omega
                subst hnk
                exact HC114_76
              ·
                by_cases h77_79 : n < 78
                ·
                  have hnk : n = 77 := by omega
                  subst hnk
                  exact HC114_77
                ·
                  have hnk : n = 78 := by omega
                  subst hnk
                  exact HC114_78
        ·
          by_cases h79_91 : n < 85
          ·
            by_cases h79_85 : n < 82
            ·
              by_cases h79_82 : n < 80
              ·
                have hnk : n = 79 := by omega
                subst hnk
                exact HC114_79
              ·
                by_cases h80_82 : n < 81
                ·
                  have hnk : n = 80 := by omega
                  subst hnk
                  exact HC114_80
                ·
                  have hnk : n = 81 := by omega
                  subst hnk
                  exact HC114_81
            ·
              by_cases h82_85 : n < 83
              ·
                have hnk : n = 82 := by omega
                subst hnk
                exact HC114_82
              ·
                by_cases h83_85 : n < 84
                ·
                  have hnk : n = 83 := by omega
                  subst hnk
                  exact HC114_83
                ·
                  have hnk : n = 84 := by omega
                  subst hnk
                  exact HC114_84
          ·
            by_cases h85_91 : n < 88
            ·
              by_cases h85_88 : n < 86
              ·
                have hnk : n = 85 := by omega
                subst hnk
                exact HC114_85
              ·
                by_cases h86_88 : n < 87
                ·
                  have hnk : n = 86 := by omega
                  subst hnk
                  exact HC114_86
                ·
                  have hnk : n = 87 := by omega
                  subst hnk
                  exact HC114_87
            ·
              by_cases h88_91 : n < 89
              ·
                have hnk : n = 88 := by omega
                subst hnk
                exact HC114_88
              ·
                by_cases h89_91 : n < 90
                ·
                  have hnk : n = 89 := by omega
                  subst hnk
                  exact HC114_89
                ·
                  have hnk : n = 90 := by omega
                  subst hnk
                  exact HC114_90
  · exact HDG114 n hn

theorem MM114 : Polynomial.map (Int.castRingHom (ZMod 181)) M114 = (X - C (2 : ZMod 181)) ^ 90 := by
  rw [HM114]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 181) 181 = 0 by decide, show Int.castRingHom (ZMod 181) 2 = 2 by decide]
  have h181p : (181 : Polynomial (ZMod 181)) = 0 := by
    rw [← Polynomial.C_ofNat, show (181 : ZMod 181) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 181)) = C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h181p, h2p]
  simp

theorem G114 : ∀ (u v : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 181)) u = (X - C (2 : ZMod 181)) ^ 90 → (Polynomial.map (Int.castRingHom (ZMod 181)) v).natDegree ≤ 89 → ((Polynomial.resultant u v 90 89 : ℤ) : ZMod 181) = ((eval 2 v : ℤ) : ZMod 181) ^ 90 := by
  intro u v hm hd
  have h1 := Polynomial.resultant_map_map u v 90 89 (Int.castRingHom (ZMod 181))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 181) (Polynomial.resultant u v 90 89) = ((eval 2 v : ℤ) : ZMod 181) ^ 90
  rw [← h1]
  congr 1
  have h2 : (2 : ZMod 181) = ((2 : ℤ) : ZMod 181) := by decide
  rw [h2, Polynomial.eval_intCast_map]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiOneHundredEightyOneTraceNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([-1, 45, 1035, -15180, -178365, 1533939, 12271512, -73629072, -450978066, 2054455634, 10272278170, -37353738800, -158753389900, 476260169700, 1768966344600, -4481381406320, -14844575908435, 32308782859535, 96926348578605, -183649923622620, -505037289962205, 841728816603675, 2142582442263900, -3167295784216200, -7522327487513475, 9929472283517787, 22150361247847371, -26252279997448736, -55317304280338408, 59132290782430712, 118264581564861424, -114449595062769120, -218169540588403635, 191724747789809255, 349615716557887465, -279692573246309972, -489462003181042451, 357174975294274221, 601557853127198688, -401038568751465792, -651687674221131912, 397370533061665800, 624439409096903400, -348524321356411200, -530707489338171600, 271250494550621040, 400978991944396320, -187692294101632320, -269807672771096460, 115631859759041340, 161884603662657876, -63484158299081520, -86680293062207460, 31074067324187580, 41432089765583440, -13559593014190944, -17675898036356052, 5271759063474612, 6726037425812436, -1824010149372864, -2280012686716080, 560658857389200, 687259244541600, -152724276564800, -183746395242025, 36749279048405, 43430966148115, -7778680504140, -9036996468045, 1440680596355, 1646492110120, -231900297200, -260887834350, 32164253550, 35641470150, -3801756816, -4151918628, 377447148, 406481544, -30872016, -32801517, 2024785, 2123555, -102340, -105995, 3741, 3828, -88, -89, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 90 89 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn].foldr (fun a b => a + 2 * b) 0) = sgn + 181 * wit) → res = 1 := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn sgn res hsgn hres hvals hcong
  obtain ⟨wit, hwit⟩ := hcong
  have hd : (P114 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn]).natDegree ≤ 89 := by
    have hh := D114 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn]
    simpa using hh
  have heval : eval 2 (P114 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn]) = ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn].foldr (fun a b => a + 2 * b) 0) := E114 _
  have hG := G114 _ _ MM114 (le_trans natDegree_map_le hd)
  rw [heval] at hG
  have key : ((res : ℤ) : ZMod 181) = ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn].foldr (fun a b => a + 2 * b) 0) : ℤ) : ZMod 181) ^ 90 := by
    rw [hres, F114, F114]
    exact hG
  have hmod : ((res : ℤ) : ZMod 181) = ((1 : ℤ) : ZMod 181) := by
    rw [key, hwit]
    push_cast
    rw [show (181 : ZMod 181) = 0 by decide]
    simp
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (181 : ℤ) ∣ res - 1 := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res 1 181).mp hmod
    have hd2 := (Int.modEq_iff_dvd).mp hmeq
    have hneg : 1 - res = - (res - 1) := by ring
    rw [hneg] at hd2
    exact dvd_neg.mp hd2
  obtain ⟨w114, hk⟩ := hdvd
  rcases hvals with h | h | h | h | h | h <;> rcases hsgn with h2 | h2 <;> omega
