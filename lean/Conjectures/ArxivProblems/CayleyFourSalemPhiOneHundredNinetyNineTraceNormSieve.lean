import Mathlib

open Polynomial

noncomputable def P118 : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * P118 l

def N118 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => N118 l n

noncomputable def M118 : Polynomial ℤ := P118 [-1, -50, 1225, 20825, -249900, -2598960, 20358520, 154143080, -886322710, -5317936260, 23930713170, 119653565850, -438729741450, -1889912732400, 5804731963800, 22057981462440, -57902201338905, -197548686920970, 449972009097765, 1397281501935165, -2794563003870330, -7984465725343800, 14154280149473100, 37539612570341700, -59437719903041025, -147405545359541742, 209769429934732479, 489462003181042451, -629308289804197437, -1388818294740297792, 1620288010530347424, 3397378086595889760, -3609714217008132870, -7219428434016265740, 7007092303604022630, 13413576695470557606, -11923179284862717872, -21912870037044995008, 17876288714431443296, 31627280033224861216, -23720460024918645912, -40498346384007444240, 27963143931814663880, 46171702771135840360, -29381992672540989320, -47011188276065582912, 27593523553342842144, 42858025944553776096, -23214764053299962052, -35059031427432595752, 17529515713716297876, 25778699578994555700, -11897861344151333400, -17061084191613232800, 7266758081613043600, 10173461314258261040, -3996716944887173980, -5469191608792974920, 1980224548011249540, 2651487106659130740, -883829035553043580, -1159120046626942400, 355214207837288800, 456703981505085600, -128447994798305325, -162042085745554410, 41738112995067045, 51705423561053205, -12165982014365460, -14810760713140560, 3173734438530120, 3799541229226200, -738799683460650, -870366750378300, 152902266958350, 177366629671686, -28005257316582, -32006008361808, 4513667845896, 5085018206136, -635627275767, -706252528630, 77515521435, 84986896995, -8093990190, -8760554088, 713068356, 762245484, -51971283, -54891018, 3049501, 3183545, -138415, -142880, 4560, 4656, -97, -98, 1, 1]

noncomputable def H118 : Polynomial ℤ := P118 [3185051759367410556524379913, -157660062088686822547956805694, 3862671521172827152424941739503, -62446522925627372297536558121761, 749358275107528467570438697461132, -7118903613521520441919167625905744, 55764744972585243461700146402928328, -370437234460744831567008115389426856, 2130014098149282781510296663489204422, -10768404607310262950968722021022440284, 48457820732896183279359249094600981278, -196033911146716377811953325881616210026, 718791007537960051977162194899259436762, -2405185294453943250846658113718242336144, 7387354832965682841886164206420315746728, -20930838693402768052010798584664070216936, 54943451570182266136528346284743184319457, -134126661186033179097995668873281955878054, 305510728257075574612101245766920010611123, -651220236547976882725794760701856548694821, 1302440473095953765451589521403713097389642, -2449828508918579701682751718897330897563144, 4342877811264754925710332592590722954771028, -7269599814508394114775991513376769290606436, 11510199706304957348395319896179884710126857, -17265299559457436022592979845458581463251106, 24569849373074043570613086703152596697703497, -33214796374711207049162135724451298685141163, 42704738196057266206065603074294526880895781, -52276489860690791390183755498348615488755136, 60989238170805923288547714748073384736880992, -67875119899767882369512779290270573166361952, 72117314893503375017607327995912483989259574, -73210001482798880699692287565694706731644308, 71056766145069501855583690872586038886595946, -65981282848993108865899141424442860343210198, 58650029199104985658577014599504764749520176, -49931781615454244547166917995837560325439040, 40733821844186357393741433101867483423384480, -31855937596094458987413171812020868902500128, 23891953197070844240559878859015651676875096, -17190551690575363538939425321980286266515568, 11869666643492512919743888912795911945927416, -7867104635803177167737228372863058710502312, 5006339313692930924923690782731037361228744, -3059429580590124454120033582579996971206336, 1795752145128986092635671885427389526577632, -1012498549913151733081814705682213740061408, 548436714536290522085982965577865775866596, -285410943279089965575358718971787835399576, 142705471639544982787679359485893917699788, -68554589317036315260747755738167531872468, 31640579684785991658806656494538860864216, -14029313633820203848716271255704439735392, 5975448399590086824453226645948187294704, -2444501618014126428185344839178061956528, 960339921362692525358528329677095768636, -362233479110489285880883463974210572152, 131153501057246120749975047301007276124, -45570284265653313141923700972824466708, 15190094755217771047307900324274822236, -4855849962733549761031901161330091072, 1488083053095765249348485839762447264, -436976769559867573218561602090263968, 122899716438712754967720450587886741, -33088385195038049415374336656725702, 8522765883570406667596420047944499, -2098890105655398656633908571545533, 493856495448329095678566722716596, -110938777963030449117402539265072, 23772595277792239096586258413944, -4854966641239260074839908841368, 944021291352078347885537830266, -174579279907576137888419211492, 30669332956736348547965537154, -5111555492789390405312476470, 807087709387798485049338390, -120539073479996059489559088, 16999100106153290440835256, -2259374064741864465757560, 282421758092733058219695, -33123539529398541564506, 3635510436153498464397, -372311309726096134779, 35458219973913917598, -3128666468334133848, 254658898585336476, -19026239545381068, 1297243605366891, -80166739949478, 4453707774971, -220238279809, 9575577383, -360371936, 11501232, -302640, 6305, -98, 1]

theorem F118 : ∀ l : List ℤ, ((l.map C).foldr (fun a b => a + X * b) 0) = P118 l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [P118, ih]

theorem C118 : ∀ (l : List ℤ) (n : ℕ), (P118 l).coeff n = N118 l n := by
  intro l
  induction l with
  | nil => intro n; simp [P118, N118]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [P118, N118]
    | succ n =>
      show (C a + X * P118 l).coeff (n + 1) = N118 l n
      rw [coeff_add, coeff_X_mul, ih, coeff_C]
      simp

theorem D118 : ∀ l : List ℤ, (P118 l).natDegree ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => simp [P118]
  | cons a l ih =>
    cases l with
    | nil => simp [P118]
    | cons b l =>
      show (C a + X * P118 (b :: l)).natDegree ≤ l.length + 1
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · have hc0 : (C a).natDegree ≤ 0 := by simp
        omega
      · refine le_trans natDegree_mul_le ?_
        have hx : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih
        omega

theorem E118 : ∀ l : List ℤ, eval 2 (P118 l) = l.foldr (fun a b => a + 2 * b) 0 := by
  intro l
  induction l with
  | nil => simp [P118]
  | cons a l ih => simp [P118, ih]

theorem HC118_0 : M118.coeff 0 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 0 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_1 : M118.coeff 1 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 1 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_2 : M118.coeff 2 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 2 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_3 : M118.coeff 3 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 3 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_4 : M118.coeff 4 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 4 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_5 : M118.coeff 5 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 5 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_6 : M118.coeff 6 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 6 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_7 : M118.coeff 7 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 7 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_8 : M118.coeff 8 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 8 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_9 : M118.coeff 9 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 9 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_10 : M118.coeff 10 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 10 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_11 : M118.coeff 11 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 11 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_12 : M118.coeff 12 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 12 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_13 : M118.coeff 13 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 13 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_14 : M118.coeff 14 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 14 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_15 : M118.coeff 15 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 15 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_16 : M118.coeff 16 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 16 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_17 : M118.coeff 17 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 17 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_18 : M118.coeff 18 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 18 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_19 : M118.coeff 19 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 19 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_20 : M118.coeff 20 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 20 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_21 : M118.coeff 21 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 21 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_22 : M118.coeff 22 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 22 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_23 : M118.coeff 23 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 23 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_24 : M118.coeff 24 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 24 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_25 : M118.coeff 25 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 25 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_26 : M118.coeff 26 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 26 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_27 : M118.coeff 27 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 27 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_28 : M118.coeff 28 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 28 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_29 : M118.coeff 29 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 29 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_30 : M118.coeff 30 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 30 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_31 : M118.coeff 31 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 31 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_32 : M118.coeff 32 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 32 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_33 : M118.coeff 33 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 33 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_34 : M118.coeff 34 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 34 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_35 : M118.coeff 35 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 35 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_36 : M118.coeff 36 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 36 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_37 : M118.coeff 37 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 37 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_38 : M118.coeff 38 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 38 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_39 : M118.coeff 39 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 39 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_40 : M118.coeff 40 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 40 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_41 : M118.coeff 41 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 41 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_42 : M118.coeff 42 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 42 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_43 : M118.coeff 43 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 43 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_44 : M118.coeff 44 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 44 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_45 : M118.coeff 45 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 45 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_46 : M118.coeff 46 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 46 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_47 : M118.coeff 47 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 47 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_48 : M118.coeff 48 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 48 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_49 : M118.coeff 49 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 49 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_50 : M118.coeff 50 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 50 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_51 : M118.coeff 51 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 51 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_52 : M118.coeff 52 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 52 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_53 : M118.coeff 53 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 53 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_54 : M118.coeff 54 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 54 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_55 : M118.coeff 55 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 55 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_56 : M118.coeff 56 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 56 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_57 : M118.coeff 57 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 57 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_58 : M118.coeff 58 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 58 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_59 : M118.coeff 59 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 59 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_60 : M118.coeff 60 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 60 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_61 : M118.coeff 61 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 61 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_62 : M118.coeff 62 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 62 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_63 : M118.coeff 63 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 63 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_64 : M118.coeff 64 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 64 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_65 : M118.coeff 65 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 65 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_66 : M118.coeff 66 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 66 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_67 : M118.coeff 67 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 67 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_68 : M118.coeff 68 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 68 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_69 : M118.coeff 69 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 69 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_70 : M118.coeff 70 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 70 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_71 : M118.coeff 71 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 71 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_72 : M118.coeff 72 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 72 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_73 : M118.coeff 73 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 73 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_74 : M118.coeff 74 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 74 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_75 : M118.coeff 75 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 75 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_76 : M118.coeff 76 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 76 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_77 : M118.coeff 77 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 77 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_78 : M118.coeff 78 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 78 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_79 : M118.coeff 79 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 79 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_80 : M118.coeff 80 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 80 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_81 : M118.coeff 81 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 81 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_82 : M118.coeff 82 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 82 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_83 : M118.coeff 83 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 83 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_84 : M118.coeff 84 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 84 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_85 : M118.coeff 85 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 85 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_86 : M118.coeff 86 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 86 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_87 : M118.coeff 87 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 87 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_88 : M118.coeff 88 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 88 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_89 : M118.coeff 89 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 89 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_90 : M118.coeff 90 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 90 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_91 : M118.coeff 91 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 91 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_92 : M118.coeff 92 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 92 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_93 : M118.coeff 93 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 93 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_94 : M118.coeff 94 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 94 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_95 : M118.coeff 95 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 95 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_96 : M118.coeff 96 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 96 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_97 : M118.coeff 97 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 97 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_98 : M118.coeff 98 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 98 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HC118_99 : M118.coeff 99 = ((X - C (2 : ℤ)) ^ 99 + C 199 * H118).coeff 99 := by
  simp only [M118, H118, C118, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N118, Nat.choose_eq_factorial_div_factorial]

theorem HD1_118 : M118.natDegree ≤ 99 := by
  have hh := D118 [-1, -50, 1225, 20825, -249900, -2598960, 20358520, 154143080, -886322710, -5317936260, 23930713170, 119653565850, -438729741450, -1889912732400, 5804731963800, 22057981462440, -57902201338905, -197548686920970, 449972009097765, 1397281501935165, -2794563003870330, -7984465725343800, 14154280149473100, 37539612570341700, -59437719903041025, -147405545359541742, 209769429934732479, 489462003181042451, -629308289804197437, -1388818294740297792, 1620288010530347424, 3397378086595889760, -3609714217008132870, -7219428434016265740, 7007092303604022630, 13413576695470557606, -11923179284862717872, -21912870037044995008, 17876288714431443296, 31627280033224861216, -23720460024918645912, -40498346384007444240, 27963143931814663880, 46171702771135840360, -29381992672540989320, -47011188276065582912, 27593523553342842144, 42858025944553776096, -23214764053299962052, -35059031427432595752, 17529515713716297876, 25778699578994555700, -11897861344151333400, -17061084191613232800, 7266758081613043600, 10173461314258261040, -3996716944887173980, -5469191608792974920, 1980224548011249540, 2651487106659130740, -883829035553043580, -1159120046626942400, 355214207837288800, 456703981505085600, -128447994798305325, -162042085745554410, 41738112995067045, 51705423561053205, -12165982014365460, -14810760713140560, 3173734438530120, 3799541229226200, -738799683460650, -870366750378300, 152902266958350, 177366629671686, -28005257316582, -32006008361808, 4513667845896, 5085018206136, -635627275767, -706252528630, 77515521435, 84986896995, -8093990190, -8760554088, 713068356, 762245484, -51971283, -54891018, 3049501, 3183545, -138415, -142880, 4560, 4656, -97, -98, 1, 1]
  simpa [M118] using hh

theorem HDH118 : H118.natDegree ≤ 98 := by
  have hh := D118 [3185051759367410556524379913, -157660062088686822547956805694, 3862671521172827152424941739503, -62446522925627372297536558121761, 749358275107528467570438697461132, -7118903613521520441919167625905744, 55764744972585243461700146402928328, -370437234460744831567008115389426856, 2130014098149282781510296663489204422, -10768404607310262950968722021022440284, 48457820732896183279359249094600981278, -196033911146716377811953325881616210026, 718791007537960051977162194899259436762, -2405185294453943250846658113718242336144, 7387354832965682841886164206420315746728, -20930838693402768052010798584664070216936, 54943451570182266136528346284743184319457, -134126661186033179097995668873281955878054, 305510728257075574612101245766920010611123, -651220236547976882725794760701856548694821, 1302440473095953765451589521403713097389642, -2449828508918579701682751718897330897563144, 4342877811264754925710332592590722954771028, -7269599814508394114775991513376769290606436, 11510199706304957348395319896179884710126857, -17265299559457436022592979845458581463251106, 24569849373074043570613086703152596697703497, -33214796374711207049162135724451298685141163, 42704738196057266206065603074294526880895781, -52276489860690791390183755498348615488755136, 60989238170805923288547714748073384736880992, -67875119899767882369512779290270573166361952, 72117314893503375017607327995912483989259574, -73210001482798880699692287565694706731644308, 71056766145069501855583690872586038886595946, -65981282848993108865899141424442860343210198, 58650029199104985658577014599504764749520176, -49931781615454244547166917995837560325439040, 40733821844186357393741433101867483423384480, -31855937596094458987413171812020868902500128, 23891953197070844240559878859015651676875096, -17190551690575363538939425321980286266515568, 11869666643492512919743888912795911945927416, -7867104635803177167737228372863058710502312, 5006339313692930924923690782731037361228744, -3059429580590124454120033582579996971206336, 1795752145128986092635671885427389526577632, -1012498549913151733081814705682213740061408, 548436714536290522085982965577865775866596, -285410943279089965575358718971787835399576, 142705471639544982787679359485893917699788, -68554589317036315260747755738167531872468, 31640579684785991658806656494538860864216, -14029313633820203848716271255704439735392, 5975448399590086824453226645948187294704, -2444501618014126428185344839178061956528, 960339921362692525358528329677095768636, -362233479110489285880883463974210572152, 131153501057246120749975047301007276124, -45570284265653313141923700972824466708, 15190094755217771047307900324274822236, -4855849962733549761031901161330091072, 1488083053095765249348485839762447264, -436976769559867573218561602090263968, 122899716438712754967720450587886741, -33088385195038049415374336656725702, 8522765883570406667596420047944499, -2098890105655398656633908571545533, 493856495448329095678566722716596, -110938777963030449117402539265072, 23772595277792239096586258413944, -4854966641239260074839908841368, 944021291352078347885537830266, -174579279907576137888419211492, 30669332956736348547965537154, -5111555492789390405312476470, 807087709387798485049338390, -120539073479996059489559088, 16999100106153290440835256, -2259374064741864465757560, 282421758092733058219695, -33123539529398541564506, 3635510436153498464397, -372311309726096134779, 35458219973913917598, -3128666468334133848, 254658898585336476, -19026239545381068, 1297243605366891, -80166739949478, 4453707774971, -220238279809, 9575577383, -360371936, 11501232, -302640, 6305, -98, 1]
  simpa [H118] using hh

theorem HD2_118 : ((X - C (2 : ℤ)) ^ 99 + C (199 : ℤ) * H118).natDegree ≤ 99 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_pow_le ?_
    have hx : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
    omega
  · refine le_trans (natDegree_C_mul_le (199 : ℤ) _) ?_
    have hh := HDH118
    omega

theorem HDG118 : ∀ n : ℕ, ¬ n < 100 → M118.coeff n = ((X - C (2 : ℤ)) ^ 99 + C (199 : ℤ) * H118).coeff n := by
  intro n hn
  have h1 := HD1_118
  have h2 := HD2_118
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem HM118 : M118 = (X - C (2 : ℤ)) ^ 99 + C 199 * H118 := by
  ext n
  by_cases hn : n < 100
  ·
    by_cases h0_100 : n < 50
    ·
      by_cases h0_50 : n < 25
      ·
        by_cases h0_25 : n < 12
        ·
          by_cases h0_12 : n < 6
          ·
            by_cases h0_6 : n < 3
            ·
              by_cases h0_3 : n < 1
              ·
                have hnk : n = 0 := by omega
                subst hnk
                exact HC118_0
              ·
                by_cases h1_3 : n < 2
                ·
                  have hnk : n = 1 := by omega
                  subst hnk
                  exact HC118_1
                ·
                  have hnk : n = 2 := by omega
                  subst hnk
                  exact HC118_2
            ·
              by_cases h3_6 : n < 4
              ·
                have hnk : n = 3 := by omega
                subst hnk
                exact HC118_3
              ·
                by_cases h4_6 : n < 5
                ·
                  have hnk : n = 4 := by omega
                  subst hnk
                  exact HC118_4
                ·
                  have hnk : n = 5 := by omega
                  subst hnk
                  exact HC118_5
          ·
            by_cases h6_12 : n < 9
            ·
              by_cases h6_9 : n < 7
              ·
                have hnk : n = 6 := by omega
                subst hnk
                exact HC118_6
              ·
                by_cases h7_9 : n < 8
                ·
                  have hnk : n = 7 := by omega
                  subst hnk
                  exact HC118_7
                ·
                  have hnk : n = 8 := by omega
                  subst hnk
                  exact HC118_8
            ·
              by_cases h9_12 : n < 10
              ·
                have hnk : n = 9 := by omega
                subst hnk
                exact HC118_9
              ·
                by_cases h10_12 : n < 11
                ·
                  have hnk : n = 10 := by omega
                  subst hnk
                  exact HC118_10
                ·
                  have hnk : n = 11 := by omega
                  subst hnk
                  exact HC118_11
        ·
          by_cases h12_25 : n < 18
          ·
            by_cases h12_18 : n < 15
            ·
              by_cases h12_15 : n < 13
              ·
                have hnk : n = 12 := by omega
                subst hnk
                exact HC118_12
              ·
                by_cases h13_15 : n < 14
                ·
                  have hnk : n = 13 := by omega
                  subst hnk
                  exact HC118_13
                ·
                  have hnk : n = 14 := by omega
                  subst hnk
                  exact HC118_14
            ·
              by_cases h15_18 : n < 16
              ·
                have hnk : n = 15 := by omega
                subst hnk
                exact HC118_15
              ·
                by_cases h16_18 : n < 17
                ·
                  have hnk : n = 16 := by omega
                  subst hnk
                  exact HC118_16
                ·
                  have hnk : n = 17 := by omega
                  subst hnk
                  exact HC118_17
          ·
            by_cases h18_25 : n < 21
            ·
              by_cases h18_21 : n < 19
              ·
                have hnk : n = 18 := by omega
                subst hnk
                exact HC118_18
              ·
                by_cases h19_21 : n < 20
                ·
                  have hnk : n = 19 := by omega
                  subst hnk
                  exact HC118_19
                ·
                  have hnk : n = 20 := by omega
                  subst hnk
                  exact HC118_20
            ·
              by_cases h21_25 : n < 23
              ·
                by_cases h21_23 : n < 22
                ·
                  have hnk : n = 21 := by omega
                  subst hnk
                  exact HC118_21
                ·
                  have hnk : n = 22 := by omega
                  subst hnk
                  exact HC118_22
              ·
                by_cases h23_25 : n < 24
                ·
                  have hnk : n = 23 := by omega
                  subst hnk
                  exact HC118_23
                ·
                  have hnk : n = 24 := by omega
                  subst hnk
                  exact HC118_24
      ·
        by_cases h25_50 : n < 37
        ·
          by_cases h25_37 : n < 31
          ·
            by_cases h25_31 : n < 28
            ·
              by_cases h25_28 : n < 26
              ·
                have hnk : n = 25 := by omega
                subst hnk
                exact HC118_25
              ·
                by_cases h26_28 : n < 27
                ·
                  have hnk : n = 26 := by omega
                  subst hnk
                  exact HC118_26
                ·
                  have hnk : n = 27 := by omega
                  subst hnk
                  exact HC118_27
            ·
              by_cases h28_31 : n < 29
              ·
                have hnk : n = 28 := by omega
                subst hnk
                exact HC118_28
              ·
                by_cases h29_31 : n < 30
                ·
                  have hnk : n = 29 := by omega
                  subst hnk
                  exact HC118_29
                ·
                  have hnk : n = 30 := by omega
                  subst hnk
                  exact HC118_30
          ·
            by_cases h31_37 : n < 34
            ·
              by_cases h31_34 : n < 32
              ·
                have hnk : n = 31 := by omega
                subst hnk
                exact HC118_31
              ·
                by_cases h32_34 : n < 33
                ·
                  have hnk : n = 32 := by omega
                  subst hnk
                  exact HC118_32
                ·
                  have hnk : n = 33 := by omega
                  subst hnk
                  exact HC118_33
            ·
              by_cases h34_37 : n < 35
              ·
                have hnk : n = 34 := by omega
                subst hnk
                exact HC118_34
              ·
                by_cases h35_37 : n < 36
                ·
                  have hnk : n = 35 := by omega
                  subst hnk
                  exact HC118_35
                ·
                  have hnk : n = 36 := by omega
                  subst hnk
                  exact HC118_36
        ·
          by_cases h37_50 : n < 43
          ·
            by_cases h37_43 : n < 40
            ·
              by_cases h37_40 : n < 38
              ·
                have hnk : n = 37 := by omega
                subst hnk
                exact HC118_37
              ·
                by_cases h38_40 : n < 39
                ·
                  have hnk : n = 38 := by omega
                  subst hnk
                  exact HC118_38
                ·
                  have hnk : n = 39 := by omega
                  subst hnk
                  exact HC118_39
            ·
              by_cases h40_43 : n < 41
              ·
                have hnk : n = 40 := by omega
                subst hnk
                exact HC118_40
              ·
                by_cases h41_43 : n < 42
                ·
                  have hnk : n = 41 := by omega
                  subst hnk
                  exact HC118_41
                ·
                  have hnk : n = 42 := by omega
                  subst hnk
                  exact HC118_42
          ·
            by_cases h43_50 : n < 46
            ·
              by_cases h43_46 : n < 44
              ·
                have hnk : n = 43 := by omega
                subst hnk
                exact HC118_43
              ·
                by_cases h44_46 : n < 45
                ·
                  have hnk : n = 44 := by omega
                  subst hnk
                  exact HC118_44
                ·
                  have hnk : n = 45 := by omega
                  subst hnk
                  exact HC118_45
            ·
              by_cases h46_50 : n < 48
              ·
                by_cases h46_48 : n < 47
                ·
                  have hnk : n = 46 := by omega
                  subst hnk
                  exact HC118_46
                ·
                  have hnk : n = 47 := by omega
                  subst hnk
                  exact HC118_47
              ·
                by_cases h48_50 : n < 49
                ·
                  have hnk : n = 48 := by omega
                  subst hnk
                  exact HC118_48
                ·
                  have hnk : n = 49 := by omega
                  subst hnk
                  exact HC118_49
    ·
      by_cases h50_100 : n < 75
      ·
        by_cases h50_75 : n < 62
        ·
          by_cases h50_62 : n < 56
          ·
            by_cases h50_56 : n < 53
            ·
              by_cases h50_53 : n < 51
              ·
                have hnk : n = 50 := by omega
                subst hnk
                exact HC118_50
              ·
                by_cases h51_53 : n < 52
                ·
                  have hnk : n = 51 := by omega
                  subst hnk
                  exact HC118_51
                ·
                  have hnk : n = 52 := by omega
                  subst hnk
                  exact HC118_52
            ·
              by_cases h53_56 : n < 54
              ·
                have hnk : n = 53 := by omega
                subst hnk
                exact HC118_53
              ·
                by_cases h54_56 : n < 55
                ·
                  have hnk : n = 54 := by omega
                  subst hnk
                  exact HC118_54
                ·
                  have hnk : n = 55 := by omega
                  subst hnk
                  exact HC118_55
          ·
            by_cases h56_62 : n < 59
            ·
              by_cases h56_59 : n < 57
              ·
                have hnk : n = 56 := by omega
                subst hnk
                exact HC118_56
              ·
                by_cases h57_59 : n < 58
                ·
                  have hnk : n = 57 := by omega
                  subst hnk
                  exact HC118_57
                ·
                  have hnk : n = 58 := by omega
                  subst hnk
                  exact HC118_58
            ·
              by_cases h59_62 : n < 60
              ·
                have hnk : n = 59 := by omega
                subst hnk
                exact HC118_59
              ·
                by_cases h60_62 : n < 61
                ·
                  have hnk : n = 60 := by omega
                  subst hnk
                  exact HC118_60
                ·
                  have hnk : n = 61 := by omega
                  subst hnk
                  exact HC118_61
        ·
          by_cases h62_75 : n < 68
          ·
            by_cases h62_68 : n < 65
            ·
              by_cases h62_65 : n < 63
              ·
                have hnk : n = 62 := by omega
                subst hnk
                exact HC118_62
              ·
                by_cases h63_65 : n < 64
                ·
                  have hnk : n = 63 := by omega
                  subst hnk
                  exact HC118_63
                ·
                  have hnk : n = 64 := by omega
                  subst hnk
                  exact HC118_64
            ·
              by_cases h65_68 : n < 66
              ·
                have hnk : n = 65 := by omega
                subst hnk
                exact HC118_65
              ·
                by_cases h66_68 : n < 67
                ·
                  have hnk : n = 66 := by omega
                  subst hnk
                  exact HC118_66
                ·
                  have hnk : n = 67 := by omega
                  subst hnk
                  exact HC118_67
          ·
            by_cases h68_75 : n < 71
            ·
              by_cases h68_71 : n < 69
              ·
                have hnk : n = 68 := by omega
                subst hnk
                exact HC118_68
              ·
                by_cases h69_71 : n < 70
                ·
                  have hnk : n = 69 := by omega
                  subst hnk
                  exact HC118_69
                ·
                  have hnk : n = 70 := by omega
                  subst hnk
                  exact HC118_70
            ·
              by_cases h71_75 : n < 73
              ·
                by_cases h71_73 : n < 72
                ·
                  have hnk : n = 71 := by omega
                  subst hnk
                  exact HC118_71
                ·
                  have hnk : n = 72 := by omega
                  subst hnk
                  exact HC118_72
              ·
                by_cases h73_75 : n < 74
                ·
                  have hnk : n = 73 := by omega
                  subst hnk
                  exact HC118_73
                ·
                  have hnk : n = 74 := by omega
                  subst hnk
                  exact HC118_74
      ·
        by_cases h75_100 : n < 87
        ·
          by_cases h75_87 : n < 81
          ·
            by_cases h75_81 : n < 78
            ·
              by_cases h75_78 : n < 76
              ·
                have hnk : n = 75 := by omega
                subst hnk
                exact HC118_75
              ·
                by_cases h76_78 : n < 77
                ·
                  have hnk : n = 76 := by omega
                  subst hnk
                  exact HC118_76
                ·
                  have hnk : n = 77 := by omega
                  subst hnk
                  exact HC118_77
            ·
              by_cases h78_81 : n < 79
              ·
                have hnk : n = 78 := by omega
                subst hnk
                exact HC118_78
              ·
                by_cases h79_81 : n < 80
                ·
                  have hnk : n = 79 := by omega
                  subst hnk
                  exact HC118_79
                ·
                  have hnk : n = 80 := by omega
                  subst hnk
                  exact HC118_80
          ·
            by_cases h81_87 : n < 84
            ·
              by_cases h81_84 : n < 82
              ·
                have hnk : n = 81 := by omega
                subst hnk
                exact HC118_81
              ·
                by_cases h82_84 : n < 83
                ·
                  have hnk : n = 82 := by omega
                  subst hnk
                  exact HC118_82
                ·
                  have hnk : n = 83 := by omega
                  subst hnk
                  exact HC118_83
            ·
              by_cases h84_87 : n < 85
              ·
                have hnk : n = 84 := by omega
                subst hnk
                exact HC118_84
              ·
                by_cases h85_87 : n < 86
                ·
                  have hnk : n = 85 := by omega
                  subst hnk
                  exact HC118_85
                ·
                  have hnk : n = 86 := by omega
                  subst hnk
                  exact HC118_86
        ·
          by_cases h87_100 : n < 93
          ·
            by_cases h87_93 : n < 90
            ·
              by_cases h87_90 : n < 88
              ·
                have hnk : n = 87 := by omega
                subst hnk
                exact HC118_87
              ·
                by_cases h88_90 : n < 89
                ·
                  have hnk : n = 88 := by omega
                  subst hnk
                  exact HC118_88
                ·
                  have hnk : n = 89 := by omega
                  subst hnk
                  exact HC118_89
            ·
              by_cases h90_93 : n < 91
              ·
                have hnk : n = 90 := by omega
                subst hnk
                exact HC118_90
              ·
                by_cases h91_93 : n < 92
                ·
                  have hnk : n = 91 := by omega
                  subst hnk
                  exact HC118_91
                ·
                  have hnk : n = 92 := by omega
                  subst hnk
                  exact HC118_92
          ·
            by_cases h93_100 : n < 96
            ·
              by_cases h93_96 : n < 94
              ·
                have hnk : n = 93 := by omega
                subst hnk
                exact HC118_93
              ·
                by_cases h94_96 : n < 95
                ·
                  have hnk : n = 94 := by omega
                  subst hnk
                  exact HC118_94
                ·
                  have hnk : n = 95 := by omega
                  subst hnk
                  exact HC118_95
            ·
              by_cases h96_100 : n < 98
              ·
                by_cases h96_98 : n < 97
                ·
                  have hnk : n = 96 := by omega
                  subst hnk
                  exact HC118_96
                ·
                  have hnk : n = 97 := by omega
                  subst hnk
                  exact HC118_97
              ·
                by_cases h98_100 : n < 99
                ·
                  have hnk : n = 98 := by omega
                  subst hnk
                  exact HC118_98
                ·
                  have hnk : n = 99 := by omega
                  subst hnk
                  exact HC118_99
  · exact HDG118 n hn

theorem MM118 : Polynomial.map (Int.castRingHom (ZMod 199)) M118 = (X - C (2 : ZMod 199)) ^ 99 := by
  rw [HM118]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 199) 199 = 0 by decide, show Int.castRingHom (ZMod 199) 2 = 2 by decide]
  have h199p : (199 : Polynomial (ZMod 199)) = 0 := by
    rw [← Polynomial.C_ofNat, show (199 : ZMod 199) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 199)) = C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h199p, h2p]
  simp

theorem G118 : ∀ (u v : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 199)) u = (X - C (2 : ZMod 199)) ^ 99 → (Polynomial.map (Int.castRingHom (ZMod 199)) v).natDegree ≤ 98 → ((Polynomial.resultant u v 99 98 : ℤ) : ZMod 199) = ((eval 2 v : ℤ) : ZMod 199) ^ 99 := by
  intro u v hm hd
  have h1 := Polynomial.resultant_map_map u v 99 98 (Int.castRingHom (ZMod 199))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 199) (Polynomial.resultant u v 99 98) = ((eval 2 v : ℤ) : ZMod 199) ^ 99
  rw [← h1]
  congr 1
  have h2 : (2 : ZMod 199) = ((2 : ℤ) : ZMod 199) := by decide
  rw [h2, Polynomial.eval_intCast_map]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiOneHundredNinetyNineTraceNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv bw sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([-1, -50, 1225, 20825, -249900, -2598960, 20358520, 154143080, -886322710, -5317936260, 23930713170, 119653565850, -438729741450, -1889912732400, 5804731963800, 22057981462440, -57902201338905, -197548686920970, 449972009097765, 1397281501935165, -2794563003870330, -7984465725343800, 14154280149473100, 37539612570341700, -59437719903041025, -147405545359541742, 209769429934732479, 489462003181042451, -629308289804197437, -1388818294740297792, 1620288010530347424, 3397378086595889760, -3609714217008132870, -7219428434016265740, 7007092303604022630, 13413576695470557606, -11923179284862717872, -21912870037044995008, 17876288714431443296, 31627280033224861216, -23720460024918645912, -40498346384007444240, 27963143931814663880, 46171702771135840360, -29381992672540989320, -47011188276065582912, 27593523553342842144, 42858025944553776096, -23214764053299962052, -35059031427432595752, 17529515713716297876, 25778699578994555700, -11897861344151333400, -17061084191613232800, 7266758081613043600, 10173461314258261040, -3996716944887173980, -5469191608792974920, 1980224548011249540, 2651487106659130740, -883829035553043580, -1159120046626942400, 355214207837288800, 456703981505085600, -128447994798305325, -162042085745554410, 41738112995067045, 51705423561053205, -12165982014365460, -14810760713140560, 3173734438530120, 3799541229226200, -738799683460650, -870366750378300, 152902266958350, 177366629671686, -28005257316582, -32006008361808, 4513667845896, 5085018206136, -635627275767, -706252528630, 77515521435, 84986896995, -8093990190, -8760554088, 713068356, 762245484, -51971283, -54891018, 3049501, 3183545, -138415, -142880, 4560, 4656, -97, -98, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 99 98 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw].foldr (fun a b => a + 2 * b) 0) = sgn + 199 * wit) → res = sgn := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv bw sgn res hsgn hres hvals hcong
  obtain ⟨wit, hwit⟩ := hcong
  have hd : (P118 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw]).natDegree ≤ 98 := by
    have hh := D118 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw]
    simpa using hh
  have heval : eval 2 (P118 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw]) = ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw].foldr (fun a b => a + 2 * b) 0) := E118 _
  have hG := G118 _ _ MM118 (le_trans natDegree_map_le hd)
  rw [heval] at hG
  have key : ((res : ℤ) : ZMod 199) = ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw].foldr (fun a b => a + 2 * b) 0) : ℤ) : ZMod 199) ^ 99 := by
    rw [hres, F118, F118]
    exact hG
  have hmod : ((res : ℤ) : ZMod 199) = ((sgn : ℤ) : ZMod 199) := by
    rw [key, hwit]
    push_cast
    rw [show (199 : ZMod 199) = 0 by decide]
    simp
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (199 : ℤ) ∣ res - sgn := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res sgn 199).mp hmod
    have hd2 := (Int.modEq_iff_dvd).mp hmeq
    have hneg : sgn - res = - (res - sgn) := by ring
    rw [hneg] at hd2
    exact dvd_neg.mp hd2
  obtain ⟨w118, hk⟩ := hdvd
  rcases hsgn with rfl | rfl <;> rcases hvals with h | h | h | h | h | h <;> omega
