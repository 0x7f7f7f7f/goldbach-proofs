import Conjectures.Goldbach.LiLiuRampFloor.Finite.Seeds0
import Conjectures.Goldbach.LiLiuRampFloor.Finite.Periods0
import Conjectures.Goldbach.LiLiuRampFloor.Finite.Periods1
import Conjectures.Goldbach.LiLiuRampFloor.Finite.Periods2
import Conjectures.Goldbach.LiLiuRampFloor.Finite.Periods3
import Conjectures.Goldbach.LiLiuRampFloor.Finite.Periods4
import Conjectures.Goldbach.LiLiuRampFloor.Finite.Periods5
import Conjectures.Goldbach.LiLiuRampFloor.Finite.Periods6

namespace CentralRamp.Tile.Calc.Production
noncomputable section
open CentralRamp.Kernel2.Calc CentralRamp.Tile.FastSieve

def spokes0 : List (Template 976568) :=
  stripeList0 (stripeList100 (stripeList200 (stripeList300 (stripeList400 (stripeList500 (stripeList600 (stripeList700 (stripeList800 (
  stripe900 :: stripe901 :: stripe902 :: stripe903 :: stripe904 :: stripe905 :: stripe906 :: stripe907 :: stripe908 :: stripe909 :: stripe910 :: stripe911 ::
  stripe912 :: stripe913 :: stripe914 :: stripe915 :: stripe916 :: stripe917 :: stripe918 :: stripe919 :: stripe920 :: stripe921 :: stripe922 :: stripe923 ::
  stripe924 :: stripe925 :: stripe926 :: stripe927 :: stripe928 :: stripe929 :: stripe930 :: stripe931 :: stripe932 :: stripe933 :: stripe934 :: stripe935 ::
  stripe936 :: stripe937 :: stripe938 :: stripe939 :: stripe940 :: stripe941 :: stripe942 :: stripe943 :: stripe944 :: stripe945 :: stripe946 :: stripe947 ::
  stripe948 :: stripe949 :: stripe950 :: stripe951 :: stripe952 :: stripe953 :: stripe954 :: stripe955 :: stripe956 :: stripe957 :: stripe958 :: stripe959 ::
  stripe960 :: stripe961 :: stripe962 :: stripe963 :: stripe964 :: stripe965 :: stripe966 :: stripe967 :: stripe968 :: stripe969 :: stripe970 :: stripe971 ::
  stripe972 :: stripe973 :: stripe974 :: stripe975 :: stripe976 :: stripe977 :: stripe978 :: stripe979 :: stripe980 :: stripe981 :: stripe982 :: stripe983 ::
  stripe984 :: stripe985 :: stripe986 :: stripe987 :: stripe988 :: stripe989 :: stripe990 :: stripe991 :: stripe992 :: stripe993 :: stripe994 :: stripe995 ::
  stripe996 :: [])))))))))

set_option maxRecDepth 131072 in
set_option maxHeartbeats 96000000 in
theorem aligned0 : spokes0.map Template.index = root0.values :=
  eq_of_beq (by decide +kernel)

def plan0 : Plan 976568 root0 := ⟨spokes0, aligned0⟩

def spokes1 : List (Template 976568) :=
  stripeList0 (stripeList100 (stripeList200 (stripeList300 (stripeList400 (stripeList500 (stripeList600 (stripeList700 (stripeList800 (stripeList900 (stripeList1000 (stripeList1100 (stripeList1200 (
  stripe1300 :: stripe1301 :: stripe1302 :: stripe1303 :: stripe1304 :: stripe1305 :: stripe1306 :: stripe1307 :: stripe1308 :: stripe1309 :: stripe1310 :: stripe1311 ::
  stripe1312 :: stripe1313 :: stripe1314 :: stripe1315 :: stripe1316 :: stripe1317 :: stripe1318 :: stripe1319 :: stripe1320 :: stripe1321 :: stripe1322 :: stripe1323 ::
  stripe1324 :: stripe1325 :: stripe1326 :: stripe1327 :: stripe1328 :: stripe1329 :: stripe1330 :: stripe1331 :: stripe1332 :: stripe1333 :: stripe1334 :: stripe1335 ::
  stripe1336 :: stripe1337 :: stripe1338 :: stripe1339 :: stripe1340 :: stripe1341 :: stripe1342 :: stripe1343 :: stripe1344 :: stripe1345 :: stripe1346 :: stripe1347 ::
  stripe1348 :: stripe1349 :: stripe1350 :: stripe1351 :: stripe1352 :: stripe1353 :: [])))))))))))))

set_option maxRecDepth 131072 in
set_option maxHeartbeats 96000000 in
theorem aligned1 : spokes1.map Template.index = root1.values :=
  eq_of_beq (by decide +kernel)

def plan1 : Plan 976568 root1 := ⟨spokes1, aligned1⟩

def spokes2 : List (Template 976568) :=
  stripeList0 (stripeList100 (stripeList200 (stripeList300 (stripeList400 (stripeList500 (stripeList600 (stripeList700 (stripeList800 (stripeList900 (stripeList1000 (stripeList1100 (stripeList1200 (stripeList1300 (stripeList1400 (stripeList1500 (stripeList1600 (stripeList1700 (
  stripe1800 :: stripe1801 :: stripe1802 :: stripe1803 :: stripe1804 :: stripe1805 :: stripe1806 :: stripe1807 :: stripe1808 :: stripe1809 :: stripe1810 :: stripe1811 ::
  stripe1812 :: stripe1813 :: stripe1814 :: stripe1815 :: stripe1816 :: stripe1817 :: stripe1818 :: stripe1819 :: stripe1820 :: stripe1821 :: stripe1822 :: stripe1823 ::
  stripe1824 :: stripe1825 :: stripe1826 :: stripe1827 :: stripe1828 :: stripe1829 :: stripe1830 :: stripe1831 :: stripe1832 :: stripe1833 :: stripe1834 :: stripe1835 ::
  stripe1836 :: stripe1837 :: stripe1838 :: stripe1839 :: stripe1840 :: stripe1841 :: stripe1842 :: stripe1843 :: []))))))))))))))))))

set_option maxRecDepth 131072 in
set_option maxHeartbeats 96000000 in
theorem aligned2 : spokes2.map Template.index = root2.values :=
  eq_of_beq (by decide +kernel)

def plan2 : Plan 976568 root2 := ⟨spokes2, aligned2⟩

def spokes3 : List (Template 976568) :=
  stripeList0 (stripeList100 (stripeList200 (stripeList300 (stripeList400 (stripeList500 (stripeList600 (stripeList700 (stripeList800 (stripeList900 (stripeList1000 (stripeList1100 (stripeList1200 (stripeList1300 (stripeList1400 (stripeList1500 (stripeList1600 (stripeList1700 (stripeList1800 (stripeList1900 (stripeList2000 (stripeList2100 (stripeList2200 (stripeList2300 (stripeList2400 (
  stripe2500 :: [])))))))))))))))))))))))))

set_option maxRecDepth 131072 in
set_option maxHeartbeats 96000000 in
theorem aligned3 : spokes3.map Template.index = root3.values :=
  eq_of_beq (by decide +kernel)

def plan3 : Plan 976568 root3 := ⟨spokes3, aligned3⟩

def spokes4 : List (Template 976568) :=
  stripeList0 (stripeList100 (stripeList200 (stripeList300 (stripeList400 (stripeList500 (stripeList600 (stripeList700 (stripeList800 (stripeList900 (stripeList1000 (stripeList1100 (stripeList1200 (stripeList1300 (stripeList1400 (stripeList1500 (stripeList1600 (stripeList1700 (stripeList1800 (stripeList1900 (stripeList2000 (stripeList2100 (stripeList2200 (stripeList2300 (stripeList2400 (stripeList2500 (stripeList2600 (stripeList2700 (stripeList2800 (stripeList2900 (stripeList3000 (stripeList3100 (stripeList3200 (stripeList3300 ([]))))))))))))))))))))))))))))))))))

set_option maxRecDepth 131072 in
set_option maxHeartbeats 96000000 in
theorem aligned4 : spokes4.map Template.index = root4.values :=
  eq_of_beq (by decide +kernel)

def plan4 : Plan 976568 root4 := ⟨spokes4, aligned4⟩

def spokes5 : List (Template 976568) :=
  stripeList0 (stripeList100 (stripeList200 (stripeList300 (stripeList400 (stripeList500 (stripeList600 (stripeList700 (stripeList800 (stripeList900 (stripeList1000 (stripeList1100 (stripeList1200 (stripeList1300 (stripeList1400 (stripeList1500 (stripeList1600 (stripeList1700 (stripeList1800 (stripeList1900 (stripeList2000 (stripeList2100 (stripeList2200 (stripeList2300 (stripeList2400 (stripeList2500 (stripeList2600 (stripeList2700 (stripeList2800 (stripeList2900 (stripeList3000 (stripeList3100 (stripeList3200 (stripeList3300 (stripeList3400 (stripeList3500 (stripeList3600 (stripeList3700 (stripeList3800 (stripeList3900 (stripeList4000 (stripeList4100 (stripeList4200 (stripeList4300 (stripeList4400 (stripeList4500 (
  stripe4600 :: stripe4601 :: stripe4602 :: stripe4603 :: stripe4604 :: stripe4605 :: stripe4606 :: stripe4607 :: stripe4608 :: stripe4609 :: stripe4610 :: stripe4611 ::
  stripe4612 :: stripe4613 :: stripe4614 :: stripe4615 :: stripe4616 :: stripe4617 :: stripe4618 :: stripe4619 :: stripe4620 :: stripe4621 :: stripe4622 :: stripe4623 ::
  stripe4624 :: stripe4625 :: stripe4626 :: stripe4627 :: stripe4628 :: stripe4629 :: stripe4630 :: stripe4631 :: stripe4632 :: stripe4633 :: stripe4634 :: stripe4635 ::
  stripe4636 :: stripe4637 :: stripe4638 :: stripe4639 :: stripe4640 :: stripe4641 :: stripe4642 :: stripe4643 :: stripe4644 :: stripe4645 :: stripe4646 :: []))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 131072 in
set_option maxHeartbeats 96000000 in
theorem aligned5 : spokes5.map Template.index = root5.values :=
  eq_of_beq (by decide +kernel)

def plan5 : Plan 976568 root5 := ⟨spokes5, aligned5⟩

end
end CentralRamp.Tile.Calc.Production
