import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q807p0 : slice 807 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q807p9 : slice 807 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q807p14 : slice 807 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q807 : exam 807 = true :=
  useSlice 807 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 807 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q807p0 (mergeSlice 807 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q807p9 q807p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q808p0 : slice 808 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q808p9 : slice 808 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q808p14 : slice 808 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q808 : exam 808 = true :=
  useSlice 808 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 808 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q808p0 (mergeSlice 808 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q808p9 q808p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q809p0 : slice 809 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q809p9 : slice 809 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q809p14 : slice 809 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q809 : exam 809 = true :=
  useSlice 809 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 809 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q809p0 (mergeSlice 809 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q809p9 q809p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q810p0 : slice 810 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q810p9 : slice 810 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q810p14 : slice 810 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q810 : exam 810 = true :=
  useSlice 810 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 810 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q810p0 (mergeSlice 810 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q810p9 q810p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q811p0 : slice 811 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q811p9 : slice 811 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q811p14 : slice 811 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q811 : exam 811 = true :=
  useSlice 811 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 811 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q811p0 (mergeSlice 811 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q811p9 q811p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q812p0 : slice 812 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q812p9 : slice 812 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q812p14 : slice 812 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q812 : exam 812 = true :=
  useSlice 812 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 812 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q812p0 (mergeSlice 812 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q812p9 q812p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q813p0 : slice 813 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q813p9 : slice 813 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q813p14 : slice 813 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q813 : exam 813 = true :=
  useSlice 813 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 813 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q813p0 (mergeSlice 813 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q813p9 q813p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q814p0 : slice 814 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q814p9 : slice 814 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q814p14 : slice 814 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q814 : exam 814 = true :=
  useSlice 814 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 814 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q814p0 (mergeSlice 814 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q814p9 q814p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q815 : exam 815 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q816 : exam 816 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q817 : exam 817 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q818 : exam 818 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q819 : exam 819 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q820 : exam 820 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q821 : exam 821 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q822 : exam 822 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q823 : exam 823 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q824 : exam 824 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q825 : exam 825 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q826 : exam 826 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q827 : exam 827 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q828 : exam 828 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q829 : exam 829 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q830 : exam 830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q831 : exam 831 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q832 : exam 832 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q833 : exam 833 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q834 : exam 834 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q835 : exam 835 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q836 : exam 836 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q837 : exam 837 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q838 : exam 838 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q839 : exam 839 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q840 : exam 840 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q841 : exam 841 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q842 : exam 842 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q843 : exam 843 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q844 : exam 844 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q845 : exam 845 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q846 : exam 846 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q847 : exam 847 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q848 : exam 848 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q849 : exam 849 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q850 : exam 850 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices807 : Window Fits 807 851 :=
  (spanWindow Fits 807 829 851
  (spanWindow Fits 807 818 829
  (spanWindow Fits 807 812 818
  (spanWindow Fits 807 809 812
  (spanWindow Fits 807 808 809
  (single Fits 807 q807) (single Fits 808 q808)) (spanWindow Fits 809 810 812
  (single Fits 809 q809) (spanWindow Fits 810 811 812
  (single Fits 810 q810) (single Fits 811 q811)))) (spanWindow Fits 812 815 818
  (spanWindow Fits 812 813 815
  (single Fits 812 q812) (spanWindow Fits 813 814 815
  (single Fits 813 q813) (single Fits 814 q814))) (spanWindow Fits 815 816 818
  (single Fits 815 q815) (spanWindow Fits 816 817 818
  (single Fits 816 q816) (single Fits 817 q817))))) (spanWindow Fits 818 823 829
  (spanWindow Fits 818 820 823
  (spanWindow Fits 818 819 820
  (single Fits 818 q818) (single Fits 819 q819)) (spanWindow Fits 820 821 823
  (single Fits 820 q820) (spanWindow Fits 821 822 823
  (single Fits 821 q821) (single Fits 822 q822)))) (spanWindow Fits 823 826 829
  (spanWindow Fits 823 824 826
  (single Fits 823 q823) (spanWindow Fits 824 825 826
  (single Fits 824 q824) (single Fits 825 q825))) (spanWindow Fits 826 827 829
  (single Fits 826 q826) (spanWindow Fits 827 828 829
  (single Fits 827 q827) (single Fits 828 q828)))))) (spanWindow Fits 829 840 851
  (spanWindow Fits 829 834 840
  (spanWindow Fits 829 831 834
  (spanWindow Fits 829 830 831
  (single Fits 829 q829) (single Fits 830 q830)) (spanWindow Fits 831 832 834
  (single Fits 831 q831) (spanWindow Fits 832 833 834
  (single Fits 832 q832) (single Fits 833 q833)))) (spanWindow Fits 834 837 840
  (spanWindow Fits 834 835 837
  (single Fits 834 q834) (spanWindow Fits 835 836 837
  (single Fits 835 q835) (single Fits 836 q836))) (spanWindow Fits 837 838 840
  (single Fits 837 q837) (spanWindow Fits 838 839 840
  (single Fits 838 q838) (single Fits 839 q839))))) (spanWindow Fits 840 845 851
  (spanWindow Fits 840 842 845
  (spanWindow Fits 840 841 842
  (single Fits 840 q840) (single Fits 841 q841)) (spanWindow Fits 842 843 845
  (single Fits 842 q842) (spanWindow Fits 843 844 845
  (single Fits 843 q843) (single Fits 844 q844)))) (spanWindow Fits 845 848 851
  (spanWindow Fits 845 846 848
  (single Fits 845 q845) (spanWindow Fits 846 847 848
  (single Fits 846 q846) (single Fits 847 q847))) (spanWindow Fits 848 849 851
  (single Fits 848 q848) (spanWindow Fits 849 850 851
  (single Fits 849 q849) (single Fits 850 q850)))))))
end Crossing
end
