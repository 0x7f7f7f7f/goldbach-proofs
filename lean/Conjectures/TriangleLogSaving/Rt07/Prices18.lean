import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q786p0 : slice 786 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q786p9 : slice 786 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q786p14 : slice 786 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q786 : exam 786 = true :=
  useSlice 786 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 786 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q786p0 (mergeSlice 786 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q786p9 q786p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q787p0 : slice 787 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q787p9 : slice 787 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q787p14 : slice 787 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q787 : exam 787 = true :=
  useSlice 787 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 787 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q787p0 (mergeSlice 787 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q787p9 q787p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q788p0 : slice 788 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q788p9 : slice 788 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q788p14 : slice 788 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q788 : exam 788 = true :=
  useSlice 788 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 788 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q788p0 (mergeSlice 788 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q788p9 q788p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q789p0 : slice 789 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q789p9 : slice 789 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q789p14 : slice 789 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q789 : exam 789 = true :=
  useSlice 789 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 789 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q789p0 (mergeSlice 789 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q789p9 q789p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q790p0 : slice 790 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q790p9 : slice 790 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q790p14 : slice 790 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q790 : exam 790 = true :=
  useSlice 790 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 790 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q790p0 (mergeSlice 790 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q790p9 q790p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q791p0 : slice 791 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q791p9 : slice 791 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q791p14 : slice 791 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q791 : exam 791 = true :=
  useSlice 791 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 791 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q791p0 (mergeSlice 791 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q791p9 q791p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q792p0 : slice 792 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q792p9 : slice 792 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q792p14 : slice 792 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q792 : exam 792 = true :=
  useSlice 792 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 792 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q792p0 (mergeSlice 792 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q792p9 q792p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q793p0 : slice 793 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q793p9 : slice 793 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q793p14 : slice 793 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q793 : exam 793 = true :=
  useSlice 793 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 793 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q793p0 (mergeSlice 793 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q793p9 q793p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q794p0 : slice 794 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q794p9 : slice 794 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q794p14 : slice 794 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q794 : exam 794 = true :=
  useSlice 794 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 794 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q794p0 (mergeSlice 794 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q794p9 q794p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q795p0 : slice 795 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q795p9 : slice 795 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q795p14 : slice 795 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q795 : exam 795 = true :=
  useSlice 795 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 795 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q795p0 (mergeSlice 795 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q795p9 q795p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q796p0 : slice 796 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q796p9 : slice 796 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q796p14 : slice 796 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q796 : exam 796 = true :=
  useSlice 796 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 796 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q796p0 (mergeSlice 796 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q796p9 q796p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q797p0 : slice 797 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q797p9 : slice 797 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q797p14 : slice 797 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q797 : exam 797 = true :=
  useSlice 797 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 797 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q797p0 (mergeSlice 797 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q797p9 q797p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q798p0 : slice 798 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q798p9 : slice 798 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q798p14 : slice 798 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q798 : exam 798 = true :=
  useSlice 798 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 798 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q798p0 (mergeSlice 798 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q798p9 q798p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q799p0 : slice 799 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q799p9 : slice 799 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q799p14 : slice 799 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q799 : exam 799 = true :=
  useSlice 799 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 799 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q799p0 (mergeSlice 799 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q799p9 q799p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q800p0 : slice 800 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q800p9 : slice 800 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q800p14 : slice 800 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q800 : exam 800 = true :=
  useSlice 800 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 800 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q800p0 (mergeSlice 800 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q800p9 q800p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q801p0 : slice 801 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q801p9 : slice 801 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q801p14 : slice 801 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q801 : exam 801 = true :=
  useSlice 801 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 801 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q801p0 (mergeSlice 801 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q801p9 q801p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q802p0 : slice 802 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q802p9 : slice 802 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q802p14 : slice 802 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q802 : exam 802 = true :=
  useSlice 802 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 802 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q802p0 (mergeSlice 802 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q802p9 q802p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q803p0 : slice 803 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q803p9 : slice 803 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q803p14 : slice 803 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q803 : exam 803 = true :=
  useSlice 803 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 803 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q803p0 (mergeSlice 803 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q803p9 q803p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q804p0 : slice 804 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q804p9 : slice 804 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q804p14 : slice 804 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q804 : exam 804 = true :=
  useSlice 804 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 804 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q804p0 (mergeSlice 804 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q804p9 q804p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q805p0 : slice 805 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q805p9 : slice 805 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q805p14 : slice 805 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q805 : exam 805 = true :=
  useSlice 805 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 805 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q805p0 (mergeSlice 805 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q805p9 q805p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q806p0 : slice 806 [26,50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q806p9 : slice 806 [26,50,56,64,66,87,88] [461,462,463,464,465] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q806p14 : slice 806 [26,50,56,64,66,87,88] [466,467,468,469,470] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q806 : exam 806 = true :=
  useSlice 806 26 [50,56,64,66,87,88] (by decide +kernel)
    (mergeSlice 806 26 [50,56,64,66,87,88] [452,453,454,455,456,457,458,459,460] [461,462,463,464,465,466,467,468,469,470]
    q806p0 (mergeSlice 806 26 [50,56,64,66,87,88] [461,462,463,464,465] [466,467,468,469,470]
    q806p9 q806p14))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices786 : Window Fits 786 807 :=
  (spanWindow Fits 786 796 807
  (spanWindow Fits 786 791 796
  (spanWindow Fits 786 788 791
  (spanWindow Fits 786 787 788
  (single Fits 786 q786) (single Fits 787 q787)) (spanWindow Fits 788 789 791
  (single Fits 788 q788) (spanWindow Fits 789 790 791
  (single Fits 789 q789) (single Fits 790 q790)))) (spanWindow Fits 791 793 796
  (spanWindow Fits 791 792 793
  (single Fits 791 q791) (single Fits 792 q792)) (spanWindow Fits 793 794 796
  (single Fits 793 q793) (spanWindow Fits 794 795 796
  (single Fits 794 q794) (single Fits 795 q795))))) (spanWindow Fits 796 801 807
  (spanWindow Fits 796 798 801
  (spanWindow Fits 796 797 798
  (single Fits 796 q796) (single Fits 797 q797)) (spanWindow Fits 798 799 801
  (single Fits 798 q798) (spanWindow Fits 799 800 801
  (single Fits 799 q799) (single Fits 800 q800)))) (spanWindow Fits 801 804 807
  (spanWindow Fits 801 802 804
  (single Fits 801 q801) (spanWindow Fits 802 803 804
  (single Fits 802 q802) (single Fits 803 q803))) (spanWindow Fits 804 805 807
  (single Fits 804 q804) (spanWindow Fits 805 806 807
  (single Fits 805 q805) (single Fits 806 q806))))))
end Crossing
end
