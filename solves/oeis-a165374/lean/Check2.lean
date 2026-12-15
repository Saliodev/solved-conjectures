import Leanproofs.A165374.Data2

/-! # A165374: kernel checks (rows 6-10); all by `decide +kernel`, no `native_decide` -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace A165374

theorem hR5_0 : adv (allC, 0) W5l = M5_0l := by decide +kernel

theorem hR5_1 : adv (allC, 1) M5_0l = M5_1l := by decide +kernel

theorem hR5_2 : adv (allC, 2) M5_1l = M5_2l := by decide +kernel

theorem hR5_3 : adv (allC, 3) M5_2l = M5_3l := by decide +kernel

theorem hR5_4 : adv (allC, 4) M5_3l = W6l := by decide +kernel

theorem hR6_0 : adv (allC, 0) W6l = M6_0l := by decide +kernel

theorem hR6_1 : adv (allC, 1) M6_0l = M6_1l := by decide +kernel

theorem hR6_2 : adv (allC, 2) M6_1l = M6_2l := by decide +kernel

theorem hR6_3 : adv (allC, 3) M6_2l = M6_3l := by decide +kernel

theorem hR6_4 : adv (allC, 4) M6_3l = W7l := by decide +kernel

theorem hR7_0 : adv (allC, 0) W7l = M7_0l := by decide +kernel

theorem hR7_1 : adv (allC, 1) M7_0l = M7_1l := by decide +kernel

theorem hR7_2 : adv (allC, 2) M7_1l = M7_2l := by decide +kernel

theorem hR7_3 : adv (allC, 3) M7_2l = M7_3l := by decide +kernel

theorem hR7_4 : adv (allC, 4) M7_3l = W8l := by decide +kernel

theorem hR8_0 : adv (allC, 0) W8l = M8_0l := by decide +kernel

theorem hR8_1 : adv (allC, 1) M8_0l = M8_1l := by decide +kernel

theorem hR8_2 : adv (allC, 2) M8_1l = M8_2l := by decide +kernel

theorem hR8_3 : adv (allC, 3) M8_2l = M8_3l := by decide +kernel

theorem hR8_4 : adv (allC, 4) M8_3l = W9l := by decide +kernel

theorem hR9_0 : adv (allC, 0) W9l = M9_0l := by decide +kernel

theorem hR9_1 : adv (allC, 1) M9_0l = M9_1l := by decide +kernel

theorem hR9_2 : adv (allC, 2) M9_1l = M9_2l := by decide +kernel

theorem hR9_3 : adv (allC, 3) M9_2l = M9_3l := by decide +kernel

theorem hR9_4 : adv (allC, 4) M9_3l = W10l := by decide +kernel

end A165374
