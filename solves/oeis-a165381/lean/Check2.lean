import Leanproofs.A165381.Data2

/-! # A165381: kernel checks (rows 4-8); all by `decide +kernel`, no `native_decide` -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace A165381

theorem hR4_0 : adv (allC, 0) W4l = M4_0l := by decide +kernel

theorem hR4_1 : adv (allC, 1) M4_0l = M4_1l := by decide +kernel

theorem hR4_2 : adv (allC, 2) M4_1l = M4_2l := by decide +kernel

theorem hR4_3 : adv (allC, 3) M4_2l = W5l := by decide +kernel

theorem hR5_0 : adv (allC, 0) W5l = M5_0l := by decide +kernel

theorem hR5_1 : adv (allC, 1) M5_0l = M5_1l := by decide +kernel

theorem hR5_2 : adv (allC, 2) M5_1l = M5_2l := by decide +kernel

theorem hR5_3 : adv (allC, 3) M5_2l = W6l := by decide +kernel

theorem hR6_0 : adv (allC, 0) W6l = M6_0l := by decide +kernel

theorem hR6_1 : adv (allC, 1) M6_0l = M6_1l := by decide +kernel

theorem hR6_2 : adv (allC, 2) M6_1l = M6_2l := by decide +kernel

theorem hR6_3 : adv (allC, 3) M6_2l = W7l := by decide +kernel

theorem hR7_0 : adv (allC, 0) W7l = M7_0l := by decide +kernel

theorem hR7_1 : adv (allC, 1) M7_0l = M7_1l := by decide +kernel

theorem hR7_2 : adv (allC, 2) M7_1l = M7_2l := by decide +kernel

theorem hR7_3 : adv (allC, 3) M7_2l = W8l := by decide +kernel

theorem hR8_0 : adv (allC, 0) W8l = M8_0l := by decide +kernel

theorem hR8_1 : adv (allC, 1) M8_0l = M8_1l := by decide +kernel

theorem hR8_2 : adv (allC, 2) M8_1l = M8_2l := by decide +kernel

theorem hR8_3 : adv (allC, 3) M8_2l = W9l := by decide +kernel

end A165381
