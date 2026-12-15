import Leanproofs.A165374.Data1

/-! # A165374: kernel checks (rows 0-5); all by `decide +kernel`, no `native_decide` -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace A165374

theorem hW0 : dpS first v0 = W0l := by decide +kernel

theorem hR0_0 : adv (allC, 0) W0l = M0_0l := by decide +kernel

theorem hR0_1 : adv (allC, 1) M0_0l = M0_1l := by decide +kernel

theorem hR0_2 : adv (allC, 2) M0_1l = M0_2l := by decide +kernel

theorem hR0_3 : adv (allC, 3) M0_2l = M0_3l := by decide +kernel

theorem hR0_4 : adv (allC, 4) M0_3l = W1l := by decide +kernel

theorem hR1_0 : adv (allC, 0) W1l = M1_0l := by decide +kernel

theorem hR1_1 : adv (allC, 1) M1_0l = M1_1l := by decide +kernel

theorem hR1_2 : adv (allC, 2) M1_1l = M1_2l := by decide +kernel

theorem hR1_3 : adv (allC, 3) M1_2l = M1_3l := by decide +kernel

theorem hR1_4 : adv (allC, 4) M1_3l = W2l := by decide +kernel

theorem hR2_0 : adv (allC, 0) W2l = M2_0l := by decide +kernel

theorem hR2_1 : adv (allC, 1) M2_0l = M2_1l := by decide +kernel

theorem hR2_2 : adv (allC, 2) M2_1l = M2_2l := by decide +kernel

theorem hR2_3 : adv (allC, 3) M2_2l = M2_3l := by decide +kernel

theorem hR2_4 : adv (allC, 4) M2_3l = W3l := by decide +kernel

theorem hR3_0 : adv (allC, 0) W3l = M3_0l := by decide +kernel

theorem hR3_1 : adv (allC, 1) M3_0l = M3_1l := by decide +kernel

theorem hR3_2 : adv (allC, 2) M3_1l = M3_2l := by decide +kernel

theorem hR3_3 : adv (allC, 3) M3_2l = M3_3l := by decide +kernel

theorem hR3_4 : adv (allC, 4) M3_3l = W4l := by decide +kernel

theorem hR4_0 : adv (allC, 0) W4l = M4_0l := by decide +kernel

theorem hR4_1 : adv (allC, 1) M4_0l = M4_1l := by decide +kernel

theorem hR4_2 : adv (allC, 2) M4_1l = M4_2l := by decide +kernel

theorem hR4_3 : adv (allC, 3) M4_2l = M4_3l := by decide +kernel

theorem hR4_4 : adv (allC, 4) M4_3l = W5l := by decide +kernel

end A165374
