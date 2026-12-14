import Leanproofs.A165393.CheckData

/-! # A165393: kernel checks (columns 0-5); all by `decide +kernel`, no `native_decide` -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace A165393

theorem hW0 : dpS pre v0 = W0l := by decide +kernel

theorem hMa0 : adv (allC, false) W0l = M0al := by decide +kernel

theorem hMb0 : adv (allC, true) M0al = M0bl := by decide +kernel

theorem hMc0 : adv (allC, true) M0bl = W1l := by decide +kernel

theorem hMa1 : adv (allC, false) W1l = M1al := by decide +kernel

theorem hMb1 : adv (allC, true) M1al = M1bl := by decide +kernel

theorem hMc1 : adv (allC, true) M1bl = W2l := by decide +kernel

theorem hMa2 : adv (allC, false) W2l = M2al := by decide +kernel

theorem hMb2 : adv (allC, true) M2al = M2bl := by decide +kernel

theorem hMc2 : adv (allC, true) M2bl = W3l := by decide +kernel

theorem hMa3 : adv (allC, false) W3l = M3al := by decide +kernel

theorem hMb3 : adv (allC, true) M3al = M3bl := by decide +kernel

theorem hMc3 : adv (allC, true) M3bl = W4l := by decide +kernel

theorem hMa4 : adv (allC, false) W4l = M4al := by decide +kernel

theorem hMb4 : adv (allC, true) M4al = M4bl := by decide +kernel

theorem hMc4 : adv (allC, true) M4bl = W5l := by decide +kernel

theorem hMa5 : adv (allC, false) W5l = M5al := by decide +kernel

theorem hMb5 : adv (allC, true) M5al = M5bl := by decide +kernel

theorem hMc5 : adv (allC, true) M5bl = W6l := by decide +kernel

end A165393
