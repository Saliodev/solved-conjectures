import Leanproofs.A165393.Check1

/-! # A165393: kernel checks (columns 6-11); all by `decide +kernel`, no `native_decide` -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace A165393

theorem hMa6 : adv (allC, false) W6l = M6al := by decide +kernel

theorem hMb6 : adv (allC, true) M6al = M6bl := by decide +kernel

theorem hMc6 : adv (allC, true) M6bl = W7l := by decide +kernel

theorem hMa7 : adv (allC, false) W7l = M7al := by decide +kernel

theorem hMb7 : adv (allC, true) M7al = M7bl := by decide +kernel

theorem hMc7 : adv (allC, true) M7bl = W8l := by decide +kernel

theorem hMa8 : adv (allC, false) W8l = M8al := by decide +kernel

theorem hMb8 : adv (allC, true) M8al = M8bl := by decide +kernel

theorem hMc8 : adv (allC, true) M8bl = W9l := by decide +kernel

theorem hMa9 : adv (allC, false) W9l = M9al := by decide +kernel

theorem hMb9 : adv (allC, true) M9al = M9bl := by decide +kernel

theorem hMc9 : adv (allC, true) M9bl = W10l := by decide +kernel

theorem hMa10 : adv (allC, false) W10l = M10al := by decide +kernel

theorem hMb10 : adv (allC, true) M10al = M10bl := by decide +kernel

theorem hMc10 : adv (allC, true) M10bl = W11l := by decide +kernel

theorem hMa11 : adv (allC, false) W11l = M11al := by decide +kernel

theorem hMb11 : adv (allC, true) M11al = M11bl := by decide +kernel

theorem hMc11 : adv (allC, true) M11bl = W12l := by decide +kernel

end A165393
