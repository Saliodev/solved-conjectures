import Leanproofs.A165393.Check2

/-! # A165393: kernel checks (suffix values and the vector identity); all by `decide +kernel`, no `native_decide` -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace A165393

theorem hSa7 : dpS sufA W7l = S7al := by decide +kernel

theorem hSb7 : dpS sufB S7al = S7bl := by decide +kernel

theorem hSc7 : dpS sufC S7bl = S7cl := by decide +kernel

theorem hSd7 : total (dpS sufD S7cl) = 552 := by decide +kernel

theorem hSa8 : dpS sufA W8l = S8al := by decide +kernel

theorem hSb8 : dpS sufB S8al = S8bl := by decide +kernel

theorem hSc8 : dpS sufC S8bl = S8cl := by decide +kernel

theorem hSd8 : total (dpS sufD S8cl) = 614 := by decide +kernel

theorem hSa9 : dpS sufA W9l = S9al := by decide +kernel

theorem hSb9 : dpS sufB S9al = S9bl := by decide +kernel

theorem hSc9 : dpS sufC S9bl = S9cl := by decide +kernel

theorem hSd9 : total (dpS sufD S9cl) = 676 := by decide +kernel

theorem hSa10 : dpS sufA W10l = S10al := by decide +kernel

theorem hSb10 : dpS sufB S10al = S10bl := by decide +kernel

theorem hSc10 : dpS sufC S10bl = S10cl := by decide +kernel

theorem hSd10 : total (dpS sufD S10cl) = 738 := by decide +kernel

theorem hSa11 : dpS sufA W11l = S11al := by decide +kernel

theorem hSb11 : dpS sufB S11al = S11bl := by decide +kernel

theorem hSc11 : dpS sufC S11bl = S11cl := by decide +kernel

theorem hSd11 : total (dpS sufD S11cl) = 800 := by decide +kernel

theorem hRec : recOK W12l W11l W10l W9l = true := by decide +kernel

end A165393
