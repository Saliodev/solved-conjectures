import Leanproofs.A165374.Check2

/-! # A165374: kernel checks (suffix values and the vector identity); all by `decide +kernel`, no `native_decide` -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace A165374

theorem hV0 : total (dpS suf W0l) = 105 := by decide +kernel

theorem hV1 : total (dpS suf W1l) = 1622 := by decide +kernel

theorem hV4 : total (dpS suf W4l) = 272548 := by decide +kernel

theorem hV5 : total (dpS suf W5l) = 993780 := by decide +kernel

theorem hV6 : total (dpS suf W6l) = 3239860 := by decide +kernel

theorem hV7 : total (dpS suf W7l) = 9743508 := by decide +kernel

theorem hV8 : total (dpS suf W8l) = 27593908 := by decide +kernel

theorem hV9 : total (dpS suf W9l) = 74632788 := by decide +kernel

/-- The vector identity `(E - 1)^3 (E - 2)^3 W = 0` at `W4, …, W10`. -/
theorem hRec : rec7 W10l W9l W8l W7l W6l W5l W4l = true := by decide +kernel

end A165374
