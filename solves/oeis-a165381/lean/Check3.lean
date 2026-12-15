import Leanproofs.A165381.Check2

/-! # A165381: kernel checks (suffix values and the vector identity); all by `decide +kernel`, no `native_decide` -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace A165381

theorem hV0 : total (dpS suf W0l) = 37 := by decide +kernel

theorem hV1 : total (dpS suf W1l) = 285 := by decide +kernel

theorem hV4 : total (dpS suf W4l) = 4708 := by decide +kernel

theorem hV5 : total (dpS suf W5l) = 7748 := by decide +kernel

theorem hV6 : total (dpS suf W6l) = 11588 := by decide +kernel

theorem hV7 : total (dpS suf W7l) = 16228 := by decide +kernel

theorem hV8 : total (dpS suf W8l) = 21668 := by decide +kernel

/-- The vector identity `W9 - 3 W8 + 3 W7 - W6 = 0`. -/
theorem hRec : recOK W9l W8l W7l W6l = true := by decide +kernel

end A165381
