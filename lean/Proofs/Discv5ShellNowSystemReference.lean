import Reference.Discv5ShellNowSystem

namespace Discv5.ShellNow.System

-- Boundary examples exercise the units and truncation specified by the APIs.
example : reference (.windowsInterruptTime 0) = 0 := by decide
example : reference (.windowsInterruptTime 9999) = 0 := by decide
example : reference (.windowsInterruptTime 10000) = 1 := by decide
example : reference (.windowsInterruptTime 1234567) = 123 := by decide
example : reference (.macosNanoseconds 999999) = 0 := by decide
example : reference (.macosNanoseconds 1000000) = 1 := by decide
example : reference (.macosNanoseconds 1999999) = 1 := by decide
example : reference (.macosNanoseconds 2000000) = 2 := by decide

end Discv5.ShellNow.System
