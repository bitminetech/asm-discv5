namespace Discv5.ShellNow.System

/-- The immediate result of the named, synchronous system clock API. -/
inductive Reply where
  | windowsInterruptTime (value : BitVec 64)
  | macosNanoseconds (value : BitVec 64)

/-- Convert a finite-width system sample to milliseconds. -/
def reference : Reply → BitVec 64
  | .windowsInterruptTime value => value / 10000
  | .macosNanoseconds value => value / 1000000

end Discv5.ShellNow.System
