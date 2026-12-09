namespace Discv5.ShellNow.System

/-- The immediate result of the named, synchronous system clock API. -/
inductive Reply where
  | windowsMilliseconds (value : BitVec 64)
  | macosNanoseconds (value : BitVec 64)

/-- Windows returns milliseconds directly; macOS returns nanoseconds. -/
def reference : Reply → BitVec 64
  | .windowsMilliseconds value => value
  | .macosNanoseconds value => value / 1000000

end Discv5.ShellNow.System
