namespace Discv5.ShellNow

/-- The Linux clock source provides a normalised, nonnegative timespec. -/
structure Timespec where
  seconds : BitVec 64
  nanoseconds : BitVec 64
  nonnegative : seconds.toNat < 2^63
  normalized : nanoseconds.toNat < 1000000000

/-- The immediate return from the named synchronous Linux boundary. -/
inductive Reply where
  | time (sample : Timespec)
  | error (errno : Nat) (positive : 0 < errno) (bounded : errno ≤ 4095)

def Reply.status : Reply → BitVec 64
  | .time _ => 0
  | .error errno _ _ => -(BitVec.ofNat 64 errno)

/-- The value ABI uses an unsigned 64-bit register and truncates submilliseconds. -/
def reference : Reply → BitVec 64
  | .time sample => BitVec.ofNat 64 (sample.seconds.toNat * 1000 + sample.nanoseconds.toNat / 1000000)
  | .error .. => 0

end Discv5.ShellNow
