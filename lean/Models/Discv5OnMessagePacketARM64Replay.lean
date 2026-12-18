import Models.Discv5OnMessagePacketARM64

namespace Discv5.OnMessagePacket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access stack continuation)

def callerCode (s : State) : Region := ⟨s.pc,220⟩

structure SaveEntry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  callerCodeValid : (callerCode s).Valid
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  stackSeparate : (stack s).Disjoint (callerCode s)
  continuationSeparate : ¬(callerCode s).Contains (continuation s)

def observe (s : State) : Instr → Access
  | .stp .W64 _ _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 16)⟩
  | .ldp .W64 false _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 16), none⟩
  | .ldr .W64 .X64 false _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 8), none⟩
  | .ldr .W32 .B8 false _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 1), none⟩
  | .str .H16 _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 2)⟩
  | .str .W32 _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 4)⟩
  | .str .B8 _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 1)⟩
  | .str .X64 _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 8)⟩
  | _ => ⟨s.pc, none, none⟩

/-- A contiguous segment executed with the wrapper's fetch and evaluation
semantics. Calls end a segment at the first instruction of the child. -/
inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access}
      (running : s.status = .Running) (inside : s.pc ≠ stop)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Replay base stop ((program base).evalInst i s) trace t) :
      Replay base stop s (observe s i :: trace) t


end Discv5.OnMessagePacket.ARM64
