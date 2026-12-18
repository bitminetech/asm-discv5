import Models.Discv5OnMessagePacketX86_64
import Models.Discv5NodeAddX86_64Boundary

namespace Discv5.OnMessagePacket.X86_64

open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

abbrev observe := Discv5.NodeAdd.X86_64.observe

def callerCode (s : Cpu) : Region := ⟨s.rip,Image.x86_64.length⟩
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 56#64,56⟩

structure SaveEntry (s : Cpu) : Prop where
  running : s.ms = none
  ownImage : ImageLoaded s.rip s.mem
  codeValid : (callerCode s).Valid
  stackLower : 56 ≤ s.regs.rsp.toNat
  stackSeparate : (stack s).Disjoint (callerCode s)
  returnOutside : ¬(callerCode s).Contains (continuation s)

/-- Wrapper instruction retirement. A call instruction records the return
slot write and transfers control to the linked child's first PC. -/
inductive Replay (base stop : Val) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {events : List Access}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i)
      (rest : Replay base stop (step i s) events t) :
      Replay base stop s (observe s i :: events) t

end Discv5.OnMessagePacket.X86_64
