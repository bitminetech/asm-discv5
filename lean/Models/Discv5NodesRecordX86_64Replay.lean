import Models.Discv5NodesRecordX86_64
import Models.Discv5NodeAddX86_64Boundary

namespace Discv5.NodesRecord.X86_64

open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

/-- Include the zero-extending 16-bit distance read in addition to the
ordinary NodeAdd instruction forms. -/
def observe (s : Cpu) (i : Instr) : Access :=
  match i.op with
  | .movx .zero .d .w _ (.mem a) =>
      ⟨s.rip, i.len, some (a.addr s (s.rip + BitVec.ofNat 64 i.len),2), none⟩
  | _ => Discv5.NodeAdd.X86_64.observe s i

def callerCode (s : Cpu) : Region := ⟨s.rip,Image.x86_64.length⟩
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 72#64,72⟩

structure SaveEntry (s : Cpu) : Prop where
  running : s.ms = none
  ownImage : ImageLoaded s.rip s.mem
  codeValid : (callerCode s).Valid
  stackLower : 72 ≤ s.regs.rsp.toNat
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

end Discv5.NodesRecord.X86_64
