import Models.Discv5SessionFindARM64

namespace Discv5.SessionFind.ARM64

open Arm64 Discv5.Baseline

def resultAddress (s : State) : Address :=
  ((reference (slotData s) (request s) (endpointBytes s)).map (slotAddress (table s))).getD 0

def Completed (s t : State) (trace : List Access) : Prop :=
  Replay s.pc (returnPC s) s trace t ∧ t.pc = returnPC s ∧ t.status = .Running

def keptMachine (s : State) : State :=
  {s with pc := 0, sp := 0, regs := RegFile.empty, mem := Memory.empty, pstate := PState.zero}

def preservedRegister (r : BitVec 5) : Bool :=
  !([0#5, 1, 2, 3, 4, 5, 9, 10].contains r)

def ReadRegion (s : State) (a : Address) : Prop :=
  (contextLoan s).Contains a ∨ (needleLoan s).Contains a ∨
    (tableLoan s).Contains a ∨ (endpointLoan s).Contains a ∨ (stack s).Contains a

def CodeRegion (s : State) (a : Address) : Prop :=
  (callerCode s).Contains a ∨ (calleeCode s).Contains a

def Protected (s : State) (a : Address) : Prop :=
  CodeRegion s a ∨ ReadRegion s a

def Granted (s : State) (event : Access) : Prop :=
  (∀ i < 4, CodeRegion s (event.pc + BitVec.ofNat 64 i)) ∧
  s.mem.canExec event.pc 4 = true ∧
  (∀ a w, event.read = some (a, w) → s.mem.canRead a w = true ∧
    ∀ i < w, ReadRegion s (a + BitVec.ofNat 64 i)) ∧
  (∀ a w, event.write = some (a, w) → s.mem.canWrite a w = true ∧
    ∀ i < w, (stack s).Contains (a + BitVec.ofNat 64 i))

def StableLoan (s : State) (m : Memory) : Prop :=
  ∀ a, Protected s a → m.cells a = s.mem.cells a

def idMatches (s : State) (i : Nat) : Bool :=
  Discv5.Reference.byteEqual (slotData s i).identifier (request s) identifierSize == 1#64

structure PublicEq (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : (stack s).base = (stack t).base
  link : returnPC s = returnPC t
  contextAddress : context s = context t
  identifierAddress : needle s = needle t
  endpointAddress : endpoint s = endpoint t
  tableAddress : table s = table t
  layout : ∀ i < slotCount, occupied s.mem (slotAddress (table s) i) =
    occupied t.mem (slotAddress (table t) i)
  idTests : ∀ i < slotCount, idMatches s i = idMatches t i
  found : reference (slotData s) (request s) (endpointBytes s) =
    reference (slotData t) (request t) (endpointBytes t)

/-- The latency model fixes the public microarchitectural context for the
ordinary memory and the supported integer operations, including the
straight-line work per compared byte. The occupancy layout, node ID matches,
and the first fully matching slot are public. Node IDs and endpoints
identify peers in network traffic. The trace may reveal the ID-match
status of occupied slots preceding the result. Scratch registers and spills remain private. -/
def cost (latency : Access → Nat) (trace : List Access) : Nat := (trace.map latency).sum

def hasLocalEffectsOnly : Instr → Bool
  | .system .. | .sysReg .. | .dcZva .. | .br .. | .blr .. => false
  | _ => true

def requirements : Requirements where
  image := arm64Image Image.arm64
  reference :=
    ∀ s t trace, Entry s → Completed s t trace → t.readReg64 .x0 = resultAddress s
  abi :=
    ∀ s t trace, Entry s → Completed s t trace →
      t.pc = returnPC s ∧ t.sp = s.sp ∧ keptMachine t = keptMachine s ∧
      ∀ r, preservedRegister r = true → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  memorySafety :=
    ∀ s t trace, Entry s → Completed s t trace →
      (∀ event ∈ trace, Granted s event) ∧
      (∀ a, ¬(stack s).Contains a → t.mem.cells a = s.mem.cells a) ∧
      ∀ a, t.mem.perm a = s.mem.perm a
  termination :=
    ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 121113 ∧
      StepsUntil (program s.pc) (fun u => u.pc = returnPC s) s t ∧
      (∀ u, StepsUntil (program s.pc) (fun v => v.pc = returnPC s) s u →
        u.pc = returnPC s → u = t) ∧
      ∀ mid prefixTrace, Replay s.pc (returnPC s) s prefixTrace mid → prefixTrace.length ≤ 121113
  concurrency :=
    (∀ s t trace peer, Entry s → Completed s t trace → ¬Protected s peer →
      ∀ event ∈ trace, (∀ i < 4, event.pc + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ a w, event.read = some (a, w) → ∀ i < w, a + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ a w, event.write = some (a, w) → ∀ i < w, a + BitVec.ofNat 64 i ≠ peer)) ∧
    (∀ s t trace other, Entry s → Completed s t trace → StableLoan s other →
      Entry {s with mem := other} →
      ∃ peerFinal, Completed {s with mem := other} peerFinal trace ∧
        peerFinal.readReg64 .x0 = t.readReg64 .x0 ∧
        ∀ a, ¬(stack s).Contains a → peerFinal.mem.cells a = other.cells a)
  publicTrace :=
    ∀ s u t v x y, Entry s → Entry u → PublicEq s u → Completed s t x → Completed u v y →
      x = y ∧ t.pc = v.pc
  disclosure :=
    ∀ s u t v x y, Entry s → Entry u → PublicEq s u → Completed s t x → Completed u v y →
      t.readReg64 .x0 = v.readReg64 .x0
  timing :=
    ∀ latency s u t v x y, Entry s → Entry u → PublicEq s u → Completed s t x → Completed u v y →
      cost latency x = cost latency y
  effects :=
    (∀ i ∈ instructions, hasLocalEffectsOnly i = true) ∧
    (∀ i ∈ Discv5.Model.ByteEqual.ARM64.instructions, hasLocalEffectsOnly i = true) ∧
    ∀ base pc, (program base).externAt? pc = none

end Discv5.SessionFind.ARM64
