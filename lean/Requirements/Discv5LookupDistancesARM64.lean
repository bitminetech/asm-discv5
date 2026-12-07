import Models.Discv5LookupDistancesARM64
import Requirements.Discv5BucketARM64

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline

def Completed (initial final : State) (trace : List Access) : Prop :=
  Replay initial.pc (continuation initial) initial trace final ∧ final.pc = continuation initial

def Readable (s : State) (address : Address) (width : Nat) : Prop :=
  s.mem.canRead address width = true ∧
    ((∀ i < width, (targetId s).Contains (address + BitVec.ofNat 64 i)) ∨
     (∀ i < width, (remoteId s).Contains (address + BitVec.ofNat 64 i)) ∨
     (∀ i < width, (stack s).Contains (address + BitVec.ofNat 64 i)))

def Writable (s : State) (address : Address) (width : Nat) : Prop :=
  s.mem.canWrite address width = true ∧ ∀ i < width, (stack s).Contains (address + BitVec.ofNat 64 i)

def Granted (s : State) (event : Access) : Prop :=
  ((∀ i < 4, (callerCode s).Contains (event.pc + BitVec.ofNat 64 i)) ∨
    (∀ i < 4, (calleeCode s).Contains (event.pc + BitVec.ofNat 64 i))) ∧
  s.mem.canExec event.pc 4 = true ∧
  (∀ address width, event.read = some (address, width) → Readable s address width) ∧
  (∀ address width, event.write = some (address, width) → Writable s address width)

def Protected (s : State) (address : Address) : Prop :=
  (callerCode s).Contains address ∨ (calleeCode s).Contains address ∨
    (targetId s).Contains address ∨ (remoteId s).Contains address ∨ (stack s).Contains address

def PeerWrites (s : State) (addresses : List Address) : Prop :=
  ∀ address ∈ addresses, ¬ Protected s address

def StableLoan (s : State) (other : Memory) : Prop :=
  ∀ address, Protected s address → other.cells address = s.mem.cells address

def targetValue (s : State) : Discv5.LogDistance.NodeId :=
  Discv5.LogDistance.ARM64.readNodeId s.mem (targetId s).base

def remoteValue (s : State) : Discv5.LogDistance.NodeId :=
  Discv5.LogDistance.ARM64.readNodeId s.mem (remoteId s).base

def output (s : State) : Address × Address := (s.readReg64 .x0, s.readReg64 .x1)

/-- The node IDs and the placed addresses are public. Spilled register values
are private despite the fixed address of each spill. -/
def SamePublic (s t : State) : Prop :=
  s.pc = t.pc ∧ (stack s).base = (stack t).base ∧ continuation s = continuation t ∧
  (targetId s).base = (targetId t).base ∧ (remoteId s).base = (remoteId t).base ∧
    ∀ i < 4,
      Discv5.LogDistance.ARM64.idWord s.mem (targetId s).base i =
        Discv5.LogDistance.ARM64.idWord t.mem (targetId t).base i ∧
      Discv5.LogDistance.ARM64.idWord s.mem (remoteId s).base i =
        Discv5.LogDistance.ARM64.idWord t.mem (remoteId t).base i

def Nonvolatile (initial final : State) : Prop :=
  ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 30 → final.regs.read i = initial.regs.read i

abbrev ambient := Discv5.Bucket.ARM64.ambient

def CallerInstruction : Instr → Prop
  | .stp .W64 (.gpr _) (.gpr _) (.PreIndex .sp _) => True
  | .stp .W64 (.gpr _) (.gpr _) (.Offset .sp _) => True
  | .ldp .W64 false (.gpr _) (.gpr _) (.PostIndex .sp _) => True
  | .ldp .W64 false (.gpr _) (.gpr _) (.Offset .sp _) => True
  | .addSubImm .W64 .ADD (.gpr _) .sp 0 false => True
  | .addSubImm .W64 .ADD (.gpr _) (.gpr _) _ false => True
  | .addSubImm .W64 .SUBS .xzr (.gpr _) _ false => True
  | .addSubShift .W64 _ (.gpr _) (.gpr _) (.gpr _) .LSL 0 => True
  | .logicalShift .W64 .ORR (.gpr _) _ (.gpr _) .LSL 0 => True
  | .moveWide .W64 .MOVZ (.gpr _) 1 0 => True
  | .bitfield .W64 .UBFM (.gpr _) (.gpr _) 60 59 => True
  | .dataProc2 .W64 .LSLV (.gpr _) (.gpr _) (.gpr _) => True
  | .bl _ | .b _ | .bCond _ _ | .ret .lr => True
  | _ => False

def traceCost (cost : Access → Nat) (events : List Access) : Nat := (events.map cost).sum

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image words
  reference :=
    ∀ s t trace, Entry s → Completed s t trace → output t = reference (targetValue s) (remoteValue s)
  abi :=
    ∀ s t trace, Entry s → Completed s t trace →
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧ Nonvolatile s t ∧ ambient t = ambient s
  memorySafety :=
    ∀ s t trace, Entry s → Completed s t trace →
      (∀ event ∈ trace, Granted s event) ∧
      (∀ addr, ¬(stack s).Contains addr → t.mem.cells addr = s.mem.cells addr) ∧
      (∀ addr, t.mem.perm addr = s.mem.perm addr)
  termination :=
    ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 96 ∧
      StepsUntil (program s.pc) (fun u => u.pc = continuation s) s t ∧
      (∀ other, StepsUntil (program s.pc) (fun u => u.pc = continuation s) s other →
        other.pc = continuation s → other = t)
  concurrency :=
    (∀ s t trace writes, Entry s → Completed s t trace → PeerWrites s writes →
      ∀ event ∈ trace, (∀ i < 4, event.pc + BitVec.ofNat 64 i ∉ writes) ∧
      (∀ addr width, event.read = some (addr, width) → ∀ i < width, addr + BitVec.ofNat 64 i ∉ writes) ∧
      (∀ addr width, event.write = some (addr, width) → ∀ i < width, addr + BitVec.ofNat 64 i ∉ writes)) ∧
    (∀ s t trace other, Entry s → Completed s t trace → StableLoan s other →
      Entry {s with mem := other} →
      ∃ peerFinal, Completed {s with mem := other} peerFinal trace ∧ output peerFinal = output t ∧
        ∀ address, ¬(stack s).Contains address → peerFinal.mem.cells address = other.cells address)
  publicTrace :=
    ∀ s u t v x y, Entry s → Entry u → SamePublic s u →
      Completed s t x → Completed u v y → x = y
  disclosure :=
    ∀ s u t v x y, Entry s → Entry u → SamePublic s u →
      Completed s t x → Completed u v y → x = y ∧ t.pc = v.pc ∧ output t = output v
  timing :=
    ∀ cost s u t v x y, Entry s → Entry u → SamePublic s u →
      Completed s t x → Completed u v y → traceCost cost x = traceCost cost y
  effects := (∀ i ∈ instructions, CallerInstruction i) ∧
    (∀ address, (program address).externAt? address = none) ∧
    Discv5.LogDistance.ARM64.requirements.effects

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.LookupDistances.ARM64
