import Models.Discv5BucketARM64
import Requirements.Discv5LogDistanceARM64

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline

def Completed (initial final : State) (trace : List Access) : Prop :=
  Replay initial.pc (continuation initial) initial trace final ∧ final.pc = continuation initial

def Readable (s : State) (address : Address) (width : Nat) : Prop :=
  s.mem.canRead address width = true ∧
    ((∀ i < width, (localId s).Contains (address + BitVec.ofNat 64 i)) ∨
     (∀ i < width, (candidateId s).Contains (address + BitVec.ofNat 64 i)) ∨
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
    (localId s).Contains address ∨ (candidateId s).Contains address ∨ (stack s).Contains address

/-- Peers may share the code and read-only ID loans. Each call has an exclusive
stack loan and private per-thread architectural state. -/
def PeerWrites (s : State) (addresses : List Address) : Prop :=
  ∀ address ∈ addresses, ¬ Protected s address

def StableLoan (s : State) (other : Memory) : Prop :=
  ∀ address, Protected s address → other.cells address = s.mem.cells address

def recordedLocalId (s : State) : Discv5.LogDistance.NodeId :=
  Discv5.LogDistance.ARM64.readNodeId s.mem (localId s).base

def recordedCandidateId (s : State) : Discv5.LogDistance.NodeId :=
  Discv5.LogDistance.ARM64.readNodeId s.mem (candidateId s).base

/-- The public node IDs determine the log-distance path and the resulting bucket.
The caller keeps the exclusive stack loan, including register spills, private. -/
def SamePublic (s t : State) : Prop :=
  s.pc = t.pc ∧ (stack s).base = (stack t).base ∧ continuation s = continuation t ∧
  (localId s).base = (localId t).base ∧ (candidateId s).base = (candidateId t).base ∧
    ∀ i < 4,
      Discv5.LogDistance.ARM64.idWord s.mem (localId s).base i =
        Discv5.LogDistance.ARM64.idWord t.mem (localId t).base i ∧
      Discv5.LogDistance.ARM64.idWord s.mem (candidateId s).base i =
        Discv5.LogDistance.ARM64.idWord t.mem (candidateId t).base i

def Nonvolatile (initial final : State) : Prop :=
  ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 →
    final.readReg64 (.gpr i) = initial.readReg64 (.gpr i)

def ambient (s : State) : State :=
  {s with pc := 0, sp := 0, regs := RegFile.empty, mem := Memory.empty, pstate := PState.zero}

def CallerInstruction : Instr → Prop
  | .stp .W64 (.gpr _) (.gpr _) (.PreIndex .sp _) => True
  | .stp .W64 (.gpr _) (.gpr _) (.Offset .sp _) => True
  | .ldp .W64 false (.gpr _) (.gpr _) (.PostIndex .sp _) => True
  | .ldp .W64 false (.gpr _) (.gpr _) (.Offset .sp _) => True
  | .addSubImm .W64 .ADD (.gpr _) .sp _ false => True
  | .addSubImm .W64 .ADD .x0 .x0 72 false => True
  | .bl _ => True
  | .addSubImm .W64 .SUBS .x0 .x0 240 false => True
  | .condSelect .W64 .CSEL .x0 .x0 .xzr .HI => True
  | .ret .lr => True
  | _ => False

/-- Physical timing also requires public translation, cache, predictor, and
scheduling state and data-independent latency for private spills. -/
def traceCost (cost : Access → Nat) (events : List Access) : Nat := (events.map cost).sum

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image words
  reference :=
    ∀ s t trace, Entry s → Completed s t trace →
      t.readReg64 .x0 = BitVec.ofNat 64 (reference (recordedLocalId s) (recordedCandidateId s))
  abi :=
    ∀ s t trace, Entry s → Completed s t trace →
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧ Nonvolatile s t ∧ ambient t = ambient s
  memorySafety :=
    ∀ s t trace, Entry s → Completed s t trace →
      (∀ event ∈ trace, Granted s event) ∧
      (∀ addr, ¬ (stack s).Contains addr → t.mem.cells addr = s.mem.cells addr) ∧
      (∀ addr, t.mem.perm addr = s.mem.perm addr)
  termination :=
    ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 58 ∧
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
      ∃ peerFinal, Completed {s with mem := other} peerFinal trace ∧
        peerFinal.readReg64 .x0 = t.readReg64 .x0 ∧
        ∀ address, ¬ (stack s).Contains address → peerFinal.mem.cells address = other.cells address)
  publicTrace :=
    ∀ s u t v x y, Entry s → Entry u → SamePublic s u →
      Completed s t x → Completed u v y → x = y
  disclosure :=
    ∀ s u t v x y, Entry s → Entry u → SamePublic s u →
      Completed s t x → Completed u v y →
        x = y ∧ t.pc = v.pc ∧ t.readReg64 .x0 = v.readReg64 .x0
  timing :=
    ∀ cost s u t v x y, Entry s → Entry u → SamePublic s u →
      Completed s t x → Completed u v y → traceCost cost x = traceCost cost y
  effects := (∀ i ∈ instructions, CallerInstruction i) ∧
    (∀ address, (program address).externAt? address = none) ∧
    Discv5.LogDistance.ARM64.requirements.effects

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.Bucket.ARM64
