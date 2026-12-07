import Models.Discv5LogDistanceARM64

namespace Discv5.LogDistance.ARM64

open Arm64 Discv5.Baseline

/-- A replay ends at its first arrival at the caller continuation. -/
def Completed (initial final : State) (trace : List Access) : Prop :=
  Retires initial.pc initial trace final ∧ final.pc = continuation initial ∧
    ∀ event ∈ trace, event.1 ≠ continuation initial

def Granted (initial : State) (event : Access) : Prop :=
  (∀ j < 4, (code initial).Contains (event.1 + BitVec.ofNat 64 j)) ∧
    initial.mem.canExec event.1 4 = true ∧
    ∀ addr width, event.2 = some (addr, width) →
      width = 8 ∧ initial.mem.canRead addr width = true ∧
        ((∀ j < width, (leftBuffer initial).Contains (addr + BitVec.ofNat 64 j)) ∨
         (∀ j < width, (rightBuffer initial).Contains (addr + BitVec.ofNat 64 j)))

/-- The caller invokes this helper on public discovery node IDs. The protocol derives these
IDs by hashing the public keys (wire.md, Node Identity and Addresses, and enr.md, Identity
Schemes). When a caller repurposes the helper, it must still classify both inputs as public.
All 64 input bytes, buffer locations, stack address, entry address, and return address are public. -/
def SamePublic (a b : State) : Prop :=
  a.pc = b.pc ∧ (leftBuffer a).base = (leftBuffer b).base ∧
    (rightBuffer a).base = (rightBuffer b).base ∧ a.sp = b.sp ∧
    continuation a = continuation b ∧
    ∀ i < 4,
      idWord a.mem (leftBuffer a).base i = idWord b.mem (leftBuffer b).base i ∧
      idWord a.mem (rightBuffer a).base i = idWord b.mem (rightBuffer b).base i

def Protected (s : State) (addr : Address) : Prop :=
  (code s).Contains addr ∨ (leftBuffer s).Contains addr ∨ (rightBuffer s).Contains addr

/-- The caller keeps the code and the two input loans accessible, resident in ordinary memory,
and stable until return. Multiple calls may share either loan. A peer may change unprotected
addresses. The scheduler preserves registers and memory authority for the active invocation. -/
def StableLoan (s : State) (other : Memory) : Prop :=
  ∀ addr, Protected s addr → other.cells addr = s.mem.cells addr

def PeerWrites (s : State) (writes : List Address) : Prop :=
  ∀ addr ∈ writes, ¬ Protected s addr

/-- Every admitted operation is an integer operation, an input-only load, or an in-symbol branch
or return. The exact decoded operands select integer general-purpose registers, with no stack or
memory destinations, calls, or system instructions. -/
def LeafInstruction : Instr → Prop
  | .moveWide .W64 .MOVZ (.gpr _) _ _ => True
  | .ldr .W64 .X64 false (.gpr _) (.RegOffset (.gpr _) (.gpr _) .UXTX 0) => True
  | .logicalShift .W64 .EOR (.gpr _) (.gpr _) (.gpr _) .LSL 0 => True
  | .dataProc1 .W64 .REV (.gpr _) (.gpr _) => True
  | .dataProc1 .W64 .CLZ (.gpr _) (.gpr _) => True
  | .cbz .W64 true (.gpr _) _ => True
  | .addSubImm .W64 .ADD (.gpr _) (.gpr _) _ false => True
  | .addSubImm .W64 .SUB (.gpr _) (.gpr _) _ false => True
  | .addSubImm .W64 .SUBS .xzr (.gpr _) _ false => True
  | .addSubShift .W64 .SUB (.gpr _) (.gpr _) (.gpr _) .LSL 0 => True
  | .bCond .CC _ => True
  | .ret (.gpr _) => True
  | _ => False

/-- This architectural timing model assigns costs to public instruction and read sites, with
equal public operands admitted in the paired executions. Public scheduling, mappings, cache
state, and branch-predictor state are deployment assumptions. Branches and CLZ use only public
node-ID data, and the code never reads the stack. Applying the result to physical timing requires
deployment evidence that there is no dependency on unrelated secret state. No DIT assumption
or fixed latency for CLZ is needed. -/
def traceCost (latency : Access → Nat) (trace : List Access) : Nat :=
  (trace.map latency).sum

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image words
  reference :=
    ∀ s t trace, Entry s → Completed s t trace →
      t.readReg64 (.gpr 0#5) = BitVec.ofNat 64
        (reference (readNodeId s.mem (leftBuffer s).base) (readNodeId s.mem (rightBuffer s).base))
  abi :=
    ∀ s t trace, Entry s → Completed s t trace →
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧ Preserves s t
  memorySafety :=
    ∀ s t trace, Entry s → Completed s t trace → (∀ event ∈ trace, Granted s event) ∧ t.mem = s.mem
  termination :=
    ∀ s, Entry s →
      ∃ t trace, Completed s t trace ∧ trace.length ≤ 40 ∧
        StepsUntil (program s.pc) (fun u => u.pc = continuation s) s t ∧
        (∀ other, StepsUntil (program s.pc) (fun u => u.pc = continuation s) s other →
          other.pc = continuation s → other = t)
  concurrency :=
    (∀ s t trace writes, Entry s → Completed s t trace → PeerWrites s writes →
      ∀ event ∈ trace, (∀ j < 4, event.1 + BitVec.ofNat 64 j ∉ writes) ∧
        (∀ addr width, event.2 = some (addr, width) → ∀ j < width, addr + BitVec.ofNat 64 j ∉ writes)) ∧
    (∀ s other t trace, Entry s → StableLoan s other → other.canExec (continuation s) 4 = true →
      Completed s t trace → ∃ otherFinal, Completed {s with mem := other} otherFinal trace ∧
        otherFinal.readReg64 (.gpr 0#5) = t.readReg64 (.gpr 0#5) ∧ otherFinal.mem = other)
  publicTrace :=
    ∀ a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb → ta = tb
  disclosure :=
    ∀ a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb →
      af.readReg64 (.gpr 0#5) = bf.readReg64 (.gpr 0#5) ∧ af.pc = bf.pc ∧ ta = tb
  timing :=
    ∀ latency a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb → traceCost latency ta = traceCost latency tb
  effects :=
    (∀ i ∈ instructions, LeafInstruction i) ∧
    (∀ s middle trace, Entry s → Retires s.pc s trace middle → middle.mem = s.mem ∧ middle.sp = s.sp) ∧
    (∀ s t trace, Entry s → Completed s t trace → Preserves s t)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.LogDistance.ARM64
