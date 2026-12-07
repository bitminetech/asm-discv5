import Proofs.Discv5LookupDistancesRISCV64Execute
import Requirements.Discv5LogDistanceRISCV64
import Reference.Discv5LookupDistances

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view OwnsPhysical savedGpr)

def output (s : Machine) : Option Address × Option Address :=
  (s.regs.get? .x10, s.regs.get? .x11)

structure Transcript where
  caller : List Access
  callee : List Discv5.LogDistance.RISCV64.Access
  resumed : List Access

def Transcript.length (trace : Transcript) : Nat :=
  trace.caller.length + trace.callee.length + trace.resumed.length

/-- The observed call retires the two pieces of the caller separated by the
native callee's first arrival at the saved inner continuation. The outer
continuation is disjoint from both deployed bodies. -/
def Completed (base : Address) (s t : Machine) (trace : Transcript) : Prop :=
  ∃ child resumed,
    BodyReplay base (link s) s trace.caller child ∧ child.regs.get? .PC = some (target base) ∧
    Discv5.LogDistance.RISCV64.Completed (target base) child resumed trace.callee ∧
    resumed.regs.get? .PC = some (resume base) ∧
    BodyReplay base (link s) resumed trace.resumed t ∧ t.regs.get? .PC = some (link s)

def recordedTarget (p : Placement) (s : Machine) : Discv5.LogDistance.NodeId :=
  Discv5.LogDistance.RISCV64.readNodeId (view p s) (targetId s).base

def recordedRemote (p : Placement) (s : Machine) : Discv5.LogDistance.NodeId :=
  Discv5.LogDistance.RISCV64.readNodeId (view p s) (remoteId s).base

def SameArguments (s t : Machine) : Prop :=
  (targetId s).base = (targetId t).base ∧ (remoteId s).base = (remoteId t).base ∧
    stackPointer s = stackPointer t ∧ link s = link t

/-- Discovery IDs and the call's placements are public. The exclusive spill
frame and its saved register values remain private. -/
def SamePublic (p q : Placement) (s t : Machine) : Prop :=
  SameArguments s t ∧ ∀ i < 32,
    (view p s).byteAt ((targetId s).base + BitVec.ofNat 64 i) =
      (view q t).byteAt ((targetId t).base + BitVec.ofNat 64 i) ∧
    (view p s).byteAt ((remoteId s).base + BitVec.ofNat 64 i) =
      (view q t).byteAt ((remoteId t).base + BitVec.ofNat 64 i)

def Protected (base : Address) (s : Machine) (addr : Address) : Prop :=
  InputCode base addr ∨ InputData s addr ∨ (stack s).Contains addr

def ProtectedPhysical (p : Placement) (base : Address) (s : Machine) (phys : Address) : Prop :=
  ∃ addr, Protected base s addr ∧ p.physical addr = phys

def PeerWrites (p : Placement) (base : Address) (s : Machine) (writes : List Address) : Prop :=
  ∀ addr ∈ writes, ¬ ProtectedPhysical p base s addr

def StableLoan (p q : Placement) (base : Address) (s t : Machine) : Prop :=
  ∀ addr, Protected base s addr → (view p s).byteAt addr = (view q t).byteAt addr

def BodyGranted (p : Placement) (base : Address) (s : Machine) (event : Access) : Prop :=
  (callerCode base).Contains event.pc ∧
  (∀ fetch ∈ event.granules, ∀ i < fetch.2, let addr := fetch.1 + BitVec.ofNat 64 i
    (callerCode base).Contains addr ∧ p.executable addr) ∧
  (∀ addr width, event.read = some (addr, width) → width = 8 ∧ Span (stack s) addr width ∧
    ∀ i < width, p.readable (addr + BitVec.ofNat 64 i)) ∧
  (∀ addr width, event.write = some (addr, width) → width = 8 ∧ Span (stack s) addr width ∧
    ∀ i < width, p.writable (addr + BitVec.ofNat 64 i))

def CalleeGranted (p : Placement) (base : Address) (s : Machine)
    (event : Discv5.LogDistance.RISCV64.Access) : Prop :=
  (calleeCode base).Contains event.pc ∧
  (∀ fetch ∈ event.granules, ∀ i < fetch.2, let addr := fetch.1 + BitVec.ofNat 64 i
    (calleeCode base).Contains addr ∧ p.executable addr) ∧
  ∀ addr, event.data = some addr → InputData s addr ∧ p.readable addr

def BodyPeers (p : Placement) (writes : List Address) (event : Access) : Prop :=
  (∀ fetch ∈ event.granules, ∀ i < fetch.2, p.physical (fetch.1 + BitVec.ofNat 64 i) ∉ writes) ∧
  (∀ addr width, event.read = some (addr, width) ∨ event.write = some (addr, width) →
    ∀ i < width, p.physical (addr + BitVec.ofNat 64 i) ∉ writes)

def CalleePeers (p : Placement) (writes : List Address) (event : Discv5.LogDistance.RISCV64.Access) : Prop :=
  (∀ fetch ∈ event.granules, ∀ i < fetch.2, p.physical (fetch.1 + BitVec.ofNat 64 i) ∉ writes) ∧
  ∀ addr, event.data = some addr → p.physical addr ∉ writes

def Admitted : instruction → Prop
  | .ITYPE (_, _, _, .ADDI) | .SHIFTIOP (_, _, _, .SLLI) => True
  | .BTYPE (_, _, _, .BGEU) | .BTYPE (_, _, _, .BLTU) | .BTYPE (_, _, _, .BGE) => True
  | .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .SUB) | .RTYPE (_, _, _, .OR) | .RTYPE (_, _, _, .SLL) => True
  | .JAL _ | .JALR (0, .Regidx 1, .Regidx 0) => True
  | .LOAD (_, .Regidx 2, _, false, 8) | .STORE (_, _, .Regidx 2, 8) => True
  | _ => False

/-- Timing charges only the architectural fetch, ordinary RAM, and retired
instruction trace. Physical timing also relies on the platform's latency for
the admitted scalar instructions and ordinary memory, including private spills. -/
def traceCost (body : Access → Nat) (callee : Discv5.LogDistance.RISCV64.Access → Nat) (trace : Transcript) : Nat :=
  (trace.caller.map body).sum + (trace.callee.map callee).sum + (trace.resumed.map body).sum

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference :=
    ∀ p s base t trace, Entry p s base → Completed base s t trace →
      let expected := reference (recordedTarget p s) (recordedRemote p s)
      output t = (some expected.1, some expected.2)
  abi :=
    ∀ p s base t trace, Entry p s base → Completed base s t trace →
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Kept s t
  memorySafety :=
    ∀ p s base t trace, Entry p s base → Completed base s t trace →
      (∀ e ∈ trace.caller ++ trace.resumed, BodyGranted p base s e) ∧
      (∀ e ∈ trace.callee, CalleeGranted p base s e) ∧
      (∀ addr, ¬ OwnsPhysical p s addr → t.mem[addr.toNat]? = s.mem[addr.toNat]?)
  termination :=
    ∀ p s base, Entry p s base → ∃ t trace, Completed base s t trace ∧ trace.length ≤ 393 ∧
      ∀ other obs, Completed base s other obs → other = t ∧ obs = trace
  concurrency :=
    (∀ p s base t trace writes, Entry p s base → Completed base s t trace → PeerWrites p base s writes →
      (∀ e ∈ trace.caller ++ trace.resumed, BodyPeers p writes e) ∧
      (∀ e ∈ trace.callee, CalleePeers p writes e)) ∧
    (∀ p q s u base t trace, Entry p s base → Entry q u base → SameArguments s u →
      StableLoan p q base s u → Completed base s t trace →
      ∃ v, Completed base u v trace ∧ output v = output t ∧
        ∀ addr, ¬ OwnsPhysical q u addr → v.mem[addr.toNat]? = u.mem[addr.toNat]?)
  publicTrace :=
    ∀ p q s u base t v trace other, Entry p s base → Entry q u base → SamePublic p q s u →
      Completed base s t trace → Completed base u v other → trace = other
  disclosure :=
    ∀ p q s u base t v trace other, Entry p s base → Entry q u base → SamePublic p q s u →
      Completed base s t trace → Completed base u v other → trace = other ∧
        t.regs.get? .PC = v.regs.get? .PC ∧ output t = output v
  timing :=
    ∀ body callee p q s u base t v trace other, Entry p s base → Entry q u base → SamePublic p q s u →
      Completed base s t trace → Completed base u v other → traceCost body callee trace = traceCost body callee other
  effects :=
    (∀ site ∈ sites, Admitted site.scalar) ∧
    ∀ p s base t trace, Entry p s base → Completed base s t trace → Kept s t

end Discv5.LookupDistances.RISCV64
