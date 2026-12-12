import ImportedProofs.Discv5ChallengeNew.ARM64.PublicInputs
import ImportedProofs.Discv5ChallengeNewReference
import Proofs.Baseline

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (ScheduledTrace)

/-- A complete call retires the actual linked instructions through its first
arrival at the caller continuation. -/
structure Completed (s t : State) (events : List InstructionObservation) : Prop where
  run : Replay s.pc s events t
  returned : t.pc = s.readReg64 .lr
  live : t.status = .Running
  first : ∀ event ∈ events, event.pc ≠ s.readReg64 .lr

def Disclosed (s t a b : State) : Prop :=
  (∀ i : Fin 32, a.mem.read8 (challenge s + BitVec.ofNat 64 i.val) =
    b.mem.read8 (challenge t + BitVec.ofNat 64 i.val)) ∧
  (∀ i : Fin 32, a.mem.read8 (challenge s + 32#64 + BitVec.ofNat 64 i.val) =
    b.mem.read8 (challenge t + 32#64 + BitVec.ofNat 64 i.val)) ∧
  a.mem.read64 (sentAddress s) = b.mem.read64 (sentAddress t) ∧
  (∀ i < 63, a.mem.read8 (clearAddress s + BitVec.ofNat 64 i) =
    b.mem.read8 (clearAddress t + BitVec.ofNat 64 i)) ∧
  a.mem.read64 (counterAddress s) = b.mem.read64 (counterAddress t)

/-- Costs are fixed by the target and public context. A charge may depend on
the complete sequence of instruction fetches, the public return PC and the
reads and writes per instruction. Operand, physical memory, and caller timing
are covered only when the deployment establishes this timing model. -/
def modeledTime (cost : PublicTrace → Word → Nat) (events : List InstructionObservation)
    (returned : Word) : Nat :=
  cost (publicTrace events) returned

def expectedProtocol : Int × List UInt8 :=
  (-0x15f0, Image.protocol.map UInt8.ofBitVec)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image Image.arm64
  reference := ∀ sha calls s t events, Entry s sha calls → Completed s t events →
    Functional s t ∧ packetBytes (packet (input s)) = .ok (t.mem.readBytes (clearAddress s) 63)
  abi := ∀ sha calls s t events, Entry s sha calls → Completed s t events →
    t.pc = s.readReg64 .lr ∧ ModeledCPUABI s t
  memorySafety := ∀ sha calls s t events, Entry s sha calls → Completed s t events →
    Frame s t.mem ∧ ∀ event ∈ events, CallAccess (scope s sha) (observedAccessEvent event)
  termination := ∀ sha calls s, Entry s sha calls → ∃ t events,
    Completed s t events ∧ StepsUntil (program s.pc) (fun v => v.pc = s.readReg64 .lr) s t ∧
    ∀ u, StepsUntil (program s.pc) (fun v => v.pc = s.readReg64 .lr) s u →
      u.pc = s.readReg64 .lr → u = t
  concurrency := ∀ sha calls s t events,
    Entry s sha calls → Completed s t events →
    ∀ (env : BorrowEnvironment (scope s sha) (fun _ => True)) tick actual n,
      n ≤ events.length →
      CPUProjection s = CPUProjection actual →
      SameCellsOn (scope s sha).protected s.mem actual.mem →
      (∃ mid next out,
        Replay s.pc s (events.take n) mid ∧ Replay s.pc mid (events.drop n) t ∧
        ScheduledTrace (program s.pc) env tick actual (events.take n) next ∧
        CPUProjection mid = CPUProjection next ∧ SameCellsOn (scope s sha).protected mid.mem next.mem ∧
        ScheduledTrace (program s.pc) env (tick + n) next (events.drop n) out ∧
        CPUProjection t = CPUProjection out ∧ SameCellsOn (scope s sha).protected t.mem out.mem ∧
        out.pc = s.readReg64 .lr ∧ ModeledCPUABI actual out ∧ Functional s out)
  publicTrace := ∀ sha calls s t a b left right, Entry s sha calls → Entry t sha calls →
    PublicInputs s t → Completed s a left → Completed t b right →
    publicTrace left = publicTrace right ∧ a.pc = b.pc
  disclosure := ∀ sha calls s t a b left right, Entry s sha calls → Entry t sha calls →
    SameDisclosedFields (input s) (input t) → Completed s a left → Completed t b right →
    Disclosed s t a b
  timing := ∀ cost sha calls s t a b left right, Entry s sha calls → Entry t sha calls →
    PublicInputs s t → Completed s a left → Completed t b right →
    modeledTime cost left a.pc = modeledTime cost right b.pc
  effects := ∀ sha calls s t events, Entry s sha calls → Completed s t events →
    Replay s.pc s events t ∧ GlobalTail t = GlobalTail s ∧
    (∀ event ∈ events, InRegions (codeRegions s sha) event.pc) ∧
    ∀ pc, (program s.pc).externAt? pc = none

end Discv5.ChallengeNew.ARM64
