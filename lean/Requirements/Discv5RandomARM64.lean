import ImportedProofs.Discv5RandomARM64.Complete
import Proofs.Baseline

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (ScheduledTrace)

def requirements : Discv5.Baseline.Requirements where
  image := archive
  reference := ∀ base sha copy calls s out events,
    Entry base sha copy calls s → Completed base sha copy calls s out events → Functional s out
  abi := ∀ base sha copy calls s out events,
    Entry base sha copy calls s → Completed base sha copy calls s out events →
    out.pc = s.readReg64 .lr ∧ ModeledCPUABI s out
  memorySafety := ∀ base sha copy calls s out events,
    Entry base sha copy calls s → Completed base sha copy calls s out events →
    (∀ p, ¬(callerStackRegion s).Contains p → ¬(callerCounterRegion s).Contains p →
      ¬(callerOutputRegion s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      (∀ p, out.mem.perm p = s.mem.perm p) ∧
      ∀ event ∈ events, CallAccess (scope base sha copy s) (observedAccessEvent event)
  termination := (∀ base sha copy calls s, Entry base sha copy calls s → ∃ out events,
    Completed base sha copy calls s out events ∧ out.status = .Running ∧ out.pc = s.readReg64 .lr) ∧
    ∀ base sha copy calls s l r le re,
    Completed base sha copy calls s l le → Completed base sha copy calls s r re → (l,le) = (r,re)
  concurrency := ∀ base sha copy calls s serial events,
    Entry base sha copy calls s → Completed base sha copy calls s serial events →
    ∀ (env : BorrowEnvironment (scope base sha copy s) (fun _ => True)) tick actual,
      CPUProjection s = CPUProjection actual → SameCellsOn (scope base sha copy s).protected s.mem actual.mem →
      ∃ out, ScheduledTrace (program base calls) env tick actual events out ∧
        CPUProjection serial = CPUProjection out ∧ SameCellsOn (scope base sha copy s).protected serial.mem out.mem ∧
        ModeledCPUABI actual out ∧ out.pc = s.readReg64 .lr ∧ Functional s out
  publicTrace := ∀ base sha copy calls s t l r le re,
    Entry base sha copy calls s → Entry base sha copy calls t → PublicInputs s t →
    Completed base sha copy calls s l le → Completed base sha copy calls t r re →
    le = re ∧ l.pc = r.pc ∧ l.sp = r.sp
  disclosure := ∀ base sha copy calls s t l r le re,
    Entry base sha copy calls s → Entry base sha copy calls t →
    Completed base sha copy calls s l le → Completed base sha copy calls t r re →
    initialKey s = initialKey t → s.mem.read64 (callerCounterRegion s).base = t.mem.read64 (callerCounterRegion t).base →
    (callerOutputRegion s).bytes = (callerOutputRegion t).bytes →
    l.mem.read64 (callerCounterRegion s).base = r.mem.read64 (callerCounterRegion t).base ∧
    ∀ i < (callerOutputRegion s).bytes,
      l.mem.read8 ((callerOutputRegion s).base + BitVec.ofNat 64 i) =
        r.mem.read8 ((callerOutputRegion t).base + BitVec.ofNat 64 i)
  timing := ∀ (cost : InstructionObservation → Nat) base sha copy calls s t l r le re,
    Entry base sha copy calls s → Entry base sha copy calls t → PublicInputs s t →
    Completed base sha copy calls s l le → Completed base sha copy calls t r re →
    (le.map cost).sum = (re.map cost).sum
  effects := ∀ base sha copy calls s out events,
    Entry base sha copy calls s → Completed base sha copy calls s out events →
    Trace (program base calls) s events out ∧ GlobalTail out = GlobalTail s

end Discv5.Random.ARM64
