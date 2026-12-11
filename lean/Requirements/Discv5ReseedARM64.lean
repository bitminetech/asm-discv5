import ImportedProofs.Discv5ReseedARM64.FullSpec
import Proofs.Baseline

/-!
A64 requirements for DiscV5 DRBG reseeding. The independent linked placement
provides the actual direct-call displacement; the recorded object retains
the branch relocation. The continuation is supplied by the calling convention.
-/
namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported

def evaluate (p : Program) : Nat → State → Option (State × List InstructionObservation)
  | 0, s => if s.status = .Running then some (s, []) else none
  | n + 1, s => do
      if s.status != .Running then none else
      let op ← p.fetchMem s.mem s.pc
      let (out, tail) ← evaluate p n (p.evalInst op s)
      pure (out, scheduledObservation p op s :: tail)

def stepsRequired : Nat := 34 + (wholeCallCode 64#64).length

def Completed (base _target : Word) (branch : BitVec 32) (s out : State)
    (trace : List InstructionObservation) : Prop :=
  evaluate (wrapper base branch) stepsRequired s = some (out, trace)

def keyResult (s : State) (out : State) : Prop :=
  memoryBytes32 out.mem (keyAddress s) =
    (reference (initialKey s) (initialEntropy s)).map UInt8.toBitVec

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image (words 0x94000000#32).toList
  reference := (∀ key entropy : Bytes32,
    EthLib.Base.packBytes (reference key entropy) =
      EthLib.Cryptography.Hash.Sha256.Spec.hash ⟨(key ++ entropy).toArray⟩) ∧
    ∀ base target branch s out trace, Entry base target branch s → Completed base target branch s out trace →
      keyResult s out
  abi := ∀ base target branch s out trace, Entry base target branch s → Completed base target branch s out trace →
    out.pc = s.readReg64 .x30 ∧ ModeledCPUABI s out
  memorySafety := ∀ base target branch s out trace, Entry base target branch s → Completed base target branch s out trace →
    (∀ p, ¬ (stackRegion s).Contains p → ¬ (keyRegion s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      AuditedTrace (wrapper base branch) s trace out ∧
      ∀ event ∈ trace, CallAccess (reseedScope base target s) (observedAccessEvent event)
  termination := (∀ base target branch s, Entry base target branch s →
    ∃ out trace, Completed base target branch s out trace ∧ out.status = .Running ∧ out.pc = s.readReg64 .x30) ∧
    ∀ base target branch s left right leftTrace rightTrace,
      Completed base target branch s left leftTrace → Completed base target branch s right rightTrace →
      left = right ∧ leftTrace = rightTrace
  concurrency := ∀ base target branch s serial trace, Entry base target branch s →
    Completed base target branch s serial trace →
    ∀ (env : BorrowEnvironment (reseedScope base target s) (fun _ => True)) tick actual,
      CPUProjection s = CPUProjection actual →
      SameCellsOn (reseedScope base target s).protected s.mem actual.mem →
      ∃ out, ScheduledTrace (wrapper base branch) env tick actual trace out ∧
        CPUProjection serial = CPUProjection out ∧
        SameCellsOn (reseedScope base target s).protected serial.mem out.mem ∧
        ModeledCPUABI actual out ∧ out.pc = s.readReg64 .x30 ∧ keyResult s out
  publicTrace := ∀ base target branch s t l r left right,
    Entry base target branch s → Entry base target branch t → PublicEntry s t →
    Completed base target branch s l left → Completed base target branch t r right → left = right
  disclosure := ∀ base target branch s t l r left right,
    Entry base target branch s → Entry base target branch t →
    initialKey s = initialKey t → initialEntropy s = initialEntropy t →
    Completed base target branch s l left → Completed base target branch t r right →
      memoryBytes32 l.mem (keyAddress s) = memoryBytes32 r.mem (keyAddress t)
  timing := ∀ (cost : InstructionObservation → Nat) base target branch s t l r left right,
    Entry base target branch s → Entry base target branch t → PublicEntry s t →
    Completed base target branch s l left → Completed base target branch t r right →
    (left.map cost).sum = (right.map cost).sum
  effects := ∀ base target branch s out trace, Entry base target branch s → Completed base target branch s out trace →
    FetchedTrace (wrapper base branch) s trace out

end Discv5.Reseed.ARM64
