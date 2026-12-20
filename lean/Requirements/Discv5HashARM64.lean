import ImportedProofs.Discv5HashARM64.Safety

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope CallAccess EnvironmentAccess DataRace)
open Discv5.ARM64.SHA256 (shaFuel)

def resultDigest (s out : State) : Prop :=
  memoryBytes32 out.mem (digestAddress s) = (reference (selector s) (input s)).2.map UInt8.toBitVec

def CopyInterleaving (before after : State) (seen : List Discv5.Copy.ARM64.Observation) : Prop :=
  ∀ p byte, Discv5.Copy.ARM64.PeerAddress before p →
    ∀ mid head tail, Discv5.Copy.ARM64.Replay before.pc (Discv5.Copy.ARM64.continuation before) before head mid →
      Discv5.Copy.ARM64.Replay before.pc (Discv5.Copy.ARM64.continuation before) mid tail after →
      seen = head ++ tail →
      Discv5.Copy.ARM64.Replay before.pc (Discv5.Copy.ARM64.continuation before)
        (Discv5.Copy.ARM64.patch mid p byte) tail (Discv5.Copy.ARM64.patch after p byte)

def ShaInterleaving (base : Address) (s child : State) (seen : List InstructionObservation) : Prop :=
  ∀ (environment : BorrowEnvironment (shaBorrowScope base child 328) (fun _ => True)) tick,
    ∃ out, ScheduledWords environment base tick (wholeCallCode (BitVec.ofNat 64 (message s).bytes.size)) child out seen ∧
      runScheduledToReturn (Crypto.ARM64.Imported.program base) environment.advance (shaFuel (message s)) tick child =
        some (out, seen) ∧
      RaceFreeScheduledPath environment tick (wholeCallCode (BitVec.ofNat 64 (message s).bytes.size)) child seen ∧
      ModeledCPUABI child out ∧ resultDigest s out

def KeccakInterleaving (base : Address) (s child serial : State) (seen : List InstructionObservation) : Prop :=
  ∀ (environment : BorrowEnvironment (Crypto.Keccak256.ARM64.callMemory base child 328).scope (fun _ => True)) tick (fpcr : BitVec 32),
    ∃ out, Crypto.Keccak256.ARM64.ScheduledExecution base environment tick ⟨child, fpcr⟩ seen ⟨out, fpcr⟩ ∧
      CPUProjection serial = CPUProjection out ∧ ModeledCPUABI child out ∧ resultDigest s out

def WholeInterleaving (base copy sha keccak : Address) (calls : CallWords)
    (s serial : State) (seen : CallTrace) : Prop :=
  let scope := wrapperScope base copy sha keccak s
  ∀ (env : BorrowEnvironment scope (fun _ => True)) tick actual,
    CPUProjection s = CPUProjection actual →
    SameCellsOn scope.protected s.mem actual.mem →
    ∃ out copied,
      ScheduledPath (program base calls) env tick actual
        (seen.entered ++ copied ++ seen.dispatched ++ seen.digest ++ seen.returned) out ∧
      copied.map observedAccessEvent = seen.copied.map copyAccessEvent ∧
      CPUProjection serial = CPUProjection out ∧
      SameCellsOn scope.protected serial.mem out.mem ∧
      resultDigest s out

def traceCost (native : InstructionObservation → Nat) (copy : Discv5.Copy.ARM64.Observation → Nat)
    (seen : CallTrace) : Nat :=
  (seen.entered.map native).sum + (seen.copied.map copy).sum + (seen.dispatched.map native).sum +
    (seen.digest.map native).sum + (seen.returned.map native).sum

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image (words ⟨0x94000000, 0x94000000, 0x94000000⟩)
  reference := ∀ base copy sha keccak calls s out seen,
    Entry base copy sha keccak calls s → Completed base copy sha keccak calls s out seen →
      out.readReg64 .x0 = BitVec.ofNat 64 (reference (selector s) (input s)).1 ∧ resultDigest s out
  abi := ∀ base copy sha keccak calls s out seen,
    Entry base copy sha keccak calls s → Completed base copy sha keccak calls s out seen →
      out.pc = s.readReg64 .lr ∧ ModeledCPUABI s out
  memorySafety := ∀ base copy sha keccak calls s out seen,
    Entry base copy sha keccak calls s → Completed base copy sha keccak calls s out seen →
      (∀ event ∈ seen.accesses, CallAccess (wrapperScope base copy sha keccak s) event) ∧
      (∀ p, ¬(stackOwned s).Contains p → ¬(digestRegion s).Contains p → out.mem.cells p = s.mem.cells p)
  termination := ∀ base copy sha keccak calls s, Entry base copy sha keccak calls s →
    ∃ out seen, Completed base copy sha keccak calls s out seen ∧ out.status = .Running ∧
      out.pc = s.readReg64 .lr ∧ seen.length ≤ instructionBound s
  concurrency := ∀ base copy sha keccak calls s out seen,
    Entry base copy sha keccak calls s → Completed base copy sha keccak calls s out seen →
    (∀ ownEvent ∈ seen.accesses, ∀ peerEvent,
      EnvironmentAccess (wrapperScope base copy sha keccak s) peerEvent → ¬DataRace ownEvent peerEvent) ∧
    WholeInterleaving base copy sha keccak calls s out seen ∧
    ∃ copied after, Discv5.Copy.ARM64.Completed (copyState s copy) copied seen.copied ∧
      CopyInterleaving (copyState s copy) copied seen.copied ∧
      ObservedSteps (program base calls) (digestChild s copied sha keccak) seen.digest after ∧
      (if selector s = 0#64 then ShaInterleaving sha s (digestChild s copied sha keccak) seen.digest
        else KeccakInterleaving keccak s (digestChild s copied sha keccak) after seen.digest)
  publicTrace := ∀ base copy sha keccak calls s t l r left right,
    Entry base copy sha keccak calls s → Entry base copy sha keccak calls t → PublicEq s t →
    Completed base copy sha keccak calls s l left → Completed base copy sha keccak calls t r right → left = right
  disclosure := ∀ base copy sha keccak calls s t l r left right,
    Entry base copy sha keccak calls s → Entry base copy sha keccak calls t → selector s = selector t → input s = input t →
    Completed base copy sha keccak calls s l left → Completed base copy sha keccak calls t r right →
      memoryBytes32 l.mem (digestAddress s) = memoryBytes32 r.mem (digestAddress t)
  timing := ∀ nativeCost copyCost base copy sha keccak calls s t l r left right,
    Entry base copy sha keccak calls s → Entry base copy sha keccak calls t → PublicEq s t →
    Completed base copy sha keccak calls s l left → Completed base copy sha keccak calls t r right →
      traceCost nativeCost copyCost left = traceCost nativeCost copyCost right
  effects := ∀ base copy sha keccak calls s out seen,
    Entry base copy sha keccak calls s → Completed base copy sha keccak calls s out seen →
      Steps (program base calls) s out ∧
      (∀ event ∈ seen.accesses, (∀ p, ¬event.releases p) ∧ ∀ p, ¬event.changesProtection p)

end Discv5.Hash.ARM64
