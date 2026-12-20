import ImportedProofs.Discv5HashARM64.Trace

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.Keccak256.ARM64 (Execution ScheduledExecution Invocation MemoryEntry
  roundCode callCode decoded_call_matches)

theorem linked_keccak_scheduled {base : Address} {s out : State}
    {value : Crypto.Reference.ByteList} {extent : Nat} {events : List InstructionObservation}
    (entry : MemoryEntry base s value extent (actualAuthority s.mem))
    (loaded : (Crypto.Keccak256.ARM64.program base).CodeLoaded s.mem)
    (outside : ¬(Crypto.Keccak256.ARM64.callMemory base s extent).scope.protected (s.readReg64 .lr))
    (linked : LinkedKeccak base s value out events)
    (environment : BorrowEnvironment (Crypto.Keccak256.ARM64.callMemory base s extent).scope (fun _ => True))
    (tick : Nat) (fpcr : BitVec 32) :
    ∃ scheduled, ScheduledExecution base environment tick ⟨s,fpcr⟩ events ⟨scheduled,fpcr⟩ ∧
      CPUProjection out = CPUProjection scheduled ∧
      SameCellsOn (Crypto.Keccak256.ARM64.callMemory base s extent).scope.protected out.mem scheduled.mem ∧
      (∀ event ∈ events, CallAccess (Crypto.Keccak256.ARM64.callMemory base s extent).scope (observedAccessEvent event)) := by
  let call : Invocation base := ⟨s, fpcr, value, extent, entry, loaded⟩
  obtain ⟨_, official, certified, _, _, _, _, access⟩ :=
    keccak_linked_call entry loaded fpcr (stationary call.memory.scope) outside
  obtain ⟨body, binary, actual, _⟩ := linked.native
  obtain ⟨bodyB, binaryB, officialNative, _⟩ := certified.native
  cases Option.some.inj (binaryB.symm.trans binary)
  have same := actual.observed_trace.trans officialNative.observed_trace.symm
  rw [← same] at access
  obtain ⟨resources, separate⟩ := actual_call_entry entry
  obtain ⟨_, _, _, _, _, _, path⟩ := decoded_call_matches binary s value resources separate
  obtain ⟨scheduled, run, agrees, memory⟩ :=
    actual.scheduleOwned path.permitted environment access tick s fpcr rfl (fun _ _ => rfl)
  exact ⟨scheduled, run, agrees, memory, access⟩

end Discv5.Hash.ARM64
