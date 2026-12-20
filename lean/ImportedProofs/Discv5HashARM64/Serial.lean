import ImportedProofs.Discv5HashARM64.KeccakResult
import ImportedProofs.Discv5HashARM64.ShaResult

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)

structure Entry (base copy sha keccak : Address) (calls : CallWords) (initial : State) : Prop where
  raw : RawCopyEntry base copy calls initial
  /-- A projected execution view only needs SHA permissions on the SHA path.
      Relocations for both alternatives remain mandatory. -/
  shaResources : selector initial = 0#64 → ShaResources sha initial
  keccakResources : KeccakResources keccak initial
  relocations : DigestRelocations base sha keccak calls
  wrapperKeccak : (keccakImage keccak).Disjoint ⟨base, 132⟩
  wrapperSeparate : (⟨base, 132⟩ : Region).Disjoint (stackOwned initial)
  wrapperDigest : (digestRegion initial).Disjoint ⟨base, 132⟩

structure SerialResult (base : Address) (calls : CallWords) (initial out : State) : Prop where
  fetched : Steps (program base calls) initial out
  returnAddress : out.pc = initial.readReg64 .lr
  running : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI initial out
  digest : memoryBytes32 out.mem (digestAddress initial) =
    (reference (selector initial) (input initial)).2.map UInt8.toBitVec
  footprint : ∀ p, ¬(stackOwned initial).Contains p → ¬(digestRegion initial).Contains p →
    out.mem.cells p = initial.mem.cells p

theorem serial {base copy sha keccak : Address} {calls : CallWords} {initial : State}
    (entry : Entry base copy sha keccak calls initial) (fpcr : BitVec 32) :
    ∃ out, SerialResult base calls initial out := by
  by_cases caseSHA : selector initial = 0#64
  · obtain ⟨_, _, _, _, out, _, _, _, ran, pc, _, live, abi, status, digest, footprint⟩ :=
      sha_branch_result entry.raw (entry.shaResources caseSHA) entry.relocations entry.wrapperSeparate entry.wrapperDigest caseSHA fpcr
    exact ⟨out, ran, pc, live, status, abi, digest, footprint⟩
  · obtain ⟨_, _, _, _, out, _, _, _, ran, pc, _, live, abi, status, digest, footprint⟩ :=
      keccak_branch_result entry.raw entry.keccakResources entry.relocations entry.wrapperSeparate entry.wrapperDigest entry.wrapperKeccak caseSHA fpcr
    exact ⟨out, ran, pc, live, status, abi, digest, footprint⟩

end Discv5.Hash.ARM64
