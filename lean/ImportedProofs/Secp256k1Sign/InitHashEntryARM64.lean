import ImportedProofs.Secp256k1Sign.InitMountARM64

namespace Discv5.Hash.ARM64
open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Discv5.Copy.ARM64 (Within)

structure InitRawCopyEntry (base copy : Address) (calls : CallWords) (s : State) : Prop where
  stack : StackEntry s
  sourceValid : (sourceRegion s).Valid
  sourceReadable : s.mem.canRead (s.readReg64 .x0) (count s) = true
  sourceSeparate : (sourceRegion s).Disjoint (stackOwned s)
  copyValid : (copyCode copy).Valid
  copySeparate : (copyCode copy).Disjoint (stackOwned s)
  copyLoaded : Discv5.Copy.ARM64.ImageLoaded copy s.mem
  wrapperLoaded : (program base calls).CodeLoaded s.mem
  copyReloc : decode calls.copy = some (.bl (copy - (base + 72#64)))
  resumeAligned : (base + 76#64).toNat % 4 = 0
  resumeSeparate : ¬ Within copy 48 (base + 76#64)

end Discv5.Hash.ARM64

namespace Discv5.Hash.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)

structure InitEntry (base copy sha keccak : Address) (calls : CallWords) (initial : State) : Prop where
  raw : InitRawCopyEntry base copy calls initial
  keccakResources : KeccakResources keccak initial
  relocations : DigestRelocations base sha keccak calls
  wrapperKeccak : (keccakImage keccak).Disjoint ⟨base, 132⟩
  wrapperSeparate : (⟨base, 132⟩ : Region).Disjoint (stackOwned initial)
  wrapperDigest : (digestRegion initial).Disjoint ⟨base, 132⟩

end Discv5.Hash.ARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Hash.ARM64

set_option maxRecDepth 44000
set_option maxHeartbeats 3400000

variable {s : State} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

def digestLink (l : LinkLayout) (f : Frame) :=
  RecordBuild.ARM64.linkedDigest l (f.target l .build)

theorem hash_address (l : LinkLayout) (f : Frame) :
    f.target l .hash = RecordBuild.ARM64.target l (f.target l .build) .digest := by
  cases l <;> simp only [Frame.target,RecordBuild.ARM64.target,BitVec.add_assoc] <;> rfl

theorem HashSite.loan (h : HashSite f s c d)
    (a : InitEntry (f.target l .hash) (digestLink l f).copy (digestLink l f).sha (digestLink l f).keccak
      (digestLink l f).words (invoke l f .hash s)) :
    Entry (f.target l .hash) (digestLink l f).copy (digestLink l f).sha (digestLink l f).keccak
      (digestLink l f).words (invoke l f .hash s) := by
  refine ⟨{a.raw with atBase := rfl, running := h.sitePC.live, limit := ?_},
    ?_,a.keccakResources,a.relocations,a.wrapperKeccak,a.wrapperSeparate,a.wrapperDigest⟩
  · rw [count,(h.args (l := l)).2.1];decide
  · intro sha
    rw [selector,(h.args (l := l)).2.2.2] at sha
    contradiction

end Discv5.Init.ARM64
