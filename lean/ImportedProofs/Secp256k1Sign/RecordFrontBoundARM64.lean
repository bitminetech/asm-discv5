import ImportedProofs.Secp256k1Sign.RecordTailBoundARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


open Discv5.Hash.ARM64 (instructionBound digestBound count)
open EthLib.Cryptography.Hash.Keccak (RATE_256)

def digestBudget (n : Nat) := 36 + 5 * n + (8208 + 7351 * (n / RATE_256))
def frontBudget (x : Input) := 1297 + 511 * x.entries.length + digestBudget (content x).length

theorem Front.bound {l link scope a fpcr i x sk s t u v e c}
    (h : Front l link scope a fpcr i x sk s t u v e c) :
    e.ticks ≤ frontBudget x := by
  obtain ⟨prefixSize,_,fields⟩ := h.payloadRun.bound
  obtain ⟨header,copy⟩ := h.contentRun.bound
  have digest := h.digestRun.bound
  rw [instructionBound,digestBound,h.digestRun.selected,if_neg (by decide : (1 : BitVec 64) ≠ 0#64),
    count,h.digestRun.size] at digest
  unfold FrontEvents.ticks frontBudget digestBudget
  omega

end Discv5.RecordBuild.ARM64
