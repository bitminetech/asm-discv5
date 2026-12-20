import ImportedProofs.Secp256k1Sign.RecordTailBoundX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire



def frontBudget (x : Input) := 410 + 246 * x.entries.length + 60333

theorem Front.bound {l link scope a i x sk s t u v e c}
    (h : Front l link scope a i x sk s t u v e c) :
    e.ticks ≤ frontBudget x := by
  obtain ⟨prefixSize,_,fields⟩ := h.payloadRun.bound
  obtain ⟨header,copy⟩ := h.contentRun.bound
  obtain ⟨_,run,eq⟩ := h.digestRun
  have digest := run.bound
  rw [← eq,Hash.X86_64.instructionBound] at digest
  unfold FrontEvents.ticks frontBudget
  split at digest <;> omega


end Discv5.RecordBuild.X86_64
