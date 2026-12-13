import ImportedProofs.Secp256k1Decompress.X86_64.Requirements
import ImportedProofs.Secp256k1Decompress.X86_64.Public
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)

theorem baseline_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, run, result, cost, first, access⟩ := c.entry.scheduled_result c.rights env 0
    rw [c.pc] at run
    exact ⟨out, events, ⟨run, result.pc, first⟩, cost, result, fun e he act ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨events, u, v, left, right, retA, retB, firstA, firstB⟩ := same.scheduled a.entry b.entry a.rights b.rights envA envB
    rw [a.pc] at left
    rw [b.pc] at right
    exact ⟨u, v, events, events.length, ⟨⟨left, retA, firstA⟩, rfl⟩, ⟨⟨right, retB, firstB⟩, rfl⟩⟩
  · intro base c env profile events out cost checked
    exact checked.1

end Discv5.Imported.Secp256k1Decompress.X86_64

namespace X86_64.crypto_secp256k1_decompress

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1Decompress.X86_64.baseline_equal

end X86_64.crypto_secp256k1_decompress
