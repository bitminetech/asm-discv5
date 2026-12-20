import ImportedProofs.Secp256k1Sign.RecordChangeResidentRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeSaveRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Baseline (Region)
open Discv5.RecordBuild.Change
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000


variable {live : Discv5.Baseline.Address → Prop}

open Discv5.Bucket.RISCV64 (view)

theorem Saved.resident {layout : TranslatedMemory} {p : Placement} {s : CPU} {m n : RegisterMachine}
    {b : Discv5.Bucket.RISCV64.Placement} {tr} (g : SaveGrant layout p s m) (h : Saved p s m n tr)
    (same : b.physical = p.physical)
    (apart : ∀ q, live q → ∀ j < 1544, p.physical q ≠ p.physical (tmpPtr s + BitVec.ofNat 64 j)) :
    Retained live (view b m).byteAt (view b n).byteAt := by
  have transfer := h.1.2.2
  rw [pointer,(at_save g).dst,Option.getD_some] at transfer
  intro q hq
  simp only [view,same]
  exact transfer.frame q (apart q hq)

end Discv5.RecordChange.RISCV64
