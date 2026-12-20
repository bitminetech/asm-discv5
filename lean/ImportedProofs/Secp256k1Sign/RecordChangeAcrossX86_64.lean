import ImportedProofs.Secp256k1Sign.RecordChangeResidentX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeSaveX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change
open Discv5.Copy.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] execute


open Crypto.X86_64 (byteView)

variable {live : Discv5.Baseline.Address → Prop}

theorem Saved.resident {s t : Cpu} {tr} {g : Grants} (a : SaveGrant g s) (h : Saved s t tr)
    (off : ∀ q, live q → 48 ≤ (q - savedBase s).toNat ∧ 8 ≤ (q - (s.regs.rsp - 64)).toNat)
    (apart : ∀ q, live q → ∀ j < 1544, q ≠ tmpPtr s + BitVec.ofNat 64 j) :
    Retained live s.mem.read t.mem.read := by
  have transfer := h.1.2.2
  rw [(at_save a).dst,(at_save a).memory] at transfer
  intro q hq
  apply (transfer.frame _ (apart q hq)).trans
  rw [pushed,store64_outside _ _ _ _ (off q hq).2,← frame_saved_memory .entry]
  exact frame_saved_outside .entry s _ (off q hq).1

end Discv5.RecordChange.X86_64
