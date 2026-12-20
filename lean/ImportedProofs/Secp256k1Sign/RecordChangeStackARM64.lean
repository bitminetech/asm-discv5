import ImportedProofs.Secp256k1Sign.RecordChangeRetain
import ImportedProofs.Secp256k1Sign.RecordChangeSaveARM64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishARM64
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded

open Discv5.RecordBuild.Change

variable {s t v : State} {live : Address → Prop}

theorem Saved.frame {tr} (g : SaveGrant s) (h : Saved s t tr)
    (span : covers live (s.sp - 96) 96)
    (apart : ∀ a, live a → ∀ j < 1544, a ≠ tmpPtr s + BitVec.ofNat 64 j)
    (keep : Retained live t.mem.read8 v.mem.read8) : StackSaved s v := by
  have transfer := h.1.2.2
  rw [(at_save g).dst,(at_save g).memory] at transfer
  intro i hi
  have access := span i hi
  refine (keep _ access).trans ?_
  exact transfer.frame _ (apart _ access)

theorem adjust_retains (up : Bool) (s : State)
    (read : s.mem.canRead (s.readReg64 .x20 + 104) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x20 + 104) 8 = true)
    (off : ∀ a, live a → ∀ j : Fin 8, a ≠ s.readReg64 .x20 + 104 + BitVec.ofNat 64 j.val) :
    Retained live s.mem.read8 (runDecoded (adjust (op up)) s).mem.read8 := by
  rw [(adjust_effect up read write).2.2.2.1]
  exact Retained.store _ _ _ off

end Discv5.RecordChange.ARM64
