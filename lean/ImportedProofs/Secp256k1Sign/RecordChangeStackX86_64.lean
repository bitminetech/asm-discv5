import ImportedProofs.Secp256k1Sign.RecordChangeRetain
import ImportedProofs.Secp256k1Sign.RecordChangeSaveX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Discv5.Copy.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] execute

open Discv5.RecordBuild.Change

variable {s t v : Cpu} {live : Address → Prop}

theorem Saved.frame {grants : Grants} {tr} (g : SaveGrant grants s) (h : Saved s t tr)
    (span : covers live (savedBase s) 56)
    (apart : ∀ a, live a → ∀ j < 1544, a ≠ tmpPtr s + BitVec.ofNat 64 j)
    (keep : Retained live t.mem.read v.mem.read) : RecordBuild.X86_64.Saved s v := by
  have transfer := h.1.2.2
  rw [(at_save g).dst,(at_save g).memory] at transfer
  intro i hi
  have access := span i hi
  refine (keep _ access).trans ?_
  refine (transfer.frame _ (apart _ access)).trans ?_
  unfold pushed
  apply store64_outside
  have bound : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  unfold savedBase
  change 8 ≤ (s.regs.rsp - 48 + BitVec.ofNat 64 i - (s.regs.rsp - 64)).toNat
  bv_omega

theorem adjust_retains (up : Bool) (s : Cpu)
    (active : s.ms = none)
    (off : ∀ a, live a → 8 ≤ (a - (s.regs.rbp + 104)).toNat) :
    Retained live s.mem.read (step (adjust up) s).mem.read := by
  rw [adjust_effect up s active]
  intro q hq
  exact store64_outside _ _ _ _ (off q hq)

end Discv5.RecordChange.X86_64
