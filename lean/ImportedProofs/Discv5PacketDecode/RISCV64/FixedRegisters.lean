import ImportedProofs.Discv5PacketDecode.RISCV64.CopyRanges

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (sameExec TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  ScheduledCopyPath ObservationGranted NativeEffects applyPeer fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.Random.RISCV64 (CopyRegionGrant)
open Discv5.MessageDecrypt.RISCV64 (CopyResult)
open Crypto.ARM64.Imported (caller_region_read)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 18000
set_option maxHeartbeats 450000

open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
  {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
  {placement : Placement}

open Crypto.AES128CTR.RISCV64 hiding constantRegion literalAddress Op
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (maskingKey)
open EthLibPacket.Cryptography.Aes (Block)
open Discv5.MessageDecrypt.RISCV64 (restoreRights noLogicalOutsideWrite)
open Crypto.Baseline (CallAccess)
open LeanRV64D
variable {iv : Block} {t : CPU}


def Fixed (s t : CPU) : Prop :=
  ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r

theorem Fixed.trans {u : CPU} (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  fun r h => (b r h).trans (a r h)

def safeDest : Op → Bool
  | .add d .. | .addi d .. | .slli d .. | .or d .. | .load _ d .. | .auipc d .. => d != 3 && d != 4
  | .branch .. | .jump .. | .store .. | .ret => true
  | _ => false

private theorem safe_sites (linked : LinkedImage) :
    (sites linked).all (fun site => (scalarOp site.instr).all safeDest) = true := by
  cases linked <;> decide +kernel

private theorem safe_reg (op : Op) (width : Nat) (s : CPU) (ok : safeDest op = true) :
    Fixed s ((⟨op, width⟩ : Instruction).step s) := by
  cases op
  case addw => exact Bool.noConfusion (show false = true from ok)
  case and => exact Bool.noConfusion (show false = true from ok)
  case xor => exact Bool.noConfusion (show false = true from ok)
  case andi => exact Bool.noConfusion (show false = true from ok)
  case srli => exact Bool.noConfusion (show false = true from ok)
  case slliw => exact Bool.noConfusion (show false = true from ok)
  case srliw => exact Bool.noConfusion (show false = true from ok)
  all_goals intro r h
  case branch => simp only [Instruction.step]; split <;> rfl
  case store => rfl
  case jump => rfl
  case ret => rfl
  case' add d _ _ | or d _ _ | auipc d _ | addi d _ _ | slli d _ _ | load _ d _ _ =>
    have other : d ≠ 3#5 ∧ d ≠ 4#5 := by
      change ((d != 3#5) && (d != 4#5)) = true at ok
      simpa only [Bool.and_eq_true, bne_iff_ne] using ok
    rcases h with rfl | rfl
    · simp only [Instruction.step, reg_put, reg_advance, if_neg (Ne.symm other.1),
        if_neg (show (3#5 : Reg) ≠ 0 by decide)]
    · simp only [Instruction.step, reg_put, reg_advance, if_neg (Ne.symm other.2),
        if_neg (show (4#5 : Reg) ≠ 0 by decide)]

theorem LogicalLocalPath.fixed {code : List Site}
    (path : LogicalLocalPath linked (linkedAddress linked) s code t) : Fixed s t := by
  induction path with
  | nil => exact fun _ _ => rfl
  | cons loc _ later =>
    have safe := List.all_eq_true.mp (safe_sites linked) _ loc.member
    rw [loc.projection] at safe
    exact (safe_reg _ _ _ safe).trans later

theorem copy_fixed {offset : Nat} {ready final : RegisterMachine}
    (result : CopyResult (copyProfile linked) layout ordinary (enteredState linked offset s) t ready final) :
    Fixed s t := by
  intro r h
  rcases h with rfl | rfl <;> exact CopyResult.preserved_register result _ (by decide) (by decide)

end Discv5.PacketDecode.RISCV64
