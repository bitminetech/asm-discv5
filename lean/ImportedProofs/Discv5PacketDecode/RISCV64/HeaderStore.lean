import ImportedProofs.Discv5PacketDecode.RISCV64.HeaderFrame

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

theorem header_store {lo : Nat} {value : BitVec 64}
    (mem : t.mem = s.mem.write64 (initial.reg 12 + BitVec.ofNat 64 lo) value) :
    HeaderWrites initial s t lo (lo + 8) ∧
    t.mem.read64 (initial.reg 12 + BitVec.ofNat 64 lo) = value := by
  refine ⟨?_, by rw [mem, Discv5.Reseed.RISCV64.read64_write64]⟩
  intro a away
  rw [mem]
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro i h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
  exact away _ (by omega) (by omega) h

theorem header_copy {offset lo : Nat} {ready final : RegisterMachine}
    (dst : s.reg 10 = initial.reg 12 + BitVec.ofNat 64 lo)
    (result : CopyResult (copyProfile linked) layout ordinary
      (enteredState linked offset s) t ready final) :
    HeaderWrites initial s t lo (lo + (s.reg 12).toNat) := by
  intro a away
  apply result.outside
  intro i hi h
  rw [entered_reg _ _ _ 12 (by decide)] at hi
  rw [entered_reg _ _ _ 10 (by decide), dst, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  exact away _ (by omega) (by omega) h

end Discv5.PacketDecode.RISCV64
