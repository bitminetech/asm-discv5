import ImportedProofs.Discv5PacketDecode.RISCV64.ClearWindow
import ImportedProofs.Discv5PacketDecode.RISCV64.ProtocolLoop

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

open EthLibPacket.Networking.Discv5 (PROTOCOL_ID)

variable {t : CPU} {plain : List UInt8}

theorem Live.readonly (live : Live linked initial packet s) (mem : t.mem = s.mem)
    (sp : t.reg 2 = s.reg 2) (key : t.reg 18 = s.reg 18) (header : t.reg 19 = s.reg 19)
    (data : t.reg 20 = s.reg 20) (length : t.reg 21 = s.reg 21) :
    Live linked initial packet t := by
  refine ⟨?_, ?_, ?_, ?_, sp.trans live.stack, key.trans live.node, header.trans live.header,
    data.trans live.payload, (congrArg BitVec.toNat length).trans live.length⟩
  · intro p
    rw [mem]
    exact live.rights p
  · rw [mem]
    exact live.reads
  · rw [mem]
    exact live.shared
  · rw [mem]
    exact live.saves

theorem byte_granted {a : Addr} (read : s.mem.canRead a 1 = true) :
    (Access.read a .byte).permitted s.mem = true := by
  simp [Access.permitted, Width.bytes, read, Nat.mod_one]

theorem Live.protocol (entry : Entry linked initial packet node) (live : Live linked initial packet s)
    {i : Nat} (inside : i < 6) :
    s.mem.read8 (literalAddress linked + BitVec.ofNat 64 i) = (PROTOCOL_ID[i]'inside).toBitVec ∧
    s.mem.canRead (literalAddress linked + BitVec.ofNat 64 i) 1 = true := by
  have h := caller_region_contains_offset (protocolRegion linked) entry.protocolAccess.valid i inside
  refine ⟨?_, live.reads _ _ (entry.protocolAccess.bytes _ h)⟩
  have b := (live.shared _ (.inr (.inr (.inl h)))).trans (entry.protocol ⟨i, inside⟩)
  apply b.trans
  change (PROTOCOL_ID.map UInt8.toBitVec)[i]'(by rw [List.length_map]; exact inside) = _
  rw [List.getElem_map]
  rfl

theorem protocol_matches (entry : Entry linked initial packet node) (live : Live linked initial packet s)
    (bytes : Bytes s.mem (clearBase initial) plain) (size : 6 ≤ plain.length) :
    protocolRange s (clearBase initial) (literalAddress linked) 0 ↔ plain.take 6 = PROTOCOL_ID := by
  have actual : (plain.take 6).length = 6 := by rw [List.length_take, Nat.min_eq_left size]
  have expected : PROTOCOL_ID.length = 6 := rfl
  constructor
  · intro agree
    apply List.ext_get (actual.trans expected.symm)
    intro i l r
    have small : i < 6 := by omega
    change (plain.take 6)[i]'l = PROTOCOL_ID[i]'r
    rw [List.getElem_take]
    exact UInt8.toBitVec_inj.mp ((bytes i (by omega)).symm.trans
      ((agree i (Nat.zero_le _) small).trans (live.protocol entry small).1))
  · intro eq i _ small
    have b := List.getElem_of_eq eq (i := i) (by omega)
    rw [List.getElem_take] at b
    unfold protocolEqual
    rw [bytes i (by omega), b, (live.protocol entry small).1]
    rfl

end Discv5.PacketDecode.RISCV64
