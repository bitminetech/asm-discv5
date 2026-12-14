import ImportedProofs.Discv5PacketDecode.RISCV64.HeaderStore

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

open EthLibPacket.Networking.Discv5 (Authdata PROTOCOL_ID mask)
variable {plain : List UInt8} {flag : UInt8} {nonce : Vector UInt8 12}

def badSize (size : Nat) (flag : UInt8) (n : Nat) : Prop :=
  (flag ≠ 1 ∧ size < 87) ∨ size < 39 + n ∨ 473 < n

instance (size : Nat) (flag : UInt8) (n : Nat) : Decidable (badSize size flag n) := by
  unfold badSize
  infer_instance

structure Fields (packet : ByteList) (node : NodeId) (iv : Block) (plain : List UInt8)
    (flag : UInt8) (nonce : Vector UInt8 12) : Prop where
  size : 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280
  extent : plain.length = min 496 (packet.bytes.size - 16)
  kind : plain[8]? = some flag
  data : nonce.toList = (plain.drop 9).take 12
  decode : reference node packet.bytes =
    if badSize packet.bytes.size flag (authSize plain) then none
    else (v4Auth flag ((plain.drop 23).take (authSize plain))).map
      fun auth => ⟨iv, nonce, auth, iv.toList ++ plain.take (23 + authSize plain)⟩

theorem fields_of_static (size : 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280)
    (large : 16 ≤ packet.bytes.size) (vector : iv = packetIV packet.bytes large)
    (unmasked : plain = mask node iv (masked packet.bytes))
    (id : plain.take 6 = PROTOCOL_ID) (version : (plain.drop 6).take 2 ≠ [0, 0]) :
    ∃ flag nonce, Fields packet node iv plain flag nonce := by
  subst iv plain
  have shape := decoded_size node (packetIV packet.bytes large) packet.bytes size.1
  let data := mask node (packetIV packet.bytes large) (masked packet.bytes)
  have fit : 47 ≤ data.length := shape.1
  have kind := List.getElem?_eq_getElem (l := data) (i := 8) (by omega)
  obtain ⟨nonce, valid, bytes⟩ := vectorOf_exists
    (show ((data.drop 9).take 12).length = 12 by rw [List.length_take, List.length_drop]; omega)
  refine ⟨_, nonce, size, shape.2, kind, bytes, ?_⟩
  rw [packet_reference node packet.bytes size large, decodeClear_after_static _ _ _ id version kind valid]
  rfl

theorem Fields.range (f : Fields packet node iv plain flag nonce) :
    47 ≤ plain.length ∧ plain.length ≤ 496 := by
  have minimum := f.size.1
  rw [f.extent]
  omega

theorem Fields.flag_byte (f : Fields packet node iv plain flag nonce)
    (bytes : Bytes s.mem (clearBase initial) plain) :
    s.mem.read8 (clearBase initial + 8#64) = flag.toBitVec := by
  have fit : 8 < plain.length := Nat.lt_of_lt_of_le (by decide) f.range.1
  have val := (List.getElem?_eq_getElem fit).symm.trans f.kind
  exact (bytes 8 fit).trans (congrArg UInt8.toBitVec (Option.some.inj val))

theorem bytes_slice {a : Addr} (bytes : Bytes s.mem a plain) (off len : Nat) :
    Bytes s.mem (a + BitVec.ofNat 64 off) ((plain.drop off).take len) := by
  intro i present
  rw [List.getElem_take, List.getElem_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply bytes

end Discv5.PacketDecode.RISCV64
