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

open Discv5.Reseed.RISCV64 (wordFold read_wordFold)
set_option maxHeartbeats 2000000

structure Descriptor (m : Memory) (a : Addr) (capacity count : BitVec 64) : Prop where
  size : m.read64 a = capacity
  offset : m.read64 (a + 8#64) = 24#64
  countValue : m.read64 (a + 16#64) = count

private def associatedSlots : List (Reg × Nat) := [(1, 544), (2, 528), (3, 536)]
private def associatedValue (s : CPU) (r : Reg) : Addr :=
  if r = 1#5 then (s.reg 24 + 39#64) else if r = 2#5 then 536#64 else 24#64

private theorem associated_read (s : CPU) (slot : Reg × Nat) (member : slot ∈ associatedSlots) :
    (writeAssociated s).read64 (s.reg 19 + BitVec.ofNat 64 slot.2) = associatedValue s slot.1 := by
  have folded : writeAssociated s = associatedSlots.foldl (wordFold (s.reg 19) (associatedValue s)) s.mem := rfl
  rw [folded]
  apply read_wordFold _ _ _ _ _ member
  intro a h neq
  simp only [associatedSlots, List.mem_cons, List.not_mem_nil, or_false] at member h
  rcases h with rfl | rfl | rfl <;> rcases member with rfl | rfl | rfl <;>
    first | exact False.elim (neq rfl) | decide +kernel

theorem associated_descriptor (s : CPU) :
    Descriptor (writeAssociated s) (s.reg 19 + 528#64) 536#64 (s.reg 24 + 39#64) := by
  refine ⟨associated_read s (2, 528) (by decide), ?_, ?_⟩
  · rw [BitVec.add_assoc, show (528#64 : Addr) + 8#64 = 536#64 by decide]
    exact associated_read s (3, 536) (by decide)
  · rw [BitVec.add_assoc, show (528#64 : Addr) + 16#64 = 544#64 by decide]
    exact associated_read s (1, 544) (by decide)

theorem associated_writes (header : s.reg 19 = initial.reg 12) (memory : t.mem = writeAssociated s) :
    HeaderWrites initial s t 528 552 := by
  intro a away
  rw [memory, writeAssociated, header]
  refine Eq.trans ( Crypto.ARM64.Imported.read8_write64_outside_ne _ _ _ _ ?_) ?_
  · intro j hit
    rw [BitVec.add_assoc, show (536#64 : Addr) = BitVec.ofNat 64 536 from rfl, ← BitVec.ofNat_add] at hit
    exact away _ (by omega) (by omega) hit
  refine Eq.trans ( Crypto.ARM64.Imported.read8_write64_outside_ne _ _ _ _ ?_) ?_
  · intro j hit
    rw [BitVec.add_assoc, show (528#64 : Addr) = BitVec.ofNat 64 528 from rfl, ← BitVec.ofNat_add] at hit
    exact away _ (by omega) (by omega) hit
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  · intro j hit
    rw [BitVec.add_assoc, show (544#64 : Addr) = BitVec.ofNat 64 544 from rfl, ← BitVec.ofNat_add] at hit
    exact away _ (by omega) (by omega) hit

private def recordSlots : List (Reg × Nat) := [(1, 216), (2, 200), (3, 208)]
private def recordValue (_s : CPU) (r : Reg) : Addr :=
  if r = 1#5 then 0#64 else if r = 2#5 then 324#64 else 24#64

private theorem record_read (s : CPU) (slot : Reg × Nat) (member : slot ∈ recordSlots) :
    (writeEmptyRecord s).read64 (s.reg 19 + BitVec.ofNat 64 slot.2) = recordValue s slot.1 := by
  have folded : writeEmptyRecord s = recordSlots.foldl (wordFold (s.reg 19) (recordValue s)) s.mem := rfl
  rw [folded]
  apply read_wordFold _ _ _ _ _ member
  intro a h neq
  simp only [recordSlots, List.mem_cons, List.not_mem_nil, or_false] at member h
  rcases h with rfl | rfl | rfl <;> rcases member with rfl | rfl | rfl <;>
    first | exact False.elim (neq rfl) | decide +kernel

theorem record_descriptor (s : CPU) :
    Descriptor (writeEmptyRecord s) (s.reg 19 + 200#64) 324#64 0#64 := by
  refine ⟨record_read s (2, 200) (by decide), ?_, ?_⟩
  · rw [BitVec.add_assoc, show (200#64 : Addr) + 8#64 = 208#64 by decide]
    exact record_read s (3, 208) (by decide)
  · rw [BitVec.add_assoc, show (200#64 : Addr) + 16#64 = 216#64 by decide]
    exact record_read s (1, 216) (by decide)

theorem record_writes (header : s.reg 19 = initial.reg 12) (memory : t.mem = writeEmptyRecord s) :
    HeaderWrites initial s t 200 224 := by
  intro a away
  rw [memory, writeEmptyRecord, header]
  refine Eq.trans ( Crypto.ARM64.Imported.read8_write64_outside_ne _ _ _ _ ?_) ?_
  · intro j hit
    rw [BitVec.add_assoc, show (208#64 : Addr) = BitVec.ofNat 64 208 from rfl, ← BitVec.ofNat_add] at hit
    exact away _ (by omega) (by omega) hit
  refine Eq.trans ( Crypto.ARM64.Imported.read8_write64_outside_ne _ _ _ _ ?_) ?_
  · intro j hit
    rw [BitVec.add_assoc, show (200#64 : Addr) = BitVec.ofNat 64 200 from rfl, ← BitVec.ofNat_add] at hit
    exact away _ (by omega) (by omega) hit
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  · intro j hit
    rw [BitVec.add_assoc, show (216#64 : Addr) = BitVec.ofNat 64 216 from rfl, ← BitVec.ofNat_add] at hit
    exact away _ (by omega) (by omega) hit

end Discv5.PacketDecode.RISCV64
