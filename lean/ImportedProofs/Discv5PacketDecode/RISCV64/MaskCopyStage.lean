import ImportedProofs.Discv5PacketDecode.RISCV64.IVFrame
import ImportedProofs.Discv5PacketDecode.RISCV64.MaskCopyResult
import ImportedProofs.Discv5PacketDecode.RISCV64.MaskGrants

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (SamePermission sameExec)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 20000
set_option maxHeartbeats 450000

theorem frame_byte_stack {linked : LinkedImage} {initial : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked initial packet node) (i : Nat) (bound : i < 1152) :
    (stackBuffer initial).Contains (frameBase initial + BitVec.ofNat 64 i) := by
  have span := caller_region_contains_offset (stackBuffer initial) entry.stackAccess.valid
    (1488 + i) (by change 1488 + i < 2640; omega)
  change (stackBuffer initial).Contains ((initial.reg 2 - 2640#64) + BitVec.ofNat 64 (1488 + i)) at span
  have base : initial.reg 2 - 2640#64 + 1488#64 = frameBase initial := by
    simp [frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 1488 = 1488#64 from rfl, base] at span

def Temp (initial : CPU) (a : Addr) : Prop :=
  (stackBuffer initial).Contains a ∧ ¬ (savedBuffer initial).Contains a

theorem frame_temp {linked : LinkedImage} {initial : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked initial packet node) (i : Nat) (low : 112 ≤ i) (high : i < 1152) :
    Temp initial (frameBase initial + BitVec.ofNat 64 i) := by
  refine ⟨frame_byte_stack entry i high, ?_⟩
  have room : (frameBase initial).toNat + 1152 ≤ 2^64 := by
    have fit := entry.stackAvailable
    have lim := (initial.reg 2).isLt
    rw [frameBase, BitVec.toNat_sub_of_le (show (1152#64).toNat ≤ (initial.reg 2).toNat by
      change 1152 ≤ (initial.reg 2).toNat; omega)]
    change (initial.reg 2).toNat - 1152 + 1152 ≤ 2^64
    omega
  intro inside
  have bound := inside.2
  rw [saved_base, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)] at bound
  change (frameBase initial).toNat + i < (frameBase initial).toNat + 104 at bound
  omega

theorem descriptor_preserves {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked initial packet node) (stack : s.reg 2 = frameBase initial)
    (path : LogicalLocalPath linked (linkedAddress linked) s (descriptorSites linked) (descriptorArgs s))
    (p : Addr) (away : ¬ Temp initial p) :
    (descriptorArgs s).mem.cells p = s.mem.cells p := by
  apply path.preserves_cell_of_data
  rw [descriptor_instructions, descriptor_trace]
  intro access inside
  obtain ⟨offset, member, rfl⟩ := List.mem_map.mp inside
  have positions : offset = 128#64 ∨ offset = 112#64 ∨ offset = 120#64 ∨
      offset = 648#64 ∨ offset = 632#64 ∨ offset = 640#64 := by simpa using member
  have last : 112 ≤ offset.toNat ∧ offset.toNat ≤ 648 := by
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  intro i span equal
  apply away
  have address : offset = BitVec.ofNat 64 offset.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← equal, stack, BitVec.add_assoc]
  have sum : offset + BitVec.ofNat 64 i = BitVec.ofNat 64 (offset.toNat + i) := by
    rw [BitVec.ofNat_add, ← address]
  rw [sum]
  exact frame_temp entry (offset.toNat + i) (by omega) (by change i < 8 at span; omega)

def maskPreCopySites (linked : LinkedImage) (bytes : Nat) : List Site :=
  clampSites bytes ++ descriptorSites linked

def maskPreCopy (s : CPU) (bytes : Nat) : CPU := descriptorArgs (clamped s bytes)

theorem masked_bytes_after_frame {linked : LinkedImage} {initial s out : CPU}
    {packet : ByteList} {node : NodeId} (entry : Entry linked initial packet node)
    (encoded : EncodedByteList s.mem (initial.reg 10) packet)
    (source : out.reg 11 = initial.reg 10 + BitVec.ofNat 64 (packet.offset + 16))
    (shared : ∀ p, ¬ (stackBuffer initial).Contains p → out.mem.cells p = s.mem.cells p) :
    Bytes out.mem (out.reg 11) (masked packet.bytes) := by
  intro i hi
  rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
  have bound : packet.offset + 16 + i < packet.size := by
    have length := hi
    rw [masked_length] at length
    have lt : i < packet.bytes.size - 16 :=
      Nat.lt_of_lt_of_le length (Nat.min_le_right _ _)
    obtain ⟨_, _, _, fits⟩ := entry.packetLayout
    omega
  have p := caller_region_contains_offset (inputBuffer initial packet.size) entry.packetAccess.valid _ bound
  have away : ¬ (stackBuffer initial).Contains _ :=
    fun collision => entry.exclusive _ (.inr collision) (.inl p)
  have original := encoded_mask_slice s.mem (initial.reg 10) packet encoded i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at original
  exact (read8_of_cell _ (shared _ away)).trans original

private theorem after_clamp {linked : LinkedImage} {initial s q : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked initial packet node)
    (encoded : EncodedByteList s.mem (initial.reg 10) packet)
    (sp : q.reg 2 = frameBase initial) (data : q.reg 20 = initial.reg 10 + BitVec.ofNat 64 packet.offset)
    (count : (q.reg 5).toNat = min (packet.bytes.size - 16) 496)
    (memory : q.mem = s.mem)
    (descriptor : LogicalLocalPath linked (linkedAddress linked) q (descriptorSites linked) (descriptorArgs q)) :
    let out := descriptorArgs q
    out.reg 10 = frameBase initial + 136#64 ∧
    out.reg 11 = initial.reg 10 + BitVec.ofNat 64 (packet.offset + 16) ∧
    (out.reg 12).toNat = (maskInputValue packet.bytes).bytes.size ∧
    q.reg 5 = BitVec.ofNat 64 (maskInputValue packet.bytes).bytes.size ∧
    Bytes out.mem (out.reg 11) (masked packet.bytes) ∧ out.reg 2 = frameBase initial ∧
    (∀ p, ¬ (stackBuffer initial).Contains p → out.mem.cells p = s.mem.cells p) := by
  have dt := descriptor_shape q
  have countExact : (q.reg 5).toNat = (maskInputValue packet.bytes).bytes.size := by
    rw [mask_input_length, count, Nat.min_comm]
  have word : q.reg 5 = BitVec.ofNat 64 (maskInputValue packet.bytes).bytes.size := by
    rw [← countExact, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have source := dt.2.1.trans (congrArg (· + 16#64) data)
  change (descriptorArgs q).reg 11 = initial.reg 10 + BitVec.ofNat 64 packet.offset + BitVec.ofNat 64 16 at source
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at source
  have shared (p : Addr) (away : ¬ (stackBuffer initial).Contains p) :
      (descriptorArgs q).mem.cells p = s.mem.cells p :=
    (descriptor_preserves entry sp descriptor p (fun h => away h.1)).trans
      (congrArg (fun m : Memory => m.cells p) memory)
  have frozen := masked_bytes_after_frame (s := s) (out := descriptorArgs q) entry encoded source shared
  exact ⟨dt.1.trans (congrArg (· + 136#64) sp), source,
    (congrArg BitVec.toNat dt.2.2.1).trans countExact, word, frozen, dt.2.2.2.1.trans sp, shared⟩

theorem mask_pre_copy {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked initial packet node) (large : 16 ≤ packet.bytes.size)
    (pc : s.pc = resumePC linked 68) (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (permissions : SamePermission initial s)
    (size : (s.reg 21).toNat = packet.bytes.size) (stack : s.reg 2 = frameBase initial)
    (payload : s.reg 20 = initial.reg 10 + BitVec.ofNat 64 packet.offset)
    (encoded : EncodedByteList s.mem (initial.reg 10) packet) :
    let bytes := packet.bytes.size
    let q := clamped s bytes
    let out := maskPreCopy s bytes
    LogicalLocalPath linked (linkedAddress linked) s (maskPreCopySites linked bytes) out ∧
    out.pc = callPC linked 138 ∧ out.reg 10 = frameBase initial + 136#64 ∧
    out.reg 11 = initial.reg 10 + BitVec.ofNat 64 (packet.offset + 16) ∧
    (out.reg 12).toNat = (maskInputValue packet.bytes).bytes.size ∧
    q.reg 5 = BitVec.ofNat 64 (maskInputValue packet.bytes).bytes.size ∧
    Bytes out.mem (out.reg 11) (masked packet.bytes) ∧ out.reg 2 = frameBase initial ∧
    (∀ p, ¬ (stackBuffer initial).Contains p → out.mem.cells p = s.mem.cells p) := by
  dsimp only [maskPreCopy, maskPreCopySites, callPC]
  have sp : (clamped s packet.bytes.size).reg 2 = frameBase initial := (clamped_preserves s packet.bytes.size 2 (by decide) (by decide)).trans stack
  have data : (clamped s packet.bytes.size).reg 20 = initial.reg 10 + BitVec.ofNat 64 packet.offset :=
    (clamped_preserves s packet.bytes.size 20 (by decide) (by decide)).trans payload
  have x := (sameExec permissions (linkedAddress linked) fetchExtent).trans entry.wrapperExec
  have start : s.pc = linkedAddress linked + 72#64 := by
    rw [pc, resumePC, callPC, BitVec.add_assoc]
    rfl
  obtain ⟨clamp, clampPC, count, memory⟩ := clamp_after (linked := linked) (s := s) start size large loaded x
  generalize clamped s packet.bytes.size = q at sp data clamp clampPC count memory ⊢
  have keep : SamePermission initial q := fun a => (permissions a).trans (clamp.permissions a)
  obtain ⟨descriptor, called⟩ := descriptor_executed (linked := linked) (s := q)
    clampPC (by rw [show q.mem = _ from memory]; exact loaded)
    (by rw [show q.mem = _ from memory]; exact x) (descriptor_permitted (s := q) entry sp keep)
  refine ⟨LogicalLocalPath.append (mid := q) clamp descriptor, called, ?_⟩
  exact after_clamp (q := q) (s := s)
    entry encoded sp data count memory descriptor

end Discv5.PacketDecode.RISCV64
