import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentCopyPrepare
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentCopyMemory

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell region_store_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Reference (AES128Key ByteList)
open Discv5.Hash.RISCV64 (LinkedImage)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

theorem save_inside_stack {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (p : Addr) (inside : (saveBuffer s).Contains p) :
    (wrapperStack s).Contains p :=
  regionSlice_inside _ 1600 104 entry.stackAccess.valid (by change 1600 + 104 ≤ 3024; decide) p inside

theorem sealed_inside_stack {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (p : Addr) (inside : (sealedBuffer s).Contains p) :
    (wrapperStack s).Contains p :=
  regionSlice_inside _ 1712 1304 entry.stackAccess.valid (by change 1712 + 1304 ≤ 3024; decide) p inside

theorem sealed_separate_saves {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) : (saveBuffer s).Disjoint (sealedBuffer s) :=
  regionSlices_disjoint _ 1600 104 1712 1304 entry.stackAccess.valid
    (by decide : 1600 + 104 ≤ 1712) (by change 1712 + 1304 ≤ 3024; decide)

theorem copy_prepare_cell_frame {linked : LinkedImage} {s t g : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (gate : ParentGate linked s t g packet header)
    (p : Addr) (outside : ¬ (sealedBuffer s).Contains p) :
    (copyPreparation linked g).mem.cells p = (saveMemory s).cells p := by
  have distance := caller_outside_delta (sealedBuffer s) (sealed_buffer_valid entry) p outside
  rw [(stack_geometry s).2.1, ← gate.sp] at distance
  rw [(copy_prepare_fields linked g).2.2.2.2.2, prepared_header_frame g p (by change 1304 ≤ _ at distance; omega),
    gate.memory]

theorem before_copy_outer_frame {linked : LinkedImage} {s t g : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (gate : ParentGate linked s t g packet header)
    (p : Addr) (outside : ¬(wrapperStack s).Contains p) :
    (copyPreparation linked g).mem.cells p = s.mem.cells p := by
  have offSealed : ¬(sealedBuffer s).Contains p := fun h => outside (sealed_inside_stack entry p h)
  have offSave : ¬(saveBuffer s).Contains p := fun h => outside (save_inside_stack entry p h)
  have distance := caller_outside_delta _ (save_buffer_valid entry) p offSave
  rw [(stack_geometry s).1] at distance
  exact (copy_prepare_cell_frame entry gate p offSealed).trans
    (writeWords_outside _ _ _ 13 p distance)

theorem copy_source_encoding {linked : LinkedImage} {s t g : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (gate : ParentGate linked s t g packet header) :
    let cpu := copyPreparation linked g
    (cpu.reg 11#5 = s.reg 12#5 + s.mem.read64 (s.reg 12#5 + 8#64) + s.mem.read64 (s.reg 10#5 + 544#64)) ∧
    (∀ i : Fin (sealed packet.bytes header).size,
      cpu.mem.read8 (cpu.reg 11#5 + BitVec.ofNat 64 i.val) = (sealed packet.bytes header)[i.val]!.toBitVec) := by
  let cpu := copyPreparation linked g
  have trusted := (copy_prepare_fields linked g).2.2.2.1
  have plain := (copy_prepare_fields linked g).2.2.2.2.2
  have packetSame (p : Addr) (inside : (packetBuffer s packet).Contains p) :
      cpu.mem.cells p = s.mem.cells p :=
    before_copy_outer_frame entry gate p (fun hit => entry.exclusive p (.inl hit) (.inr (.inr (.inl inside))))
  have encoded := entry.packetEncoding.preserved entry.packetLayout (Nat.le_refl packet.size)
    entry.packetAccess.valid packetSame
  have offset : cpu.mem.read64 (g.reg 19#5 + 8#64) = s.mem.read64 (s.reg 12#5 + 8#64) := by
    rw [gate.packet]
    exact encoded.offset.trans entry.packetEncoding.offset.symm
  have count : g.reg 21#5 = s.mem.read64 (s.reg 10#5 + 544#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [gate.aadSize]
    have v := entry.aadEncoding.count
    rw [BitVec.add_assoc, show (528#64 + 16#64) = 544#64 from rfl] at v
    change s.mem.read64 (s.reg 10#5 + 544#64) = _ at v
    rw [v, BitVec.toNat_ofNat]
    obtain ⟨_, _, decoded⟩ := entry.matched
    have bound := decoded.associated_bounds.2.1
    change header.associated.size = header.associated.size % 2^64
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have src : cpu.reg 11#5 = s.reg 12#5 + s.mem.read64 (s.reg 12#5 + 8#64) +
      s.mem.read64 (s.reg 10#5 + 544#64) := by
    rw [show cpu.reg 11#5 = _ from trusted, ← plain, offset, gate.packet, count]
    rw [BitVec.add_comm (s.mem.read64 (s.reg 12#5 + 8#64)) (s.reg 12#5)]
  refine ⟨src, ?_⟩
  intro i
  rw [src, show s.mem.read64 (s.reg 12#5 + 8#64) = _ from entry.packetEncoding.offset, ← count]
  have aadWidth : g.reg 21#5 = BitVec.ofNat 64 header.associated.size := by
    apply BitVec.eq_of_toNat_eq
    rw [gate.aadSize, BitVec.toNat_ofNat]
    obtain ⟨_, _, decoded⟩ := entry.matched
    have := decoded.associated_bounds.2.1
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [aadWidth]
  exact sealed_suffix_byte encoded entry.matched i

#print axioms copy_source_encoding
end Discv5.MessageDecrypt.RISCV64
