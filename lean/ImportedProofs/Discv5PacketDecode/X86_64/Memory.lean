import ImportedProofs.Discv5PacketDecode.X86_64.Loans
import ImportedProofs.Discv5PacketDecode.X86_64.Return

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset read8_write64_outside_ne)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64 read64_write64)

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem region_word_agrees {before after : Mem} {r : Region} (valid : r.Valid)
    (same : ∀ x, r.Contains x → after.read x = before.read x) (offset : Nat) (fit : offset + 8 ≤ r.bytes) :
    after.readSize .q (r.base + BitVec.ofNat 64 offset) =
      before.readSize .q (r.base + BitVec.ofNat 64 offset) := by
  have aligned : ∀ j < 8, after.read (r.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) =
      before.read (r.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) := by
    intro j inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (caller_region_contains_offset r valid _ (by omega))
  simpa only [Mem.readSize, Size.bytes] using Mem.readN_congr _ _ _ _ aligned

theorem bytes_agree {before after : Mem} {r : Region} (valid : r.Valid)
    (same : ∀ x, r.Contains x → after.read x = before.read x)
    (offset : Nat) {bytes : List UInt8} (fit : offset + bytes.length ≤ r.bytes)
    (loaded : Bytes before (r.base + BitVec.ofNat 64 offset) bytes) :
    Bytes after (r.base + BitVec.ofNat 64 offset) bytes := by
  intro i hi
  apply Eq.trans _ (loaded i hi)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset r valid _ (by omega))

theorem encoded_agree {before after : Mem} {r : Region} (valid : r.Valid)
    (same : ∀ x, r.Contains x → after.read x = before.read x)
    (offset : Nat) {value : ByteList} (wellFormed : value.WellFormed)
    (fit : offset + value.size ≤ r.bytes)
    (loaded : EncodedByteList (byteView before) (r.base + BitVec.ofNat 64 offset) value) :
    EncodedByteList (byteView after) (r.base + BitVec.ofNat 64 offset) value := by
  let part := regionSlice r offset value.size
  apply loaded.preserved wellFormed (Nat.le_refl _) (extent := value.size)
  · exact regionSlice_valid r offset value.size valid fit
  · intro p inside
    change some (none, after.read p) = some (none, before.read p)
    rw [same p (regionSlice_inside r offset value.size valid fit p inside)]

theorem write_word_outside {m : Mem} {r : Region} (valid : r.Valid)
    (offset : Nat) (fit : offset + 8 ≤ r.bytes) (value x : Val) (outside : ¬r.Contains x) :
    (m.writeSize .q (r.base + BitVec.ofNat 64 offset) value).read x = m.read x := by
  rw [← byteView_read, byteView_write64]
  apply read8_write64_outside_ne
  intro i hit
  apply outside
  rw [hit, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ (by have := i.isLt; omega)

theorem saved_memory_frame {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node) (x : Val)
    (outside : ¬(stackRegion initial).Contains x) :
    (savedMemory initial).read x = initial.mem.read x := by
  have saved (i : Nat) (hi : i + 8 ≤ 2544) (v : Val) (m : Mem) :
      (m.writeSize .q ((stackRegion initial).base + BitVec.ofNat 64 i) v).read x = m.read x :=
    write_word_outside entry.stack_valid i hi v x outside
  have slot (delta offset : Nat) (eq : delta + offset = 2544) :
      initial.regs.get .rsp - BitVec.ofNat 64 delta =
        (stackRegion initial).base + BitVec.ofNat 64 offset := by
    change initial.regs.get .rsp - BitVec.ofNat 64 delta =
      initial.regs.get .rsp - BitVec.ofNat 64 2544 + BitVec.ofNat 64 offset
    rw [← eq, BitVec.ofNat_add]
    bv_omega
  dsimp only [savedMemory]
  rw [show (8#64) = BitVec.ofNat 64 8 from rfl, slot 8 2536 (by decide),
    show (16#64) = BitVec.ofNat 64 16 from rfl, slot 16 2528 (by decide),
    show (24#64) = BitVec.ofNat 64 24 from rfl, slot 24 2520 (by decide),
    show (32#64) = BitVec.ofNat 64 32 from rfl, slot 32 2512 (by decide),
    show (40#64) = BitVec.ofNat 64 40 from rfl, slot 40 2504 (by decide),
    show (48#64) = BitVec.ofNat 64 48 from rfl, slot 48 2496 (by decide),
    saved 2496 (by decide), saved 2504 (by decide), saved 2512 (by decide),
    saved 2520 (by decide), saved 2528 (by decide), saved 2536 (by decide)]

theorem Entry.saved_images {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node) :
    Images p {initial with mem := savedMemory initial} :=
  entry.images_frame entry.images (fun x held => saved_memory_frame entry x
    (fun inside => entry.apart x held (.inr inside)))

theorem Entry.saved_packet {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node) :
    EncodedByteList (byteView (savedMemory initial)) initial.regs.rdi packet := by
  have encoded := encoded_agree entry.packetPlaced
    (fun x inside => saved_memory_frame entry x (fun stack => entry.apart x (.inl inside) (.inr stack)))
    0 entry.packetLayout (by simp [packetRegion])
    (by simpa [packetRegion] using entry.packetBytes)
  simpa [packetRegion] using encoded

theorem read_word_congr (before after : Mem) (address : Val)
    (same : ∀ i < 8, after.read (address + BitVec.ofNat 64 i) =
      before.read (address + BitVec.ofNat 64 i)) :
    after.readSize .q address = before.readSize .q address := by
  simpa only [Mem.readSize, Size.bytes] using Mem.readN_congr after before address 8 same

theorem read_word_distinct (m : Mem) (base value : Val) (rd wr : Nat)
    (rdFits : rd + 8 ≤ 2544) (wrFits : wr + 8 ≤ 2544)
    (apart : rd + 8 ≤ wr ∨ wr + 8 ≤ rd) :
    (m.writeSize .q (base + BitVec.ofNat 64 wr) value).readSize .q (base + BitVec.ofNat 64 rd) =
      m.readSize .q (base + BitVec.ofNat 64 rd) := by
  apply read_word_congr
  intro i hi
  rw [← byteView_read, byteView_write64]
  apply read8_write64_outside_ne
  intro j hit
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at hit
  have offset := congrArg (fun x : Val => (x - base).toNat) hit
  simp only [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rd + i < 2^64),
    Nat.mod_eq_of_lt (by have := j.isLt; omega : wr + j.val < 2^64)] at offset
  have jFits := j.isLt
  omega

end Discv5.PacketDecode.X86_64
