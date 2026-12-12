import ImportedProofs.Discv5PacketDecode.X86_64.Linear

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def spillRegion (s : Cpu) : Region := regionSlice (stackRegion s) 2496 48

theorem Entry.spill_in_stack {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {x : Val} (held : (spillRegion initial).Contains x) : (stackRegion initial).Contains x :=
  regionSlice_inside _ 2496 48 entry.stack_valid (by change 2544 ≤ 2544; decide) x held

theorem Entry.spill_protected {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {x : Val} (held : (spillRegion initial).Contains x) : (p.scope initial packet.size).protected x :=
  .inr (.inr (entry.spill_in_stack held))

theorem Entry.spill_disjoint_prefix {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {off width : Nat} (before : off + width ≤ 2496) {x : Val} (held : (spillRegion initial).Contains x) :
    ¬(regionSlice (stackRegion initial) off width).Contains x :=
  fun hit => regionSlices_disjoint _ off width 2496 48 entry.stack_valid before
    (by change 2544 ≤ 2544; decide) x ⟨hit, held⟩

theorem Entry.spill_disjoint_slot {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {x : Val} (held : (spillRegion initial).Contains x) : ¬(childSlot initial).Contains x :=
  entry.spill_disjoint_prefix (off := 1424) (width := 8) (by decide) held

theorem Entry.spill_disjoint_header {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {x : Val} (held : (spillRegion initial).Contains x) : ¬(headerRegion initial).Contains x :=
  fun h => entry.stackHeader x ⟨entry.spill_in_stack held, h⟩

theorem Entry.spill_return_read {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {m : Mem} (saved : ∀ x, (spillRegion initial).Contains x → m.read x = (savedMemory initial).read x)
    (link : ∀ x, (returnRegion initial).Contains x → m.read x = initial.mem.read x) :
    Spills initial m := by
  let r := stackRegion initial
  have bytes : r.bytes = 2544 := rfl
  have stored (off : Nat) (distance : Val) (eq : -2544#64 + BitVec.ofNat 64 off = -distance) :
      r.base + BitVec.ofNat 64 off = initial.regs.get .rsp - distance := by
    change initial.regs.get .rsp - 2544#64 + BitVec.ofNat 64 off = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, eq, ← BitVec.sub_eq_add_neg]
  let push := fun (mem : Mem) (off : Nat) (value : Val) => mem.writeSize .q (r.base + BitVec.ofNat 64 off) value
  let m1 := push initial.mem 2536 initial.regs.rbx
  let m2 := push m1 2528 initial.regs.rbp
  let m3 := push m2 2520 initial.regs.r12
  let m4 := push m3 2512 initial.regs.r13
  let m5 := push m4 2504 initial.regs.r14
  let m6 := push m5 2496 initial.regs.r15
  have mem : savedMemory initial = m6 := by
    simp only [savedMemory, m1, m2, m3, m4, m5, m6, push,
      stored 2536 (8#64) (by decide), stored 2528 (16#64) (by decide),
      stored 2520 (24#64) (by decide), stored 2512 (32#64) (by decide),
      stored 2504 (40#64) (by decide), stored 2496 (48#64) (by decide)]
    rfl
  have read (off : Nat) (lo : 2496 ≤ off) (hi : off + 8 ≤ 2544) :
      m.readSize .q (r.base + BitVec.ofNat 64 off) = m6.readSize .q (r.base + BitVec.ofNat 64 off) := by
    apply read_word_congr
    intro i ibound
    rw [← mem]
    apply saved
    have shifted : r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
        (spillRegion initial).base + BitVec.ofNat 64 (off + i - 2496) := by
      change r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
        r.base + 2496#64 + BitVec.ofNat 64 (off + i - 2496)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [show 2496 + (off + i - 2496) = off + i by omega]
    rw [shifted]
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ entry.stack_valid (by change 2544 ≤ 2544; decide))
      _ (by change off + i - 2496 < 48; omega)
  have distinct (m : Mem) (i j : Nat) (v : Val) (fits : i + 8 ≤ 2544) (written : j + 8 ≤ 2544)
      (apart : i + 8 ≤ j ∨ j + 8 ≤ i) :
      (push m j v).readSize .q (r.base + BitVec.ofNat 64 i) = m.readSize .q (r.base + BitVec.ofNat 64 i) :=
    read_word_distinct m r.base v i j fits written apart
  constructor
  · rw [← stored 2536 (8#64) (by decide), read 2536 (by decide) (by decide)]
    change (push m5 2496 initial.regs.r15).readSize .q (r.base + BitVec.ofNat 64 2536) = _
    rw [distinct m5 2536 2496 initial.regs.r15 (by decide) (by decide) (.inr (by decide))]
    change (push m4 2504 initial.regs.r14).readSize .q (r.base + BitVec.ofNat 64 2536) = _
    rw [distinct m4 2536 2504 initial.regs.r14 (by decide) (by decide) (.inr (by decide))]
    change (push m3 2512 initial.regs.r13).readSize .q (r.base + BitVec.ofNat 64 2536) = _
    rw [distinct m3 2536 2512 initial.regs.r13 (by decide) (by decide) (.inr (by decide))]
    change (push m2 2520 initial.regs.r12).readSize .q (r.base + BitVec.ofNat 64 2536) = _
    rw [distinct m2 2536 2520 initial.regs.r12 (by decide) (by decide) (.inr (by decide))]
    change (push m1 2528 initial.regs.rbp).readSize .q (r.base + BitVec.ofNat 64 2536) = _
    rw [distinct m1 2536 2528 initial.regs.rbp (by decide) (by decide) (.inr (by decide))]
    exact Crypto.X86_64.read64_write64 _ _ _
  · rw [← stored 2528 (16#64) (by decide), read 2528 (by decide) (by decide)]
    change (push m5 2496 initial.regs.r15).readSize .q (r.base + BitVec.ofNat 64 2528) = _
    rw [distinct m5 2528 2496 initial.regs.r15 (by decide) (by decide) (.inr (by decide))]
    change (push m4 2504 initial.regs.r14).readSize .q (r.base + BitVec.ofNat 64 2528) = _
    rw [distinct m4 2528 2504 initial.regs.r14 (by decide) (by decide) (.inr (by decide))]
    change (push m3 2512 initial.regs.r13).readSize .q (r.base + BitVec.ofNat 64 2528) = _
    rw [distinct m3 2528 2512 initial.regs.r13 (by decide) (by decide) (.inr (by decide))]
    change (push m2 2520 initial.regs.r12).readSize .q (r.base + BitVec.ofNat 64 2528) = _
    rw [distinct m2 2528 2520 initial.regs.r12 (by decide) (by decide) (.inr (by decide))]
    exact Crypto.X86_64.read64_write64 _ _ _
  · rw [← stored 2520 (24#64) (by decide), read 2520 (by decide) (by decide)]
    change (push m5 2496 initial.regs.r15).readSize .q (r.base + BitVec.ofNat 64 2520) = _
    rw [distinct m5 2520 2496 initial.regs.r15 (by decide) (by decide) (.inr (by decide))]
    change (push m4 2504 initial.regs.r14).readSize .q (r.base + BitVec.ofNat 64 2520) = _
    rw [distinct m4 2520 2504 initial.regs.r14 (by decide) (by decide) (.inr (by decide))]
    change (push m3 2512 initial.regs.r13).readSize .q (r.base + BitVec.ofNat 64 2520) = _
    rw [distinct m3 2520 2512 initial.regs.r13 (by decide) (by decide) (.inr (by decide))]
    exact Crypto.X86_64.read64_write64 _ _ _
  · rw [← stored 2512 (32#64) (by decide), read 2512 (by decide) (by decide)]
    change (push m5 2496 initial.regs.r15).readSize .q (r.base + BitVec.ofNat 64 2512) = _
    rw [distinct m5 2512 2496 initial.regs.r15 (by decide) (by decide) (.inr (by decide))]
    change (push m4 2504 initial.regs.r14).readSize .q (r.base + BitVec.ofNat 64 2512) = _
    rw [distinct m4 2512 2504 initial.regs.r14 (by decide) (by decide) (.inr (by decide))]
    exact Crypto.X86_64.read64_write64 _ _ _
  · rw [← stored 2504 (40#64) (by decide), read 2504 (by decide) (by decide)]
    change (push m5 2496 initial.regs.r15).readSize .q (r.base + BitVec.ofNat 64 2504) = _
    rw [distinct m5 2504 2496 initial.regs.r15 (by decide) (by decide) (.inr (by decide))]
    exact Crypto.X86_64.read64_write64 _ _ _
  · rw [← stored 2496 (48#64) (by decide), read 2496 (by decide) (by decide)]
    exact Crypto.X86_64.read64_write64 _ _ _
  · apply read_word_congr
    intro i hi
    exact link _ (caller_region_contains_offset (returnRegion initial) entry.stackHigh i hi)

end Discv5.PacketDecode.X86_64
