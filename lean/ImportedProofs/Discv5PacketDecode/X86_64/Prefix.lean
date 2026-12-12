import ImportedProofs.Discv5PacketDecode.X86_64.Linear

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (Event DataByte byteView byteView_read64)

attribute [local irreducible] Mem.readSize Mem.writeSize

private def prologuePath : List (Nat × Instr) :=
  [ (0, save .rbx 1), (1, save .rbp 1), (2, save .r12 2), (4, save .r13 2), (6, save .r14 2),
    (8, save .r15 2), (10, reserve), (17, move .rbx .rdi), (20, move .rbp .rsi),
    (23, move .r12 .rdx), (26, loadWord .r14 .rbx 16 4) ]

private theorem push_slot (initial : Cpu) (delta offset : Nat) (eq : delta + offset = 2544) :
    initial.regs.get .rsp - BitVec.ofNat 64 delta =
      (stackRegion initial).base + BitVec.ofNat 64 offset := by
  change initial.regs.get .rsp - BitVec.ofNat 64 delta =
    initial.regs.get .rsp - BitVec.ofNat 64 2544 + BitVec.ofNat 64 offset
  rw [← eq, BitVec.ofNat_add]
  bv_omega

private theorem ReadyStep.push {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {offset len used : Nat} (reg : GPR) (pc : before.rip = p.wrapper + BitVec.ofNat 64 offset)
    (place : offset ∈ offsets) (notCall : offset ∉ calls) (fit : offset + len ≤ extent)
    (decoded : decode archiveTemplate offset = some (save reg len)) (live : before.ms = none)
    (sp : before.regs.get .rsp = initial.regs.get .rsp - BitVec.ofNat 64 used)
    (room : used + 8 ≤ 2544) :
    ReadyStep p initial packet.size offset (save reg len) before := by
  refine ⟨pc, place, notCall, fit, decoded, live, one_write rfl ?_⟩
  intro x hit
  have pos : used + 8 + (2544 - (used + 8)) = 2544 := by omega
  change DataByte ⟨true, before.regs.get .rsp - 8#64, 8⟩ x at hit
  rw [sp, BitVec.sub_sub, ← BitVec.ofNat_add, push_slot initial _ _ pos] at hit
  exact entry.region_stack (by omega) hit

theorem ReadyStep.empty {p : Program} {initial before : Cpu} {size offset : Nat} {op : Instr}
    (pc : before.rip = p.wrapper + BitVec.ofNat 64 offset)
    (place : offset ∈ offsets) (notCall : offset ∉ calls) (fit : offset + op.len ≤ extent)
    (decoded : decode archiveTemplate offset = some op) (live : before.ms = none)
    (empty : localAccesses before op = some []) :
    ReadyStep p initial size offset op before :=
  ⟨pc, place, notCall, fit, decoded, live, no_data empty⟩

private theorem ReadyStep.packetLength {p : Program} {a : Authority} {initial before : Cpu}
    {packet : ByteList} {node : EthLibPacket.Networking.Discv5.NodeId}
    (entry : Entry p a initial packet node)
    (pc : before.rip = p.wrapper + 26#64) (live : before.ms = none)
    (pointer : before.regs.get .rbx = initial.regs.get .rdi) :
    ReadyStep p initial packet.size 26 (loadWord .r14 .rbx 16 4) before := by
  have observed : localAccesses before (loadWord .r14 .rbx 16 4) =
      some [⟨false, before.regs.get .rbx + 16#64, 8⟩] := by
    simp [localAccesses, loadWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes]
  refine ⟨pc, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, live,
    one_read observed ?_⟩
  intro x hit
  rw [pointer] at hit
  have header : 16 + 8 ≤ packet.size := by have := entry.packetLayout.1; have := entry.packetLayout.2.2.1; omega
  exact entry.region_packet (offset := 16) (width := 8) header hit

set_option maxRecDepth 14000 in
set_option maxHeartbeats 9000000 in
private theorem Entry.prologue_ready {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node) :
    ReadyPath p initial packet.size prologuePath initial := by
  have live := entry.live
  have pc := entry.pc
  simp only [prologuePath, ReadyPath]
  repeat' apply And.intro
  · apply ReadyStep.push (entry := entry) (used := 0) <;>
      first | decide +kernel | rfl | exact live | simp [pc]
  · apply ReadyStep.push (entry := entry) (used := 8) <;>
      first | decide +kernel | simp [step_save, live, pc]
  · apply ReadyStep.push (entry := entry) (used := 16) <;>
      first | decide +kernel | simp [step_save, live, pc, BitVec.add_assoc, BitVec.sub_sub, Regs.get_set_ne]
  · apply ReadyStep.push (entry := entry) (used := 24) <;>
      first | decide +kernel | simp [step_save, live, pc, BitVec.add_assoc, BitVec.sub_sub, Regs.get_set_ne]
  · apply ReadyStep.push (entry := entry) (used := 32) <;>
      first | decide +kernel | simp [step_save, live, pc, BitVec.add_assoc, BitVec.sub_sub, Regs.get_set_ne]
  · apply ReadyStep.push (entry := entry) (used := 40) <;>
      first | decide +kernel | simp [step_save, live, pc, BitVec.add_assoc, BitVec.sub_sub, Regs.get_set_ne]
  · apply ReadyStep.empty <;>
      first | decide +kernel | rfl |
      simp [step_save, live, pc, BitVec.add_assoc, BitVec.sub_sub, Regs.get_set_ne]
  · apply ReadyStep.empty <;>
      first | decide +kernel | rfl |
      simp [step_save, step_reserve, live, pc, BitVec.add_assoc, BitVec.sub_sub, Regs.get_set_ne]
  · apply ReadyStep.empty <;>
      first | decide +kernel | rfl |
      simp [step_save, step_reserve, step_move, live, pc, BitVec.add_assoc, BitVec.sub_sub, Regs.get_set_ne]
  · apply ReadyStep.empty <;>
      first | decide +kernel | rfl |
      simp [step_save, step_reserve, step_move, live, pc, BitVec.add_assoc, BitVec.sub_sub, Regs.get_set_ne]
  · apply ReadyStep.packetLength entry <;>
      simp [step_save, step_reserve, step_move, live, pc, BitVec.add_assoc, BitVec.sub_sub, Regs.get_set_ne]
  · exact True.intro

theorem Entry.prologue_runs {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node) :
    ∃ trace, Linear p a prologue initial trace (runLinear prologue initial) := by
  exact entry.execute_path entry.images entry.prologue_ready

theorem Entry.prologue_length {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node) :
    (runLinear prologue initial).regs.r14.toNat = packet.bytes.size := by
  have saved := entry.saved_packet
  have status := prologue_state initial entry.live
  have word : (runLinear prologue initial).regs.r14 = BitVec.ofNat 64 packet.bytes.size :=
    status.2.2.2.2.2.2.2.2.trans (by simpa only [← byteView_read64] using saved.count)
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have span := entry.packetPlaced
  change initial.regs.rdi.toNat + packet.size ≤ 2^64 at span
  have header := entry.packetLayout.1
  have room := entry.packetLayout.2.2.2
  omega

end Discv5.PacketDecode.X86_64
