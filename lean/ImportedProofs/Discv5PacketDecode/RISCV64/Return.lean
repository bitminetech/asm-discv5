import ImportedProofs.Discv5PacketDecode.RISCV64.Finish
import ImportedProofs.Discv5ReseedRISCV64.ABI

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64

set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

theorem saved_words (initial : CPU) (memory : Memory)
    (same : ∀ p, (savedBuffer initial).Contains p →
      memory.cells p = (saveMemory initial).cells p)
    (valid : (savedBuffer initial).Valid) :
    ∀ i, i < 13 → memory.read64 (frameBase initial + BitVec.ofNat 64 (8 * i)) =
      savedWord initial i := by
  intro i present
  let address := frameBase initial + BitVec.ofNat 64 (8 * i)
  have loaded : (saveMemory initial).read64 address = savedWord initial i :=
    Crypto.HMACSHA256.ARM64.writeWords_word initial.mem (frameBase initial) (savedWord initial)
      13 i present (by decide)
  refine (Crypto.HMACSHA256.ARM64.read64_eq_of_cells (m := memory) (n := saveMemory initial)
    address ?_).trans loaded
  intro k
  change memory.cells (frameBase initial + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val) =
    (saveMemory initial).cells (frameBase initial + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val)
  have fit : 8 * i + k.val < (savedBuffer initial).bytes := by
    change 8 * i + k.val < 104
    have inside := k.isLt
    omega
  apply same
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← saved_base]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ fit

private theorem return_at (s : CPU) :
    let out := (⟨.ret, 2⟩ : Instruction).step s
    out.pc = s.reg 1 &&& ~~~(1 : Addr) ∧ out.regs = s.regs ∧ out.mem = s.mem :=
  ⟨rfl,rfl,rfl⟩

private theorem return_abi (mid initial : CPU) (status : BitVec 64) (mem : Memory)
    (shape : mid.reg 2 = initial.reg 2 ∧ mid.reg 10 = status ∧
      (∀ r ∈ saveRegisters, mid.reg r = initial.reg r) ∧ mid.mem = mem)
    (even : (initial.reg 1).toNat % 2 = 0) :
    let out := (⟨.ret, 2⟩ : Instruction).step mid
    out.pc = initial.reg 1 ∧ out.reg 2 = initial.reg 2 ∧ out.reg 10 = status ∧
    (∀ r ∈ saveRegisters, out.reg r = initial.reg r) ∧ out.mem = mem := by
  obtain ⟨sp, result, restored, memory⟩ := shape
  obtain ⟨pc, regsSame, memSame⟩ := return_at mid
  have same (r : Reg) :
      ((⟨.ret, 2⟩ : Instruction).step mid).reg r = mid.reg r :=
    congrArg (fun registerFile => ({mid with regs := registerFile} : CPU).reg r) regsSame
  have link : mid.reg 1 = initial.reg 1 := restored 1 (by decide)
  refine ⟨pc.trans ?_, (same 2).trans sp, (same 10).trans result,
    fun r member => (same r).trans (restored r member), memSame.trans memory⟩
  rw [link]
  exact Discv5.Reseed.RISCV64.return_alignment _ even

theorem restored_return (s initial : CPU)
    (frame : s.reg 2 = frameBase initial)
    (cells : ∀ i, i < 13 → s.mem.read64 (frameBase initial + BitVec.ofNat 64 (8 * i)) =
      savedWord initial i)
    (even : (initial.reg 1).toNat % 2 = 0) :
    let out := (⟨.ret, 2⟩ : Instruction).step (restoreFrame s)
    out.pc = initial.reg 1 ∧ out.reg 2 = initial.reg 2 ∧ out.reg 10 = s.reg 10 ∧
    (∀ r ∈ saveRegisters, out.reg r = initial.reg r) ∧ out.mem = s.mem :=
  return_abi (restoreFrame s) initial (s.reg 10) s.mem (restore_shape s initial frame cells) even

theorem restore_permitted {linked : LinkedImage} {initial s : CPU} {packet : Crypto.Reference.ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry linked initial packet node)
    (frame : s.reg 2 = frameBase initial)
    (readable : ∀ p, (savedBuffer initial).Contains p → s.mem.canRead p 1 = true) :
    ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace (restoreSites.filterMap projectedInstruction) s,
      a.permitted s.mem = true := by
  let locations := (List.range 13).map (fun i => (saveRegisters[i]!, 8 * i))
  have code : restoreInstructions = locations.map Discv5.Reseed.RISCV64.restoreInstruction ++
      [⟨.addi 2 2 1152, 4⟩] := by decide +kernel
  have apart : ∀ pair ∈ locations, pair.1 ≠ (2 : Reg) := by decide +kernel
  rw [restore_instructions, code, Discv5.Reseed.RISCV64.dataTrace_append,
    Discv5.Reseed.RISCV64.stack_restore_trace _ _ apart]
  change ∀ a ∈ locations.map (fun slot => Access.read (s.reg 2 + BitVec.ofNat 64 slot.2) .double) ++ [],
    a.permitted s.mem = true
  intro action present
  rw [List.append_nil] at present
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
  obtain ⟨i, bound, place⟩ := List.mem_map.mp member
  have presentI := List.mem_range.mp bound
  rw [← place]
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq, frame]
  refine ⟨?_, ?_⟩
  · have aligned := frame_aligned entry
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [← saved_base]
    exact Crypto.ARM64.Imported.caller_region_read s.mem (savedBuffer initial)
      (savedValid entry) readable (8 * i) 8 (by change 8 * i + 8 ≤ 104; omega)

end Discv5.PacketDecode.RISCV64
