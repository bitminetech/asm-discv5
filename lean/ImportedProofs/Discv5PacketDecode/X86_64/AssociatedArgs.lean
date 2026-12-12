import ImportedProofs.Discv5PacketDecode.X86_64.EnvelopeStage

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

def setAssociatedIv : List Instr :=
  [pointer .rcx .rax 39 4, pointer .rdx .r12 528 8, putWord .rdx 16 (.reg .rcx) 4,
   putWord .rdx 0 (.imm 536) 7, putWord .rdx 8 (.imm 24) 8,
   pointer .rdi .r12 552 8, pointer .rsi .r12 0 4, setCount .rdx 16]

def associatedWords (s : Cpu) : Mem :=
  let a := s.regs.get .r12
  let n := s.regs.get .rax + 39#64
  putAt (putAt (putAt s.mem a 544 n) a 528 536) a 536 24

set_option maxRecDepth 12000 in
theorem associated_iv_state (s : Cpu) (live : s.ms = none) :
    let out := runLinear setAssociatedIv s
    out.rip = s.rip + 48#64 ∧ out.ms = none ∧ out.mem = associatedWords s ∧
    out.regs.get .rdi = s.regs.get .r12 + 552#64 ∧ out.regs.get .rsi = s.regs.get .r12 ∧
    out.regs.get .rdx = 16#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r12 = s.regs.get .r12 ∧
    out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .r15 = s.regs.get .r15 := by
  have count : Value.trunc .d 16#64 = 16#64 := by decide
  simp [setAssociatedIv, runLinear, step_pointer, step_putRegister, step_putImmediate, count_loaded,
    live, count, associatedWords, putAt, Regs.get_set_ne, BitVec.add_assoc]

private def associatedIvPath : List (Nat × Instr) :=
  [360, 364, 372, 376, 383, 391, 399, 403].zip setAssociatedIv

set_option maxRecDepth 16000 in
private theorem Entry.associated_iv_path {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : ClearPrefix p initial s packet node iv) (pc : s.rip = p.wrapper + 360#64) :
    ReadyPath p initial packet.size associatedIvPath s := by
  have live := ready.live
  let rcx := step (pointer .rcx .rax 39 4) s
  let rdx := step (pointer .rdx .r12 528 8) rcx
  let count := step (putWord .rdx 16 (.reg .rcx) 4) rdx
  let capacity := step (putWord .rdx 0 (.imm 536) 7) count
  let offset := step (putWord .rdx 8 (.imm 24) 8) capacity
  have pcRcx : rcx.rip = p.wrapper + 364#64 := by simp [rcx, step_pointer s live, pc, BitVec.add_assoc]
  have liveRcx : rcx.ms = none := by simp [rcx, step_pointer s live, live]
  have pcRdx : rdx.rip = p.wrapper + 372#64 := by simp [rdx, step_pointer rcx liveRcx, pcRcx, BitVec.add_assoc]
  have liveRdx : rdx.ms = none := by simp [rdx, step_pointer rcx liveRcx, liveRcx]
  have pcCount : count.rip = p.wrapper + 376#64 := by
    simp [count, step_putRegister rdx liveRdx, pcRdx, BitVec.add_assoc]
  have liveCount : count.ms = none := by simp [count, step_putRegister rdx liveRdx, liveRdx]
  have pcCapacity : capacity.rip = p.wrapper + 383#64 := by
    simp [capacity, step_putImmediate count liveCount, pcCount, BitVec.add_assoc]
  have liveCapacity : capacity.ms = none := by simp [capacity, step_putImmediate count liveCount, liveCount]
  have pcOffset : offset.rip = p.wrapper + 391#64 := by
    simp [offset, step_putImmediate capacity liveCapacity, pcCapacity, BitVec.add_assoc]
  have liveOffset : offset.ms = none := by simp [offset, step_putImmediate capacity liveCapacity, liveCapacity]
  have dst : rdx.regs.get .rdx = initial.regs.rdx + 528#64 := by
    simp [rdx, step_pointer rcx liveRcx, rcx, step_pointer s live, Regs.get_set_ne, ready.header]
    rfl
  have dstCount : count.regs.get .rdx = initial.regs.rdx + 528#64 := by
    simp [count, step_putRegister rdx liveRdx, dst]
  have dstCapacity : capacity.regs.get .rdx = initial.regs.rdx + 528#64 := by
    simp [capacity, step_putImmediate count liveCount, dstCount]
  simp only [associatedIvPath, setAssociatedIv, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
  refine ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
    .empty pcRcx (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) liveRcx rfl,
    .put_word pcRdx (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) liveRdx rfl ?_,
    .put_word pcCount (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) liveCount rfl ?_,
    .put_word pcCapacity (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) liveCapacity rfl ?_,
    .empty pcOffset (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) liveOffset rfl, ?_, ?_, trivial⟩
  · intro x hit
    change DataByte ⟨true, rdx.regs.get .rdx + 16#64, 8⟩ x at hit
    rw [dst, BitVec.add_assoc] at hit
    exact entry.region_header (offset := 544) (by decide) hit
  · intro x hit
    change DataByte ⟨true, count.regs.get .rdx + 0#64, 8⟩ x at hit
    rw [dstCount, BitVec.add_zero] at hit
    exact entry.region_header (offset := 528) (by decide) hit
  · intro x hit
    change DataByte ⟨true, capacity.regs.get .rdx + 8#64, 8⟩ x at hit
    rw [dstCapacity, BitVec.add_assoc] at hit
    exact entry.region_header (offset := 536) (by decide) hit
  · change ReadyStep p initial packet.size 399 _ (step (pointer .rdi .r12 552 8) offset)
    apply ReadyStep.empty <;> first | decide +kernel | rfl |
      simp [step_pointer, liveOffset, pcOffset, BitVec.add_assoc]
  · change ReadyStep p initial packet.size 403 _
      (step (pointer .rsi .r12 0 4) (step (pointer .rdi .r12 552 8) offset))
    apply ReadyStep.empty <;> first | decide +kernel | rfl |
      simp [step_pointer, liveOffset, pcOffset, BitVec.add_assoc]

theorem Entry.associated_iv_replay {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : ClearPrefix p initial s packet node iv) (pc : s.rip = p.wrapper + 360#64) :
    ∃ trace : List Event, Replay p.wrapper p.calls a s trace (runLinear setAssociatedIv s) := by
  obtain ⟨trace, ran⟩ := entry.execute_path ready.images (entry.associated_iv_path ready pc)
  exact ⟨trace, ran.replay⟩

end Discv5.PacketDecode.X86_64
