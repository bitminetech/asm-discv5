import ImportedProofs.Discv5PacketDecode.X86_64.IV
import ImportedProofs.Discv5PacketDecode.X86_64.CtrCall

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.X86_64 (DataByte)

private def countPath : List (Nat × Instr) :=
  [77, 81, 86, 89].zip maskCount

private theorem Entry.count_path {p : Program} {a : Authority} {initial current : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (pc : current.rip = p.wrapper + 77#64) (live : current.ms = none) (images : Images p current) :
    ∃ trace, Linear p a maskCount current trace (runLinear maskCount current) := by
  let u := step ⟨.lea .q .rcx (adr .r14 0xfffffffffffffff0#64), 4⟩ current
  let v := step ⟨.mov .d (.reg .rax) (.imm 496), 5⟩ u
  let w := step ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩ v
  have uLive : u.ms = none := by dsimp only [u]; rw [exec_lea _ live]; exact live
  have vLive : v.ms = none := by dsimp only [v]; rw [exec_mov _ uLive]; exact uLive
  have wLive : w.ms = none := by dsimp only [w]; rw [exec_cmp _ vLive]; exact vLive
  have us : u.rip = p.wrapper + 81#64 := by dsimp only [u]; rw [exec_lea _ live, pc]; simp [BitVec.add_assoc]
  have vs : v.rip = p.wrapper + 86#64 := by dsimp only [v]; rw [exec_mov _ uLive]; simp [us, BitVec.add_assoc]
  have ws : w.rip = p.wrapper + 89#64 := by dsimp only [w]; rw [exec_cmp _ vLive]; simp [vs, BitVec.add_assoc]
  apply entry.execute_path (path := countPath) images
  simp only [countPath, maskCount, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
  exact ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) live rfl,
    .empty us (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) uLive rfl,
    .empty vs (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) vLive rfl,
    .empty ws (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) wLive rfl, True.intro⟩

private def listsPath : List (Nat × Instr) :=
  [93, 98, 106, 115, 127, 139, 151, 156, 160].zip setMaskLists

set_option maxRecDepth 14000 in
private theorem Entry.lists_path {p : Program} {a : Authority} {initial current : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (pc : current.rip = p.wrapper + 93#64) (live : current.ms = none) (images : Images p current)
    (sp : current.regs.get .rsp = privateStack initial) :
    ∃ trace, Linear p a setMaskLists current trace (runLinear setMaskLists current) := by
  have stackWrite (off : Nat) (fit : off + 8 ≤ 1112) (x : Val)
      (hit : DataByte ⟨true, current.regs.get .rsp + BitVec.ofNat 64 off, 8⟩ x) :
      (p.scope initial packet.size).exclusive x := by
    rw [sp, privateStack_base] at hit
    exact entry.region_stack (by omega) hit
  apply entry.execute_path (path := listsPath) images
  simp only [listsPath, setMaskLists, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
  repeat' apply And.intro
  · exact .put_word pc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) live rfl (stackWrite 16 (by decide))
  · apply ReadyStep.put_word <;>
      first | decide +kernel | rfl | simp [step_putRegister, live, pc, BitVec.add_assoc]
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using stackWrite 0 (by decide)
  · apply ReadyStep.put_word <;>
      first | decide +kernel | rfl | simp [step_putRegister, step_putImmediate, live, pc, BitVec.add_assoc]
    exact stackWrite 8 (by decide)
  · apply ReadyStep.put_word <;>
      first | decide +kernel | rfl | simp [step_putRegister, step_putImmediate, live, pc, BitVec.add_assoc]
    exact stackWrite 536 (by decide)
  · apply ReadyStep.put_word <;>
      first | decide +kernel | rfl | simp [step_putRegister, step_putImmediate, live, pc, BitVec.add_assoc]
    exact stackWrite 520 (by decide)
  · apply ReadyStep.put_word <;>
      first | decide +kernel | rfl | simp [step_putRegister, step_putImmediate, live, pc, BitVec.add_assoc]
    exact stackWrite 528 (by decide)
  · apply ReadyStep.empty <;>
      first | decide +kernel | rfl | simp [step_putRegister, step_putImmediate, live, pc, BitVec.add_assoc]
  · apply ReadyStep.empty <;>
      first | decide +kernel | rfl |
      simp [step_putRegister, step_putImmediate, step_pointer, live, pc, BitVec.add_assoc]
  · apply ReadyStep.empty <;>
      first | decide +kernel | rfl |
      simp [step_putRegister, step_putImmediate, step_pointer, live, pc, BitVec.add_assoc]
  · exact True.intro

structure MaskPrepared (initial before : Cpu) (packet : ByteList) : Prop where
  live : before.ms = none
  sp : before.regs.get .rsp = privateStack initial
  key : before.regs.get .rbp = initial.regs.get .rsi
  header : before.regs.get .r12 = initial.regs.get .rdx
  dst : before.regs.get .rdi = privateStack initial + 24#64
  src : before.regs.get .rsi = packetData initial packet + 16#64
  count : before.regs.get .rdx = BitVec.ofNat 64 (maskInput packet.bytes).bytes.size
  direction : before.flags.df = false
  length : before.regs.r14 = BitVec.ofNat 64 packet.bytes.size

set_option maxRecDepth 12000 in
theorem Entry.mask_prefix {p : Program} {a : Authority} {initial current : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (start : IvStart initial current packet) (atIv : current.rip = p.wrapper + 53#64)
    (images : Images p current) (sized : WellSized packet) (direction : current.flags.df = false) :
    ∃ trace before, Replay p.wrapper p.calls a current trace before ∧
      Images p before ∧ before.rip = Callee.copyMasked.pc p ∧ MaskPrepared initial before packet ∧
      before.mem = maskDescriptors (runLinear maskCount (runLinear setIV current)) := by
  obtain ⟨ivTrace, ivRun⟩ := entry.iv_runs start atIv images sized
  let ivDone := runLinear setIV current
  obtain ⟨ivPC, ivLive, _, ivPtr, _, ivKey, ivHdr, ivLen, ivSp⟩ := iv_state current start.live
  have ivAt : ivDone.rip = p.wrapper + 77#64 := by rw [ivPC, atIv, BitVec.add_assoc]; rfl
  obtain ⟨countTrace, countRun⟩ := entry.count_path ivAt ivLive (entry.replay_images images ivRun.replay)
  let counted := runLinear maskCount ivDone
  have enough : 16 ≤ (ivDone.regs.get .r14).toNat := by
    rw [ivLen]
    change 16 ≤ current.regs.r14.toNat
    rw [start.length]
    have := sized.1
    omega
  obtain ⟨cp, cl, _, cr⟩ := mask_count_state ivDone ivLive enough
  have countAt : counted.rip = p.wrapper + 93#64 := by rw [cp, ivAt, BitVec.add_assoc]; rfl
  have csp : counted.regs.get .rsp = privateStack initial := by
    rw [cr]; exact ivSp.trans start.sp
  have prefixRun := ivRun.replay.append countRun.replay
  obtain ⟨listTrace, listRun⟩ := entry.lists_path countAt cl (entry.replay_images images prefixRun) csp
  have whole := prefixRun.append listRun.replay
  obtain ⟨rp, rl, _, rm, dst, src, selected, rh, rk, rs, rn⟩ := mask_copy_state counted cl
  have value : counted.regs.get .rcx = BitVec.ofNat 64 (maskInput packet.bytes).bytes.size := by
    rw [cr, Regs.get_set_same, ivLen, mask_input_count]
    change BitVec.ofNat 64 (min (current.regs.r14.toNat - 16) 496) = _
    rw [start.length, Nat.min_comm]
  refine ⟨_, _, whole, entry.replay_images images whole, ?_, ⟨rl, rs.trans csp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rm⟩
  · rw [rp, countAt, BitVec.add_assoc]; rfl
  · rw [rk, cr]; exact ivKey.trans start.key
  · rw [rh, cr]; exact ivHdr.trans start.header
  · rw [dst, csp]
  · rw [src, cr]
    simp [Regs.get_set_ne]
    exact ivPtr.trans start.payload
  · exact selected.trans value
  · exact (congrArg (·.2.2.2.2.2) whole.platform).trans direction
  · change (runLinear setMaskLists counted).regs.get .r14 = _
    rw [rn, cr]
    simp [Regs.get_set_ne]
    rw [ivLen, ← start.length]
    change current.regs.r14 = _
    simp

end Discv5.PacketDecode.X86_64
