import ImportedProofs.Discv5PacketDecode.X86_64.IV
import ImportedProofs.Discv5PacketDecode.X86_64.CtrCall
import ImportedProofs.Discv5PacketDecode.X86_64.SpillMemory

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

def countEvents (base : Val) : List Crypto.X86_64.Event :=
  countPath.map fun (off, op) => (base + BitVec.ofNat 64 off, op, [])

def maskListEvents (base stack : Val) : List Crypto.X86_64.Event :=
  let writes := [16#64, 0#64, 8#64, 536#64, 520#64, 528#64].map
    fun off => [⟨true, stack + off, 8⟩]
  (listsPath.zip (writes ++ [[], [], []])).map fun ((off, op), data) =>
    (base + BitVec.ofNat 64 off, op, data)

theorem mask_count_events {base : Val} {s : Cpu} (pc : s.rip = base + 77#64) (live : s.ms = none) :
    linearEvents maskCount s = countEvents base := by
  simp only [linearEvents, maskCount, exec_lea, exec_mov, exec_cmp, live]
  simp [countEvents, countPath, maskCount, pc, BitVec.add_assoc,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem mask_list_events {base stack : Val} {s : Cpu} (pc : s.rip = base + 93#64)
    (live : s.ms = none) (sp : s.regs.get .rsp = stack) :
    linearEvents setMaskLists s = maskListEvents base stack := by
  simp only [linearEvents, setMaskLists, step_putRegister, step_putImmediate, step_pointer, live]
  simp [maskListEvents, listsPath, setMaskLists, pc, BitVec.add_assoc, sp,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    putWord, pointer, move, adr, Ea.addr, Ea.offset, Size.bytes]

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
      before.mem = maskDescriptors (runLinear maskCount (runLinear setIV current)) ∧
      (∀ x, (spillRegion initial).Contains x → before.mem.read x = current.mem.read x) ∧
      trace = ivEvents p.wrapper initial packet ++ countEvents p.wrapper ++
        maskListEvents p.wrapper (privateStack initial) := by
  obtain ⟨ivTrace, ivRun⟩ := entry.iv_runs start atIv images sized
  let ivDone := runLinear setIV current
  obtain ⟨ivPC, ivLive, _, ivPtr, ivMem, ivKey, ivHdr, ivLen, ivSp⟩ := iv_state current start.live
  have ivAt : ivDone.rip = p.wrapper + 77#64 := by rw [ivPC, atIv, BitVec.add_assoc]; rfl
  obtain ⟨countTrace, countRun⟩ := entry.count_path ivAt ivLive (entry.replay_images images ivRun.replay)
  let counted := runLinear maskCount ivDone
  have enough : 16 ≤ (ivDone.regs.get .r14).toNat := by
    rw [ivLen]
    change 16 ≤ current.regs.r14.toNat
    rw [start.length]
    have := sized.1
    omega
  obtain ⟨cp, cl, countMem, cr⟩ := mask_count_state ivDone ivLive enough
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
  refine ⟨_, _, whole, entry.replay_images images whole, ?_, ⟨rl, rs.trans csp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rm, ?_, ?_⟩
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

  · intro x held
    have writes (m : Mem) (off : Nat) (fit : 1432 + off + 8 ≤ 2496) (v : Val) :
        (m.writeSize .q (privateStack initial + BitVec.ofNat 64 off) v).read x = m.read x := by
      let r := Crypto.HMACSHA256.regionSlice (stackRegion initial) (1432 + off) 8
      have valid : r.Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _ entry.stack_valid (by change 1432 + off + 8 ≤ 2544; omega)
      have base : r.base = privateStack initial + BitVec.ofNat 64 off := (privateStack_base initial off).symm
      have out := write_word_outside (m := m) (r := r) valid 0 (by change 8 ≤ 8; decide)
        v x (entry.spill_disjoint_prefix fit held)
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, base] using out
    have noHeader : ¬(headerRegion initial).Contains x := entry.spill_disjoint_header held
    have writesHeader (m : Mem) (off : Nat) (fit : off + 8 ≤ 1064) (v : Val) :
        (m.writeSize .q (initial.regs.rdx + BitVec.ofNat 64 off) v).read x = m.read x :=
      write_word_outside (r := headerRegion initial) entry.headerPlaced off fit v x noHeader
    rw [rm, maskDescriptors, csp]
    have zero (m : Mem) (v : Val) : (m.writeSize .q (privateStack initial) v).read x = m.read x :=
      by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using writes m 0 (by decide) v
    rw [writes _ 528 (by decide), writes _ 520 (by decide), writes _ 536 (by decide),
      writes _ 8 (by decide), zero, writes _ 16 (by decide), countMem, ivMem, writtenIV, start.header]
    have first :=
      writesHeader (current.mem.writeSize .q initial.regs.rdx (current.mem.readSize .q (packetAddress current)))
        8 (by decide) ((current.mem.writeSize .q initial.regs.rdx
          (current.mem.readSize .q (packetAddress current))).readSize .q (packetAddress current + 8#64))
    have second := writesHeader current.mem 0 (by decide) (current.mem.readSize .q (packetAddress current))
    exact first.trans (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using second)
  · rw [ivRun.events_eq, countRun.events_eq, listRun.events_eq, start.events atIv,
      mask_count_events ivAt ivLive, mask_list_events countAt cl csp]

end Discv5.PacketDecode.X86_64
