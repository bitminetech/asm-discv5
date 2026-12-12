import ImportedProofs.Discv5PacketDecode.X86_64.HandshakeRecordArgs

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open EthLibPacket.Networking.Discv5 (NodeId)

def recordSetupEvents (p : Program) (initial : Cpu) : List Event :=
  recordArgEvents p initial ++ [callEvent p .copyRecord (privateStack initial)]

set_option maxRecDepth 14000 in
theorem Entry.record_copy_scheduled {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (pc : s.rip = p.wrapper + 704#64)
    (ready : FixedAuthReady p initial s packet) {bytes : List UInt8}
    (count : wordAt s.mem initial.regs.rdx 216 = BitVec.ofNat 64 bytes.length)
    (bound : bytes.length ≤ 300) (source : Bytes s.mem (plaintextBase initial + 154#64) bytes)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ trace child events out, Schedule p.wrapper p.calls a peer tick s trace child ∧
      CopySchedule.Scheduled p.copy (p.wrapper + 732#64) peer (tick + trace.length) child events out ∧
      events.length = bytes.length + 4 ∧ out.rip = p.wrapper + 732#64 ∧ FixedAuthReady p initial out packet ∧
      Bytes out.mem (initial.regs.rdx + 224#64) bytes ∧
      (∀ x, (p.scope initial packet.size).protected x → ¬(headerSlice initial 224 bytes.length).Contains x →
        ¬(childSlot initial).Contains x → out.mem.read x = s.mem.read x) ∧
      trace = recordSetupEvents p initial ∧ events = authCopyEvents p initial 224 131 bytes.length := by
  let before := runLinear recordArgs s
  obtain ⟨trace, setup, exactArgs⟩ := entry.record_args_replay pc ready
  obtain ⟨ip, running, mem, dst, src, n, sp, head, auth⟩ := record_args_state s ready.live
  have atCall : before.rip = Callee.copyRecord.pc p := by rw [ip, pc, BitVec.add_assoc]; rfl
  have callerStack : before.regs.get .rsp = privateStack initial := sp.trans ready.stack
  have forward := (congrArg (·.2.2.2.2.2) setup.platform).trans ready.direction
  have images := entry.replay_images ready.images setup
  have srcAddr : before.regs.rsi = plaintextBase initial + BitVec.ofNat 64 154 := by
    change before.regs.get .rsi = _
    rw [src, ready.auth, BitVec.add_assoc]
    rfl
  have dstAddr : before.regs.rdi = initial.regs.rdx + BitVec.ofNat 64 224 := by
    change before.regs.get .rdi = _
    rw [dst, ready.header]
  have saved : s.mem.readSize .q (initial.regs.rdx + 216#64) = BitVec.ofNat 64 bytes.length := count
  have size : before.regs.rdx.toNat = bytes.length := by
    change (before.regs.get .rdx).toNat = _
    rw [n, ready.header, saved, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have srcFit : 154 + bytes.length ≤ 496 := by omega
  have dstFit : 224 + bytes.length ≤ 1064 := by omega
  have loan := entry.plain_copy_loan .copyRecord rfl atCall callerStack running forward images
    srcFit dstFit srcAddr dstAddr size
  obtain ⟨out, events, copied, ticks, result⟩ := entry.plain_copy_data .copyRecord rfl atCall callerStack running
    forward images srcFit dstFit srcAddr dstAddr size (mem.symm ▸ source)
  have entered := Callee.retired .copyRecord before running atCall images.wrapper entry.relocations
    (entry.call_target .copyRecord) (entry.call_grants .copyRecord atCall callerStack)
  have resume : out.rip = p.wrapper + 732#64 := result.pc
  obtain ⟨childMemory, memory, caller, child, held⟩ :=
    entry.schedule_header_copy_from (setup.append entered) loan copied resume peer tick s.mem (fun _ _ => rfl)
  have data := bytes_agree (r := headerRegion initial) entry.headerPlaced
    (fun x h => held x (.inr (.inl h))) 224 dstFit result.data
  refine ⟨_, _, events, {out with mem := memory}, caller, child, ticks, resume,
    ⟨result.live, (congrArg (fun t : Cpu => t.flags.df) result.kept).trans forward,
      result.stack, (congrArg (fun t : Cpu => t.regs.get .r12) result.kept).trans (head.trans ready.header),
      (congrArg (fun t : Cpu => t.regs.get .r15) result.kept).trans (auth.trans ready.auth),
      entry.images_frame result.images (fun x h => held x (.inl h))⟩,
    data, fun x h outside slot => (held x h).trans
      ((result.frame x outside slot).trans (congrArg (fun m : Mem => m.read x) mem)), ?_, ?_⟩
  · rw [recordSetupEvents, exactArgs, callEvent, atCall, callerStack]
  · rw [copy_events_of_completed (entry.copy_entry loan) copied, authCopyEvents]
    change Discv5.Copy.X86_64.callTrace p.copy before.regs.rdi before.regs.rsi
      (before.regs.rsp - 8#64) before.regs.rdx.toNat = _
    have rsp : before.regs.rsp = privateStack initial := callerStack
    rw [dstAddr, srcAddr, rsp, size]

end Discv5.PacketDecode.X86_64
