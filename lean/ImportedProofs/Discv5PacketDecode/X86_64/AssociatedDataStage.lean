import ImportedProofs.Discv5PacketDecode.X86_64.AssociatedIvStage

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

theorem associated_data_sizes (packet : ByteList) (node : NodeId) (iv : Block)
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size
      (authSize (clearBytes packet node iv))) :
    let n := 23 + authSize (clearBytes packet node iv)
    n ≤ 496 ∧ ((clearBytes packet node iv).take n).length = n := by
  dsimp only
  unfold badEnvelope at passed
  constructor
  · omega
  · rw [List.length_take]
    apply Nat.min_eq_left
    rw [clear_bytes_length, Nat.le_min]
    exact ⟨by omega, by omega⟩

def associatedDataSetupEvents (p : Program) (initial : Cpu) : List Event :=
  associatedDataEvents p initial ++ [callEvent p .copyAssociated (privateStack initial)]

def associatedDataCopyEvents (p : Program) (initial : Cpu) (count : Nat) :
    List Discv5.Copy.X86_64.Observation :=
  Discv5.Copy.X86_64.callTrace p.copy (initial.regs.rdx + 568#64)
    (plaintextBase initial) (privateStack initial - 8#64) (23 + count)

theorem Entry.associated_data_copy {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : AssociatedIvReady p initial s packet node iv)
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size
      (authSize (clearBytes packet node iv)))
    (plain : Bytes s.mem (plaintextBase initial) (clearBytes packet node iv)) :
    let bytes := (clearBytes packet node iv).take (23 + authSize (clearBytes packet node iv))
    ∃ (before out : Cpu) (trace : List Event) (events : List Discv5.Copy.X86_64.Observation),
      Replay p.wrapper p.calls a s trace (CallState before p.copy) ∧
      CopyLoan p initial (CallState before p.copy) packet.size ∧
      Discv5.Copy.X86_64.Completed (CallState before p.copy) out events ∧ events.length = bytes.length + 4 ∧
      HeaderCopyResult p initial before out .copyAssociated 568 bytes ∧ before = runLinear associatedDataArguments s ∧
      trace = associatedDataSetupEvents p initial ∧
      events = associatedDataCopyEvents p initial (authSize (clearBytes packet node iv)) := by
  let before := runLinear associatedDataArguments s
  let n := 23 + authSize (clearBytes packet node iv)
  let bytes := (clearBytes packet node iv).take n
  have ⟨fits, byteLength⟩ := associated_data_sizes packet node iv passed
  obtain ⟨trace, setup, exactSetup⟩ := entry.associated_data_replay ready.pc ready.live ready.stack ready.images
  obtain ⟨pc, live, mem, dst, src, width, sp, _, _, _⟩ := associated_data_state s ready.live
  have atCall : before.rip = Callee.copyAssociated.pc p := by rw [pc, ready.pc, BitVec.add_assoc]; rfl
  have callerSP : before.regs.get .rsp = privateStack initial := sp.trans ready.stack
  have direction := (congrArg (·.2.2.2.2.2) setup.platform).trans ready.direction
  have images := entry.replay_images ready.images setup
  have source : before.regs.rsi = plaintextBase initial + BitVec.ofNat 64 0 := by
    change before.regs.get .rsi = _
    rw [src, ready.source]
    simp
  have destination : before.regs.rdi = initial.regs.rdx + BitVec.ofNat 64 568 := dst.trans ready.endPtr
  have count : before.regs.rdx.toNat = bytes.length := by
    change (before.regs.get .rdx).toNat = _
    rw [width, ready.stack, ready.count, BitVec.add_comm, ← BitVec.ofNat_add, byteLength, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    change n < 2 ^ 64
    omega
  have sourceFits : 0 + bytes.length ≤ 496 := by rw [byteLength, Nat.zero_add]; exact fits
  have destinationFits : 568 + bytes.length ≤ 1064 := by rw [byteLength]; omega
  have slice : Bytes before.mem (plaintextBase initial + BitVec.ofNat 64 0) bytes := by
    rw [mem]
    simpa only [List.drop_zero] using plain.slice 0 n
  have loan := entry.plain_copy_loan .copyAssociated rfl atCall callerSP live direction images
    sourceFits destinationFits source destination count
  obtain ⟨out, events, copied, tick, result⟩ :=
    entry.plain_copy_data .copyAssociated rfl atCall callerSP live direction images
      sourceFits destinationFits source destination count slice
  have entered := Callee.retired .copyAssociated before live atCall images.wrapper entry.relocations
    (entry.call_target .copyAssociated) (entry.call_grants .copyAssociated atCall callerSP)
  refine ⟨before, out, trace ++ _, events, setup.append entered, loan, copied, tick, result, rfl, ?_, ?_⟩
  · rw [associatedDataSetupEvents, exactSetup, callEvent, atCall, callerSP]
  · rw [copy_events_of_completed (entry.copy_entry loan) copied, associatedDataCopyEvents]
    change Discv5.Copy.X86_64.callTrace p.copy before.regs.rdi before.regs.rsi
      (before.regs.rsp - 8#64) before.regs.rdx.toNat = _
    have rsp : before.regs.rsp = privateStack initial := callerSP
    rw [source, destination, rsp, count, byteLength, BitVec.add_zero]

end Discv5.PacketDecode.X86_64
