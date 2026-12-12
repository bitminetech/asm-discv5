import ImportedProofs.Discv5PacketDecode.X86_64.MaskStage
import ImportedProofs.Discv5PacketDecode.X86_64.CtrTransport
import ImportedProofs.Discv5PacketDecode.X86_64.CopySchedule

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Environment Event)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

structure UntilCtr (p : Program) (a : Authority) (initial : Cpu) (packet : ByteList)
    (peer : Environment (p.scope initial packet.size)) (child : Cpu) (start ticks : Nat) : Prop where
  schedule :
    ∃ (first last : List Event) (copy : List Discv5.Copy.X86_64.Observation) (entered resumed : Cpu)
      (returnAddr : Val),
      Schedule p.wrapper p.calls a peer start initial first entered ∧
      CopySchedule.Scheduled p.copy returnAddr peer (start + first.length) entered copy resumed ∧
      Schedule p.wrapper p.calls a peer (start + first.length + copy.length) resumed last child ∧
      ticks = start + first.length + copy.length + last.length ∧
      first = maskOpeningEvents p initial packet ∧ copy = maskedCopyEvents p initial packet ∧
      last = ctrArgumentEvents p (privateStack initial)


theorem Entry.mask_shared_frame {p : Program} {a : Authority} {initial child : Cpu}
    {packet : ByteList} {node : NodeId} {peer : Environment (p.scope initial packet.size)} {start tick : Nat}
    (entry : Entry p a initial packet node) (ran : UntilCtr p a initial packet peer child start tick) :
    ∀ x, (p.scope initial packet.size).shared x → child.mem.read x = initial.mem.read x := by
  obtain ⟨_, _, _, _, _, _, opening, copy, suffix, _⟩ := ran.schedule
  intro x owns
  exact (suffix.shared_frame entry.authorityScope entry.apart x owns).trans
    ((copy.shared_frame entry.apart x owns).trans (opening.shared_frame entry.authorityScope entry.apart x owns))

theorem Entry.mask_scheduled {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (size : WellSized packet)
    (peer : Environment (p.scope initial packet.size)) (start : Nat) :
    ∃ (iv : Block) (child : Cpu) (tick : Nat), Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv ∧
      UntilCtr p a initial packet peer child start tick ∧ CtrReady p initial child packet.bytes node iv ∧
      Discv5.Copy.X86_64.continuation child = p.wrapper + 192#64 ∧
      child.regs.get .r12 = initial.regs.get .rdx ∧ child.regs.r14 = BitVec.ofNat 64 packet.bytes.size ∧ child.flags.df = false ∧
      ∀ x, (spillRegion initial).Contains x → child.mem.read x = (savedMemory initial).read x := by
  obtain ⟨iv, value, first, before, copy, resumed, last, child, setup, loan, copied, _, arguments, ready,
    resume, header, length, direction, savedSpill, exactOpening, exactCopy, exactArgs⟩ := entry.mask_stage size
  have code (i : Nat) (fit : i < extent) :
      (p.scope initial packet.size).protected (p.wrapper + BitVec.ofNat 64 i) :=
    .inl (Program.executable_shared (.inl (caller_region_contains_offset p.code entry.wrapperPlaced i fit)))
  obtain ⟨enteredMemory, duringSetup, enteredHeld⟩ :=
    setup.scheduled peer entry.authorityScope code start initial.mem (fun _ _ => rfl)
  obtain ⟨copiedMemory, duringCopy, copiedHeld⟩ :=
    entry.copy_scheduled loan copied peer (start + first.length) enteredMemory enteredHeld
  obtain ⟨childMemory, duringArgs, childHeld⟩ :=
    arguments.scheduled peer entry.authorityScope code (start + first.length + copy.length) copiedMemory copiedHeld
  have agree (x : Val) (borrowed : (p.scope initial packet.size).protected x) :
      childMemory.read x = child.mem.read x :=
    childHeld x borrowed
  have scheduledReady := entry.ctr_ready_frame ready agree
  have scheduledReturn := (entry.ctr_continuation_frame ready.ptr agree).trans resume
  exact ⟨iv, {child with mem := childMemory}, _, value,
    ⟨first, last, copy, _, _, _, duringSetup, loan.pc ▸ duringCopy, duringArgs, rfl, exactOpening, exactCopy, exactArgs⟩,
    scheduledReady, scheduledReturn, header, length, direction,
    fun x held => (childHeld x (entry.spill_protected held)).trans (savedSpill x held)⟩

end Discv5.PacketDecode.X86_64
