import ImportedProofs.Discv5PacketDecode.X86_64.Completion
import ImportedProofs.Discv5PacketDecode.X86_64.EnvelopeStage

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment)
open EthLibPacket.Networking.Discv5 (Authdata NodeId MIN_PACKET_SIZE MAX_PACKET_SIZE)
open EthLibPacket.Cryptography.Aes (Block)

structure DecodeResult (p : Program) (initial out : Cpu) (packet : ByteList)
    (value : Option Header) : Prop extends Returned initial out value.isSome where
  encoding : ∀ h, value = some h → HeaderEncoding out.mem initial.regs.rdx h
  shared : ∀ x, (p.scope initial packet.size).shared x → out.mem.read x = initial.mem.read x

theorem Entry.finish_rejection {p : Program} {a : Authority} {initial s : Cpu}
    {packet : ByteList} {node : NodeId} (entry : Entry p a initial packet node)
    (peer : Environment (p.scope initial packet.size)) {tick : Nat} {first : List NativeEvent}
    (start : NativeSchedule p a peer tick initial first s)
    (pc : s.rip = p.wrapper + 736#64) (live : s.ms = none)
    (stack : s.regs.get .rsp = privateStack initial) (images : Images p s)
    (saved : ∀ x, (spillRegion initial).Contains x → s.mem.read x = (savedMemory initial).read x)
    (shared : ∀ x, (p.scope initial packet.size).shared x → s.mem.read x = initial.mem.read x) :
    ∃ out events, NativeSchedule p a peer tick initial events out ∧ DecodeResult p initial out packet none := by
  obtain ⟨out, last, ended, returned, held, _⟩ := entry.finish_result peer (tick + first.length)
    false pc live stack images saved (fun x h => shared x (.inr (.inr (.inl h))))
  refine ⟨_, _, start.append ended, ⟨returned, ?_, ?_⟩⟩
  · intro h impossible
    cases impossible
  · exact fun x h => (held x (.inl h)).trans (shared x h)

theorem Entry.reject_size {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) (bad : ¬WellSized packet) :
    ∃ out events, NativeSchedule p a peer tick initial events out ∧
      DecodeResult p initial out packet (reference node packet.bytes) := by
  have invalid : packet.bytes.size < 63 ∨ 1280 < packet.bytes.size := by
    by_contra h
    apply bad
    omega
  have rejected : reference node packet.bytes = none := by
    unfold reference
    rw [if_pos (show packet.bytes.size < MIN_PACKET_SIZE ∨ MAX_PACKET_SIZE < packet.bytes.size from invalid)]
  obtain ⟨trace, before, replay, images, pc, regs, saved, _⟩ := entry.size_prefix
  obtain ⟨memory, ran, held⟩ := entry.schedule_replay replay peer tick
  have load := entry.images_frame (next := {before with mem := memory}) images (fun x h => held x (.inl h))
  have shared := ran.shared_frame entry.authorityScope entry.apart
  rw [rejected]
  exact entry.finish_rejection peer (.scalar ran (.finish _ _)) (pc.trans (if_pos invalid))
    regs.live regs.sp load
    (fun x h => (held x (entry.spill_protected h)).trans (congrArg (fun m : Mem => m.read x) saved))
    shared

theorem Entry.decode_start {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (size : WellSized packet)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ (iv : Block) (out : Cpu) (events : List NativeEvent),
      Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv ∧
      NativeSchedule p a peer tick initial events out ∧ Unmasked p initial out packet node iv ∧
      ∀ x, (spillRegion initial).Contains x → out.mem.read x = (savedMemory initial).read x := by
  obtain ⟨iv, child, out, ctrTick, call, inner, last, value, start, cpu, authority, memory,
    interference, replay, _, granted, _, ready, saved⟩ := entry.mask_unmasked size peer tick
  obtain ⟨first, next, copy, opened, copied, link, opening, copyRun, suffix, tickEq⟩ := start.schedule
  subst ctrTick
  have remainder := NativeSchedule.copy copyRun (NativeSchedule.scalar suffix
    (.ctr call inner cpu authority memory interference replay granted (.finish _ _)))
  exact ⟨iv, out, _, value, .scalar opening remainder, ready, saved⟩

end Discv5.PacketDecode.X86_64
