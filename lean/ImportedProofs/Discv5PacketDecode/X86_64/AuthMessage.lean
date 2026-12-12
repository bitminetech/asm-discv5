import ImportedProofs.Discv5PacketDecode.X86_64.AuthFixedSchedule
import Reference.Discv5PacketDecodeAuth

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_valid regionSlice_inside regionSlices_disjoint)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

def authBytes (packet : ByteList) (node : NodeId) (iv : Block) : List UInt8 :=
  ((clearBytes packet node iv).drop 23).take (authSize (clearBytes packet node iv))

set_option maxRecDepth 14000 in
theorem Entry.message_auth_success {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : AuthReady p initial s packet node iv)
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv)))
    (flag : clearFlag packet node iv = 0) (width : authSize (clearBytes packet node iv) = 32)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ id localTrace child events copied tail out,
      v4Auth (clearFlag packet node iv) (authBytes packet node iv) = some (.message id) ∧
      Schedule p.wrapper p.calls a peer tick s localTrace child ∧
      CopySchedule.Scheduled p.copy (p.wrapper + 521#64) peer (tick + localTrace.length) child events copied ∧
      events.length = 36 ∧
      Schedule p.wrapper p.calls a peer (tick + localTrace.length + events.length) copied tail out ∧
      out.rip = p.wrapper + 732#64 ∧ FixedAuthReady p initial out packet ∧
      authEncoding out.mem initial.regs.rdx (.message id) ∧
      EncodedByteList (byteView out.mem) (initial.regs.rdx + 200#64) ⟨324, 24, ByteArray.empty⟩ ∧
      (∀ x, (p.scope initial packet.size).protected x → ¬(headerSlice initial 40 32).Contains x →
        ¬(childSlot initial).Contains x → out.mem.read x = s.mem.read x) ∧
      localTrace = authCopyArgEvents p 503 40 5 0 3 32 ++ [callEvent p .copyMessageId (privateStack initial)] ∧
      events = authCopyEvents p initial 40 0 32 ∧ tail = [(p.wrapper + 521#64, jumpForward 206 5, [])] := by
  have length : (authBytes packet node iv).length = 32 := (auth_bytes_length packet node iv passed).trans width
  obtain ⟨id, selected, idBytes⟩ := vectorOf_exists length
  have pc : s.rip = p.wrapper + 503#64 := by
    rw [ready.pc, flag, width]
    rfl
  obtain ⟨trace, setup, setupEvents⟩ := entry.message_copy_args pc ready.live ready.images
  have source : Bytes s.mem (plaintextBase initial + BitVec.ofNat 64 (23 + 0)) (authBytes packet node iv) := by
    unfold authBytes
    rw [width]
    exact ready.plaintext.slice 23 32
  obtain ⟨localTrace, child, events, copied, parent, called, ticks, copiedReady, atJump, data, frame, localEvents, copiedEvents⟩ :=
    entry.fixed_auth_scheduled .copyMessageId rfl
      (dst := 40) (dw := 5) (src := 0) (sw := 3) (n := 32) (fun _ => rfl)
      (by rw [pc, BitVec.add_assoc]; rfl) ready.toFixedAuthReady (by decide) (by decide)
      length source setup peer tick
  have done := entry.message_done atJump copiedReady.live copiedReady.images
  obtain ⟨outMemory, sched, held⟩ := entry.schedule_replay done peer (tick + localTrace.length + events.length)
  have frameOut (x : Val) (guard : (p.scope initial packet.size).protected x)
      (outside : ¬(headerSlice initial 40 32).Contains x) (slot : ¬(childSlot initial).Contains x) :
      outMemory.read x = s.mem.read x := (held x guard).trans (frame x guard outside slot)
  let record := (⟨324, 24, ByteArray.empty⟩ : ByteList)
  have recordWF : record.WellFormed := ⟨by decide, by decide, by decide, by decide⟩
  have recordValid : (headerSlice initial 200 324).Valid :=
    regionSlice_valid _ _ _ entry.headerPlaced (by change 524 ≤ 1064; decide)
  have recordOut : EncodedByteList (byteView outMemory) (initial.regs.rdx + 200#64) record := by
    apply ready.record.preserved recordWF (Nat.le_refl _) (extent := 324) recordValid
    intro x hx
    have inside := regionSlice_inside (headerRegion initial) 200 324 entry.headerPlaced
      (by change 524 ≤ 1064; decide) x hx
    have same := frameOut x (.inr (.inl inside))
      (fun hit => regionSlices_disjoint _ 40 32 200 324 entry.headerPlaced (by decide)
        (by change 524 ≤ 1064; decide) x ⟨hit, hx⟩)
      (fun hit => entry.stackHeader x ⟨regionSlice_inside _ 1424 8 entry.stack_valid
        (by change 1432 ≤ 2544; decide) x hit, inside⟩)
    change some (none, outMemory.read x) = some (none, s.mem.read x)
    rw [same]
  have delivered := bytes_agree (r := headerRegion initial) entry.headerPlaced
    (fun x h => held x (.inr (.inl h))) 40 (by rw [length]; change 72 ≤ 1064; decide) data
  refine ⟨id, localTrace, child, events, copied, _, _, ?_, parent, called, ticks, sched, rfl,
    ⟨copiedReady.live, copiedReady.direction, copiedReady.stack, copiedReady.header, copiedReady.auth,
      entry.images_frame copiedReady.images (fun x h => held x (.inl h))⟩,
    ?_, recordOut, frameOut, localEvents.trans (by rw [setupEvents]), copiedEvents, rfl⟩
  · rw [flag, v4_message, selected]
    rfl
  · change Bytes outMemory (initial.regs.rdx + 40#64) id.toList
    rw [idBytes]
    exact delivered

end Discv5.PacketDecode.X86_64
