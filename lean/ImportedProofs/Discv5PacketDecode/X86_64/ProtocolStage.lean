import ImportedProofs.Discv5PacketDecode.X86_64.ProtocolData

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event DataByte)
open EthLibPacket.Networking.Discv5 (NodeId PROTOCOL_ID)
open EthLibPacket.Cryptography.Aes (Block)

structure ProtocolChecked (p : Program) (initial out : Cpu) (packet : ByteList)
    (node : NodeId) (iv : Block) : Prop where
  pc : out.rip = if (clearBytes packet node iv).take 6 = PROTOCOL_ID then p.wrapper + 233#64 else p.wrapper + 736#64
  live : out.ms = none
  stack : out.regs.get .rsp = privateStack initial
  header : out.regs.get .r12 = initial.regs.get .rdx
  length : out.regs.get .r14 = BitVec.ofNat 64 packet.bytes.size
  source : out.regs.get .r15 = plaintextBase initial
  images : Images p out
  shared : ∀ x, (p.scope initial packet.size).shared x → out.mem.read x = initial.mem.read x
  plaintext : Bytes out.mem (plaintextBase initial) (clearBytes packet node iv)

theorem Entry.protocol_stage {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node) (size : WellSized packet)
    (ready : Unmasked p initial s packet node iv)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ (events : List Event) (out : Cpu), Schedule p.wrapper p.calls a peer tick s events out ∧
      ProtocolChecked p initial out packet node iv := by
  obtain ⟨first, compared, locate, images, pc, live, memory, source, name, stack, header, length⟩ :=
    entry.locate_protocol ready
  obtain ⟨last, tested⟩ := entry.protocol_replay pc live images source name
  let result := protocolGuard compared
  have all := locate.append tested
  have code (i : Nat) (fit : i < extent) :
      (p.scope initial packet.size).protected (p.wrapper + BitVec.ofNat 64 i) :=
    .inl (Program.executable_shared (.inl (Crypto.ARM64.Imported.caller_region_contains_offset
      p.code entry.wrapperPlaced i fit)))
  obtain ⟨scheduledMem, scheduledRun, protectedMem⟩ :=
    all.scheduled peer entry.authorityScope code tick s.mem (fun _ _ => rfl)
  obtain ⟨resultPC, resultLive, resultMem, resultStack, resultSource, resultHeader, resultLength⟩ :=
    protocol_guard_state p.wrapper compared live pc (entry.code_at (offset := 736) (by decide)).1
  have target : result.rip =
      if (clearBytes packet node iv).take 6 = PROTOCOL_ID then p.wrapper + 233#64 else p.wrapper + 736#64 := by
    have policy := entry.protocol_policy ready size memory source name
    by_cases accepts : (clearBytes packet node iv).take 6 = PROTOCOL_ID
    · rw [if_pos accepts, resultPC, policy.mpr accepts]
      rfl
    · have rejected : protocolRejected compared = true := by
        cases different : protocolRejected compared
        · exact (accepts (policy.mp different)).elim
        · rfl
      rw [if_neg accepts, resultPC, rejected]
      rfl
  have shared (x : Val) (held : (p.scope initial packet.size).shared x) : scheduledMem.read x = s.mem.read x :=
    (protectedMem x (.inl held)).trans (by rw [resultMem, memory])
  have stillImages : Images p {result with mem := scheduledMem} :=
    entry.images_frame ready.images shared
  refine ⟨first ++ last, {result with mem := scheduledMem}, scheduledRun,
    ⟨target, resultLive, resultStack.trans stack, resultHeader.trans header,
      resultLength.trans length, resultSource.trans source, stillImages, ?_, ?_⟩⟩
  · exact fun x held => (shared x held).trans (ready.shared x held)
  · intro i fit
    have bound : i + 1 ≤ 496 := by
      have limit := clear_bytes_length packet node iv
      rw [limit] at fit
      have small := Nat.min_le_left 496 (packet.bytes.size - 16)
      omega
    have read : DataByte ⟨false, plaintextBase initial + BitVec.ofNat 64 i, 1⟩
        (plaintextBase initial + BitVec.ofNat 64 i) := ⟨0, by change 0 < 1; decide, by simp⟩
    have retained := protectedMem _ (entry.plaintext_read bound read)
    rw [resultMem, memory] at retained
    exact retained.trans (ready.clear_bytes i fit)

end Discv5.PacketDecode.X86_64
