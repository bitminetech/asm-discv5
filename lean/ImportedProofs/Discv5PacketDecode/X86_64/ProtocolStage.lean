import ImportedProofs.Discv5PacketDecode.X86_64.ProtocolData

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event DataByte)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open EthLibPacket.Networking.Discv5 (NodeId PROTOCOL_ID)
open EthLibPacket.Cryptography.Aes (Block)

structure ClearPrefix (p : Program) (initial out : Cpu) (packet : ByteList)
    (node : NodeId) (iv : Block) : Prop where
  live : out.ms = none
  direction : out.flags.df = false
  stack : out.regs.get .rsp = privateStack initial
  header : out.regs.get .r12 = initial.regs.get .rdx
  length : out.regs.get .r14 = BitVec.ofNat 64 packet.bytes.size
  source : out.regs.get .r15 = plaintextBase initial
  images : Images p out
  shared : ∀ x, (p.scope initial packet.size).shared x → out.mem.read x = initial.mem.read x
  ivBytes : Bytes out.mem initial.regs.rdx iv.toList
  plaintext : Bytes out.mem (plaintextBase initial) (clearBytes packet node iv)
  spills : ∀ x, (spillRegion initial).Contains x → out.mem.read x = (savedMemory initial).read x


structure ProtocolChecked (p : Program) (initial out : Cpu) (packet : ByteList)
    (node : NodeId) (iv : Block) : Prop extends ClearPrefix p initial out packet node iv where
  pc : out.rip = if (clearBytes packet node iv).take 6 = PROTOCOL_ID then p.wrapper + 233#64 else p.wrapper + 736#64

theorem Entry.clear_bytes_frame {p : Program} {a : Authority} {initial : Cpu}
    {before after : Mem} {packet : ByteList} {node : NodeId} {iv : Block}
    (entry : Entry p a initial packet node) (bytes : Bytes before (plaintextBase initial) (clearBytes packet node iv))
    (retained : ∀ x, (p.scope initial packet.size).protected x → after.read x = before.read x) :
    Bytes after (plaintextBase initial) (clearBytes packet node iv) := by
  intro i fit
  have bound : i + 1 ≤ 496 := by
    rw [clear_bytes_length] at fit
    have small := Nat.min_le_left 496 (packet.bytes.size - 16)
    omega
  have read : DataByte ⟨false, plaintextBase initial + BitVec.ofNat 64 i, 1⟩
      (plaintextBase initial + BitVec.ofNat 64 i) := ⟨0, by change 0 < 1; decide, by simp⟩
  exact (retained _ (entry.plaintext_read bound read)).trans (bytes i fit)


theorem Entry.header_iv_frame {p : Program} {a : Authority} {initial : Cpu}
    {before after : Mem} {packet : ByteList} {node : NodeId} {iv : Block}
    (entry : Entry p a initial packet node) (bytes : Bytes before initial.regs.rdx iv.toList)
    (held : ∀ x, (regionSlice (headerRegion initial) 0 16).Contains x → after.read x = before.read x) :
    Bytes after initial.regs.rdx iv.toList := by
  intro i hi
  have fit : i < 16 := by rwa [Vector.length_toList] at hi
  let r := regionSlice (headerRegion initial) 0 16
  have valid := Crypto.HMACSHA256.regionSlice_valid _ _ _ entry.headerPlaced (by change 0 + 16 ≤ 1064; decide)
  have equal : r.base = initial.regs.rdx := BitVec.add_zero _
  have atHeader := caller_region_contains_offset r valid i fit
  rw [equal] at atHeader
  exact (held _ atHeader).trans (bytes i hi)

theorem Entry.header_iv_borrowed {p : Program} {a : Authority} {initial : Cpu}
    {before after : Mem} {packet : ByteList} {node : NodeId} {iv : Block}
    (entry : Entry p a initial packet node) (bytes : Bytes before initial.regs.rdx iv.toList)
    (held : ∀ x, (p.scope initial packet.size).protected x → after.read x = before.read x) :
    Bytes after initial.regs.rdx iv.toList :=
  entry.header_iv_frame bytes (fun x h => held x (.inr (.inl (regionSlice_inside _ _ _ entry.headerPlaced
    (by change 0 + 16 ≤ 1064; decide) x h))))

theorem Entry.protocol_stage {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node) (size : WellSized packet)
    (ready : Unmasked p initial s packet node iv)
    (saved : ∀ x, (spillRegion initial).Contains x → s.mem.read x = (savedMemory initial).read x)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ (events : List Event) (out : Cpu), Schedule p.wrapper p.calls a peer tick s events out ∧
      ProtocolChecked p initial out packet node iv ∧
      events = protocolEvents p (plaintextBase initial)
        (decide ((clearBytes packet node iv).take 4 ≠ PROTOCOL_ID.take 4)) := by
  obtain ⟨first, compared, locate, images, pc, live, memory, source, name, stack, header, length, firstEvents⟩ :=
    entry.locate_protocol ready
  obtain ⟨last, tested, lastEvents⟩ := entry.protocol_replay pc live images source name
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
  have bytes := entry.clear_bytes_frame ready.clear_bytes
    (fun x h => (protectedMem x h).trans (by rw [resultMem, memory]))
  have ivCopy := entry.header_iv_borrowed ready.ivBytes
    (fun x h => (protectedMem x h).trans (by rw [resultMem, memory]))
  have low := entry.protocol_low_policy ready size memory source name
  exact ⟨first ++ last, {result with mem := scheduledMem}, scheduledRun,
    ⟨⟨resultLive, (congrArg (·.2.2.2.2.2) all.platform).trans ready.direction, resultStack.trans stack, resultHeader.trans header,
      resultLength.trans length, resultSource.trans source, stillImages,
      fun x h => (shared x h).trans (ready.shared x h), ivCopy, bytes,
      fun x h => (protectedMem x (entry.spill_protected h)).trans (by rw [resultMem, memory]; exact saved x h)⟩, target⟩,
    by rw [firstEvents, lastEvents, low, protocolEvents, List.append_assoc]⟩

end Discv5.PacketDecode.X86_64
