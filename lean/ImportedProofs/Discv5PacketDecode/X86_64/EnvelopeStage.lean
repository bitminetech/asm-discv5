import ImportedProofs.Discv5PacketDecode.X86_64.EnvelopePath

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event read64_write64)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

def badEnvelope (flag : UInt8) (size length : Nat) : Prop :=
  (flag ≠ 1 ∧ size < 87) ∨ size < 39 + length ∨ 473 < length

instance (flag : UInt8) (size length : Nat) : Decidable (badEnvelope flag size length) :=
  inferInstanceAs (Decidable ((flag ≠ 1 ∧ size < 87) ∨ size < 39 + length ∨ 473 < length))

theorem flag_word_one (flag : UInt8) : flag.toBitVec.zeroExtend 64 = 1#64 ↔ flag = 1 := by
  constructor
  · intro same
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    have eq := congrArg BitVec.toNat same
    change (flag.toBitVec.setWidth 64).toNat = (1#64).toNat at eq
    rw [BitVec.toNat_setWidth_of_le (by decide)] at eq
    exact eq
  · rintro rfl
    rfl

structure EnvelopeChecked (p : Program) (initial out : Cpu) (packet : ByteList)
    (node : NodeId) (iv : Block) : Prop extends ClearPrefix p initial out packet node iv where
  pc : out.rip = if badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv))
    then p.wrapper + 736#64 else p.wrapper + 360#64
  flag : FlagWords initial out.mem (clearFlag packet node iv)
  count : (out.regs.get .rax).toNat = authSize (clearBytes packet node iv)
  savedCount : out.mem.readSize .q (privateStack initial + 1048#64) = out.regs.get .rax

def envelopeEvents (p : Program) (initial : Cpu) (flag : UInt8) (size count : Nat) : List Event :=
  authLengthEvents p initial ++ envelopeGuardEvents p (privateStack initial)
    (flag.toBitVec.zeroExtend 64) (size - 39) count

theorem Entry.envelope_stage {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : ClearPrefix p initial s packet node iv) (pc : s.rip = p.wrapper + 291#64)
    (flags : FlagWords initial s.mem (clearFlag packet node iv)) (size : WellSized packet)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ (events : List Event) (out : Cpu), Schedule p.wrapper p.calls a peer tick s events out ∧
      EnvelopeChecked p initial out packet node iv ∧
      (∀ x, (headerRegion initial).Contains x → out.mem.read x = s.mem.read x) ∧
      events = envelopeEvents p initial (clearFlag packet node iv) packet.bytes.size
        (authSize (clearBytes packet node iv)) := by
  obtain ⟨lengthTrace, lengthRun, lengthEvents⟩ := entry.auth_length_replay ready pc
  let prepared := runLinear authLengthPrefix s
  obtain ⟨lengthPC, live, count, available, memory, header, r14, source, sp⟩ := auth_length_state s ready.live
  have atGuard : prepared.rip = p.wrapper + 318#64 := by rw [lengthPC, pc, BitVec.add_assoc]; rfl
  have preparedSP : prepared.regs.get .rsp = privateStack initial := sp.trans ready.stack
  have preparedImages := entry.replay_images ready.images lengthRun
  obtain ⟨guardTrace, guardRun, guardEvents⟩ := entry.envelope_replay atGuard live preparedSP preparedImages
  let result := envelopeGuard prepared
  have all := lengthRun.append guardRun
  obtain ⟨branch, regs, guardMemory, guardLive⟩ := envelope_state p.wrapper prepared live atGuard
    (entry.code_at (offset := 339) (by decide)).1 (entry.code_at (offset := 736) (by decide)).1
  have countSlot : prepared.mem = s.mem.writeSize .q (privateStack initial + 1048#64) (authLengthValue s) := by
    simpa only [ready.stack] using memory
  have preparedFrame (x : Val) (outside : ¬(regionSlice (stackRegion initial) 2480 8).Contains x) :
      prepared.mem.read x = s.mem.read x := by
    rw [countSlot, privateStack_base initial 1048]
    exact word_slice_frame entry.stack_valid 2480 (by change 2480 + 8 ≤ 2544; decide) _ x outside
  have preservesHeader (x : Val) (held : (headerRegion initial).Contains x) : prepared.mem.read x = s.mem.read x :=
    preparedFrame x (fun h => entry.stackHeader x ⟨regionSlice_inside _ _ _ entry.stack_valid
      (by change 2480 + 8 ≤ 2544; decide) x h, held⟩)
  have preparedFlags := entry.flag_words_frame flags
    (fun x h => preparedFrame x (fun k => regionSlices_disjoint _ 2472 8 2480 8 entry.stack_valid
      (by decide) (by change 2480 + 8 ≤ 2544; decide) x ⟨h, k⟩))
    (fun x h => preservesHeader x (regionSlice_inside _ _ _ entry.headerPlaced
      (by change 32 + 8 ≤ 1064; decide) x h))
  have countValue : (prepared.regs.get .rax).toNat = authSize (clearBytes packet node iv) :=
    (congrArg BitVec.toNat count).trans (ready.auth_length_value size)
  have availableSize : (prepared.regs.get .rcx).toNat = packet.bytes.size - 39 := by
    rw [available, ready.length]
    exact remaining_packet_size packet size
  have target : result.rip =
      if badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv))
        then p.wrapper + 736#64 else p.wrapper + 360#64 := by
    rw [branch, preparedSP, preparedFlags.stack]
    have policy := envelope_rejection_iff ((clearFlag packet node iv).toBitVec.zeroExtend 64)
      (prepared.regs.get .rcx) (prepared.regs.get .rax) packet.bytes.size size.1 availableSize
    have equal : envelopeRejected ((clearFlag packet node iv).toBitVec.zeroExtend 64)
        (prepared.regs.get .rcx) (prepared.regs.get .rax) ↔
        badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv)) := by
      rw [policy, countValue]
      simp only [ne_eq, flag_word_one, badEnvelope]
    exact if_congr equal rfl rfl
  have code (i : Nat) (fit : i < extent) :
      (p.scope initial packet.size).protected (p.wrapper + BitVec.ofNat 64 i) :=
    .inl (Program.executable_shared (.inl (caller_region_contains_offset p.code entry.wrapperPlaced i fit)))
  obtain ⟨outMem, scheduled, held⟩ := all.scheduled peer entry.authorityScope code tick s.mem (fun _ _ => rfl)
  have memoryHeld : KeepsBorrowed (p.scope initial packet.size) prepared.mem.read outMem.read :=
    fun x h => (held x h).trans (congrArg (fun m : Mem => m.read x) guardMemory)
  have stackWord : outMem.readSize .q (privateStack initial + 1048#64) = result.regs.get .rax := by
    have agree := region_word_agrees entry.stack_valid (fun x h => memoryHeld x (.inr (.inr h)))
      2480 (by change 2480 + 8 ≤ 2544; decide)
    rw [privateStack_base initial 1048]
    refine agree.trans ?_
    rw [← privateStack_base initial 1048, countSlot, regs, count]
    exact read64_write64 _ _ _
  have unchanged (x : Val) (h : (p.scope initial packet.size).shared x) :
      outMem.read x = s.mem.read x :=
    (held x (.inl h)).trans (all.unwritten x (fun w => entry.apart x h (entry.authorityScope.write x w)))
  have images : Images p {result with mem := outMem} := entry.images_frame ready.images unchanged
  have bytes : Bytes outMem (plaintextBase initial) (clearBytes packet node iv) := by
    intro i fit
    let x := plaintextBase initial + BitVec.ofNat 64 i
    let clear := clearSlice initial 0 496
    have base : clear.base = plaintextBase initial := (clear_slice_base initial 0 496).trans (BitVec.add_zero _)
    have valid := regionSlice_valid (stackRegion initial) 1976 496 entry.stack_valid (by change 2472 ≤ 2544; decide)
    have limit : i < 496 := by
      rw [clear_bytes_length] at fit
      have := Nat.min_le_left 496 (packet.bytes.size - 16)
      omega
    have place : clear.Contains x := by
      rw [show x = clear.base + BitVec.ofNat 64 i from congrArg (· + BitVec.ofNat 64 i) base.symm]
      exact caller_region_contains_offset clear valid i limit
    have outside : ¬(regionSlice (stackRegion initial) 2480 8).Contains x := fun hit =>
      regionSlices_disjoint _ 1976 496 2480 8 entry.stack_valid
        (by decide) (by change 2480 + 8 ≤ 2544; decide) x ⟨place, hit⟩
    have insideStack : (stackRegion initial).Contains x :=
      regionSlice_inside _ _ _ entry.stack_valid (by change 1976 + 496 ≤ 2544; decide) x place
    exact (memoryHeld _ (.inr (.inr insideStack))).trans ((preparedFrame x outside).trans (ready.plaintext i fit))
  have headerHeld (x : Val) (h : (headerRegion initial).Contains x) : outMem.read x = s.mem.read x :=
    (memoryHeld x (.inr (.inl h))).trans (preservesHeader x h)
  have ivHeld := entry.header_iv_frame ready.ivBytes (fun x h => headerHeld x
    (regionSlice_inside _ _ _ entry.headerPlaced (by change 16 ≤ 1064; decide) x h))
  have finalPrefix : ClearPrefix p initial {result with mem := outMem} packet node iv := by
    refine ⟨guardLive, (congrArg (·.2.2.2.2.2) all.platform).trans ready.direction, ?_, ?_, ?_, ?_, images,
      fun x h => (unchanged x h).trans (ready.shared x h), ivHeld, bytes, ?_⟩
    · change result.regs.get .rsp = _; rw [regs, preparedSP]
    · change result.regs.get .r12 = _; rw [regs, header, ready.header]
    · change result.regs.get .r14 = _; rw [regs, r14, ready.length]
    · change result.regs.get .r15 = _; rw [regs, source, ready.source]
    · intro x h
      exact (memoryHeld x (entry.spill_protected h)).trans
        ((preparedFrame x (entry.spill_disjoint_prefix (off := 2480) (width := 8) (by decide) h)).trans (ready.spills x h))
  have outCount : (result.regs.get .rax).toNat = authSize (clearBytes packet node iv) := by
    rw [regs, countValue]
  exact ⟨lengthTrace ++ guardTrace, {result with mem := outMem}, scheduled,
    ⟨finalPrefix, target, entry.flag_words_borrowed preparedFlags memoryHeld, outCount, stackWord⟩,
    headerHeld, by rw [lengthEvents, guardEvents, preparedSP, preparedFlags.stack,
      availableSize, countValue, envelopeEvents]⟩

end Discv5.PacketDecode.X86_64
