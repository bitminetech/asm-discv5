import ImportedProofs.Discv5SendWhoareyouX86_64.ThroughPacket

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Copy.X86_64 (readBytes)
open Discv5.Reseed.X86_64 (read_word_congr)

structure ThroughSend (p : Program) (s current : Cpu) (scope : BorrowScope) (env : Environment scope)
    (tick : Nat) (challenge : Challenge) where
  send : SendStage p scope env (tick + (scalarEvents Fragment.send.instructions current).length)
    (Fragment.send.run current) challenge
  layout : SendLayout s (called (Fragment.send.run current) p.send)
  stack : send.result.regs.rsp = s.regs.rsp - 56#64
  spills : Spills s send.result.mem
  platform : PlatformEffects current send.result
  shared : ∀ x, scope.shared x → send.result.mem.read x = s.mem.read x
  queue : Discv5.Action.X86_64.loan (called (Fragment.send.run current) p.send) = discv5Region
    (SendNative.queueRegion s (Discv5.Action.X86_64.capacity s))
  used : Discv5.Action.X86_64.used (called (Fragment.send.run current) p.send) = Discv5.Action.X86_64.used s
  queueInitial : ∀ x, (SendNative.queueRegion s (Discv5.Action.X86_64.capacity s)).Contains x →
    (called (Fragment.send.run current) p.send).mem.read x = s.mem.read x
  scheduled : ∀ m, KeepsBorrowed scope current.mem.read m.read →
    ∃ postFragment postCall postSend,
      Scheduled p.base p.words env tick {current with mem := m} (scalarEvents Fragment.send.instructions current)
        {Fragment.send.run current with mem := postFragment} ∧
      Scheduled p.base p.words env (tick + (scalarEvents Fragment.send.instructions current).length)
        {Fragment.send.run current with mem := postFragment}
        [CallEvent .sendPacket p.base p.copy p.ctr p.send (Fragment.send.run current)]
        {called (Fragment.send.run current) p.send with mem := postCall} ∧
      SendPath.Scheduled env p.send (tick + (scalarEvents Fragment.send.instructions current).length + 1)
        {called (Fragment.send.run current) p.send with mem := postCall} send.chunks
        {send.result with mem := postSend} ∧ KeepsBorrowed scope send.result.mem.read postSend.read

theorem Entry.through_send {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    {env : Environment (p.scope s actual)} {tick : Nat}
    (mask : ThroughMask p s (p.scope s actual) env tick challenge)
    (packet : ThroughPacket p s mask.result (p.scope s actual) env mask.nextTick challenge) :
    Nonempty (ThroughSend p s packet.masked.copy.result (p.scope s actual) env packet.masked.nextTick challenge) := by
  let current := packet.masked.copy.result
  let before := Fragment.send.run current
  have start : current.rip = p.base + BitVec.ofNat 64 Fragment.send.sites.head! := packet.masked.copy.resume
  have live := packet.masked.copy.live
  have saved := packet.masked.saved.fragment .send live (.inr (.inr (.inr rfl)))
  obtain ⟨callLive, pos, unchanged, _, _, _⟩ := send_arguments current live
  have mem : before.mem = current.mem := unchanged
  have images : Images p before := entry.images_of_frame packet.masked.copy.resident
    (fun x _ => congrArg (fun (m : Mem) => m.read x) mem)
  have callPC : before.rip = p.base + BitVec.ofNat 64 Callee.sendPacket.site := by
    change (Fragment.send.run current).rip = _
    rw [pos, start, BitVec.add_assoc]
    rfl
  have ready := entry.call_ready images .sendPacket callLive callPC
  have count : (called before p.send).mem.readSize .q (s.regs.rdi + 6792#64) = 63#64 := by
    rw [← packet.count]
    apply read_word_congr
    intro i inside
    let x := s.regs.rdi + 6792#64 + BitVec.ofNat 64 i
    have point : (scratchRegion s).Contains x := by
      change (scratchRegion s).Contains (s.regs.rdi + BitVec.ofNat 64 6792 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.scratch_byte _ (by omega)
    exact (entry.call_scratch saved.sp p.send x point).trans (congrArg (fun (m : Mem) => m.read x) mem)
  have layout := queue_call packet.masked.saved live p.send count
  have full (x : Val) (hit : (p.scope s actual).protected x) (outside : ¬preSendWrites s x) :
      (called before p.send).mem.read x = s.mem.read x := by
    calc
      (called before p.send).mem.read x = before.mem.read x := entry.preSend_call_frame saved.sp _ _ outside
      _ = current.mem.read x := congrArg (fun (m : Mem) => m.read x) mem
      _ = mask.result.mem.read x := packet.frame x outside
      _ = s.mem.read x := mask.frame x hit outside
  have shared (x : Val) (hit : (p.scope s actual).shared x) : (called before p.send).mem.read x = s.mem.read x := by
    have outside : ¬preSendWrites s x := fun w => entry.noAlias x hit (entry.preSend_exclusive w)
    calc
      (called before p.send).mem.read x = before.mem.read x := entry.preSend_call_frame saved.sp _ _ outside
      _ = current.mem.read x := congrArg (fun (m : Mem) => m.read x) mem
      _ = mask.result.mem.read x := packet.frame x outside
      _ = s.mem.read x := mask.shared x hit
  have pointer (x : Val) (hit : (regionSlice (scratchRegion s) 16 8).Contains x) :
      (called before p.send).mem.read x = s.mem.read x :=
    full x (.inr (.inr (.inl (regionSlice_inside _ _ _ entry.scratch
      (by change 24 ≤ 65536; decide) _ hit)))) (entry.pointer_footprint x hit)
  have bytes (x : Val) (hit : (SendNative.queueRegion s actual).Contains x) :
      (called before p.send).mem.read x = s.mem.read x :=
    full x (.inr (.inr (.inr hit))) (entry.queue_footprint x hit)
  have slot (x : Val) (hit : (challengeRegion s).Contains x) :
      (called before p.send).mem.read x = s.mem.read x :=
    shared x (.inr (.inr (.inr (.inr (.inr (.inl hit))))))
  have wire : readBytes (called before p.send).mem (s.regs.rdi + 6800#64) 63 =
      challenge.wireBytes.data.toList.map UInt8.toBitVec := by
    rw [← packet.wire]
    apply readBytes_congr_range
    intro i inside
    let x := s.regs.rdi + 6800#64 + BitVec.ofNat 64 i
    have point : (scratchRegion s).Contains x := by
      change (scratchRegion s).Contains (s.regs.rdi + BitVec.ofNat 64 6800 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.scratch_byte _ (by omega)
    exact (entry.call_scratch saved.sp p.send x point).trans (congrArg (fun (m : Mem) => m.read x) mem)
  let timer := packet.masked.nextTick + (scalarEvents Fragment.send.instructions current).length
  obtain ⟨send⟩ := entry.send_stage env timer ready images saved.sp
    ((middle_df .send current live (.inr (.inr (.inr rfl)))).trans packet.masked.forward)
    layout pointer bytes slot wire
  obtain ⟨_, queue⟩ := SendNative.queue_region layout entry.queue
    (regionSlice_valid _ _ _ entry.scratch (by change 24 ≤ 65536; decide)) pointer bytes
  have used : Discv5.Action.X86_64.used (called before p.send) = Discv5.Action.X86_64.used s := by
    have base : Discv5.Action.X86_64.buffer (called before p.send) = Discv5.Action.X86_64.buffer s :=
      congrArg Discv5.Baseline.Region.base queue
    unfold Discv5.Action.X86_64.used Discv5.Action.X86_64.countField
    rw [base]
    apply congrArg BitVec.toNat
    apply read_word_congr
    intro i inside
    apply bytes
    have fits := entry.queue.fits
    change 24 + Discv5.Action.X86_64.used s ≤ actual at fits
    have point := caller_region_contains_offset (SendNative.queueRegion s actual) entry.queue.valid
      (16 + i) (by change 16 + i < actual; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at point
    exact point
  have spills : Spills s send.result.mem := by
    apply entry.spill_words packet.spills
    intro x hit
    have protectedStack := entry.spill_inside x hit
    have outsideLoan : ¬(Discv5.Action.X86_64.loan (called before p.send)).Contains x := by
      rw [queue]
      exact fun h => entry.stackQueue _ ⟨protectedStack, h⟩
    calc
      send.result.mem.read x = (called before p.send).mem.read x :=
        send.localFrame x (entry.send_local_spill_separate layout x hit) outsideLoan
      _ = before.mem.read x := call_write_footprint entry.stack saved.sp _ x
        (fun h => entry.spill_separate 1424 8 (by decide) x ⟨h, hit⟩)
      _ = current.mem.read x := congrArg (fun (m : Mem) => m.read x) mem
  obtain ⟨_, _, _, fragment⟩ := fragment_schedule (Location.send (original := s)) start live entry.stack entry.scratch
    entry.ownCode entry.relocations packet.masked.copy.resident.caller entry.codeImmutable env packet.masked.nextTick
  have platform := (Fragment.platform .send current live (by intro h; contradiction)).chain send.effect
  refine ⟨⟨send, layout, send.stack.trans saved.sp, spills, platform, fun x hit => ?_, ?_, used, ?_, ?_⟩⟩
  · exact (send.frame x (entry.noAlias x hit)).trans (shared x hit)
  · rwa [entry.queue.capacity]
  · rw [entry.queue.capacity]
    exact bytes
  · intro m held
    obtain ⟨post, first, firstHeld⟩ := fragment m held
    obtain ⟨afterCall, afterSend, second, third, finalHeld⟩ := send.scheduled post firstHeld
    exact ⟨post, afterCall, afterSend, first, second, third, finalHeld⟩

end Discv5.SendWhoareyou.X86_64
