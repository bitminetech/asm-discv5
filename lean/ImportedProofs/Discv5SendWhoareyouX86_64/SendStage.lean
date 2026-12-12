import ImportedProofs.Discv5SendWhoareyouX86_64.SendReady

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64

structure SendStage (p : Program) (scope : BorrowScope) (env : Environment scope)
    (tick : Nat) (pre : Cpu) (challenge : Challenge) where
  result : Cpu
  transcript : Discv5.SendPacket.X86_64.Transcript
  chunks : List SendPath.Trace
  exactChunks : chunks = SendPlan.packetChunks transcript
  certified : ∀ actual, Discv5.Action.X86_64.capacity (called pre p.send) = actual →
    ∃ g, Discv5.SendPacket.X86_64.Entry g actual (called pre p.send) ∧
    Discv5.SendPacket.X86_64.Completed (called pre p.send) result transcript
  continuation : Discv5.SendPacket.X86_64.continuation (called pre p.send) = Callee.sendPacket.resume p.base
  total : (chunks.map SendPath.Trace.length).sum = transcript.length
  resident : Images p result
  cost : transcript.length ≤ 2740
  live : result.ms = none
  resume : result.rip = Callee.sendPacket.resume p.base
  stack : result.regs.rsp = pre.regs.rsp
  saved : ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → result.regs.get r = pre.regs.get r
  effect : PlatformEffects pre result
  action : Discv5.SendPacket.X86_64.Result (called pre p.send) result challenge.destination challenge.padding challenge.wireBytes
  localFrame : ∀ x, ¬Discv5.SendPacket.X86_64.LocalWrite (called pre p.send) x →
    ¬(Discv5.Action.X86_64.loan (called pre p.send)).Contains x →
    result.mem.read x = (called pre p.send).mem.read x
  frame : ∀ x, ¬scope.exclusive x → result.mem.read x = (called pre p.send).mem.read x
  scheduled : ∀ mem, KeepsBorrowed scope pre.mem.read mem.read →
    ∃ afterCall finalMem,
      Scheduled p.base p.words env tick {pre with mem := mem}
        [CallEvent .sendPacket p.base p.copy p.ctr p.send pre] {called pre p.send with mem := afterCall} ∧
      SendPath.Scheduled env p.send (tick + 1) {called pre p.send with mem := afterCall} chunks
        {result with mem := finalMem} ∧ KeepsBorrowed scope result.mem.read finalMem.read

theorem send_frame {g : Discv5.SendPacket.X86_64.Grants} {actual : Nat} {original s out : Cpu}
    {challenge : Challenge} (entry : Discv5.SendPacket.X86_64.Entry g actual s)
    (layout : SendLayout original s)
    (result : Discv5.SendPacket.X86_64.Result s out challenge.destination challenge.padding challenge.wireBytes) :
    ∀ x, ¬Discv5.SendPacket.X86_64.LocalWrite s x → ¬(Discv5.Action.X86_64.loan s).Contains x →
      out.mem.read x = s.mem.read x := by
  intro x localWrite loan
  unfold Discv5.SendPacket.X86_64.Result at result
  unfold Discv5.SendPacket.reference at result
  by_cases fits : Discv5.SendPacket.X86_64.Fits s
  · have room := fits
    unfold Discv5.SendPacket.X86_64.Fits at room
    rw [layout.length] at room
    have size : challenge.wireBytes.size = 63 := wire_size challenge
    rw [← size] at room
    rw [Discv5.Action.reference_fits room, Option.map_some] at result
    exact result.2 x localWrite
      (fun hit => loan (Discv5.SendPacket.X86_64.action_in_loan entry fits x hit))
      (fun hit => loan (Discv5.SendPacket.X86_64.count_in_loan entry x hit))
  · unfold Discv5.SendPacket.X86_64.Fits at fits
    have room := Nat.lt_of_not_ge fits
    rw [layout.length, ← wire_size challenge] at room
    rw [Discv5.Action.reference_short room, Option.map_none] at result
    exact result x localWrite

theorem Entry.send_stage {p : Program} {a : Authority} {actual : Nat} {s before : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (env : Environment (p.scope s actual)) (tick : Nat)
    (call : CallEntry .sendPacket p.base p.copy p.ctr p.send p.words before)
    (images : Images p before) (sp : before.regs.rsp = s.regs.rsp - 56#64)
    (forward : before.flags.df = false)
    (layout : SendLayout s (called before p.send))
    (pointer : ∀ x, (Crypto.HMACSHA256.regionSlice (scratchRegion s) 16 8).Contains x →
      (called before p.send).mem.read x = s.mem.read x)
    (bytes : ∀ x, (SendNative.queueRegion s actual).Contains x → (called before p.send).mem.read x = s.mem.read x)
    (slot : ∀ x, (challengeRegion s).Contains x → (called before p.send).mem.read x = s.mem.read x)
    (wire : Discv5.Copy.X86_64.readBytes (called before p.send).mem (s.regs.rdi + 6800#64) 63 =
      challenge.wireBytes.data.toList.map UInt8.toBitVec) :
    Nonempty (SendStage p (p.scope s actual) env tick before challenge) := by
  have resident := entry.called_images images sp p.send
  have back : Discv5.SendPacket.X86_64.continuation (called before p.send) = Callee.sendPacket.resume p.base :=
    call.continuation
  have ready := entry.send_ready layout (rfl : (called before p.send).rip = p.send)
    call.live forward resident pointer bytes back
  have input := send_inputs entry.challenge layout slot wire
  obtain ⟨out, transcript, _, ran, bound, result, live, resume, stack, saved⟩ :=
    send_child call ready input
  have safe : SendPlan.Code (p.scope s actual) (called before p.send).rip := entry.child_code
  obtain ⟨plan, count⟩ := SendPlan.packet_plan ready safe ran
  have ef : PlatformEffects before out := _root_.X86_64.discv5_send_packet.equal.effects _ _ (called before p.send) _ _ ready ran
  have outImages : Images p out := entry.images_of_frame resident
    (fun x hit => plan.frame x (entry.noAlias x hit))
  refine ⟨⟨out, transcript, SendPlan.packetChunks transcript, rfl, ?_, back, count, outImages, bound, live, resume, stack, saved, ef,
    result, ?_, plan.frame, ?_⟩⟩
  · intro cap same
    have original := ready.capacityHeader
    obtain rfl := original.symm.trans same
    exact ⟨_, ready, ran⟩
  · exact send_frame ready layout result
  · intro mem held
    obtain ⟨afterCall, first, callHeld⟩ := call_schedule call sp entry.stack entry.ownCode env tick mem held
    obtain ⟨finalMem, second, finalHeld⟩ := plan.schedule env (tick + 1) afterCall callHeld
    exact ⟨afterCall, finalMem, first, second, finalHeld⟩

end Discv5.SendWhoareyou.X86_64
