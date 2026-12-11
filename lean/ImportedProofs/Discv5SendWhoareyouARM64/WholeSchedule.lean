import ImportedProofs.Discv5SendWhoareyouARM64.QueueSchedule
import ImportedProofs.Discv5SendWhoareyouARM64.Effects

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported Crypto.AES128CTR.ARM64
open Crypto.Poly1305.ARM64 (LinkedOperation localInstruction)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 8192

theorem wrapper_queue_scope {s child : State} {copy ctr send : Address} {calls : CallWords}
    {actual : Nat} {challenge : Challenge} (entry : Entry s copy ctr send calls challenge actual)
    (a : QueueArguments s child send challenge) (admitted : Discv5.SendPacket.ARM64.Entry actual child) :
    QueueScope child (scope s copy ctr send calls) := by
  let permission := scope s copy ctr send calls
  let act := Discv5.SendPacket.ARM64.actionEntryState child
  have images (region : Region) (h : region ∈ sendCode send) (p) (hp : region.Contains p) :
      permission.protected p := .inl (.inr (.inr (.inr (.inr (.inl ⟨region, h, hp⟩)))))
  have scratch (off width : Nat) (fit : off + width ≤ 65536) (p)
      (h : (regionSlice (scratch s) off width).Contains p) : permission.protected p :=
    .inr (.inr (.inl (regionSlice_inside _ _ _ entry.prep.scratchLoan.valid fit p h)))
  have ownedStack := (enqueue_stack_geometry a entry.prep.stackLoan).1
  have actionStack : Discv5.Action.ARM64.frame act = Discv5.SendPacket.ARM64.actionStack child := by
    change Discv5.Baseline.Region.mk (child.sp - 96#64 - 96#64) 96 =
      Discv5.Baseline.Region.mk (child.sp - 192#64) 96
    rw [BitVec.sub_sub]
    rfl
  have qpc : act.pc = Discv5.SendPacket.ARM64.actionPC child.pc := rfl
  obtain ⟨sameScratch, sameBuffer, sameCapacity, _⟩ := Discv5.SendPacket.ARM64.action_reads admitted
  obtain ⟨buffer, capacity, _⟩ := queue_fields a entry.queue
  have packetLength : Discv5.SendPacket.ARM64.packetLength child = 63 := by
    change (child.mem.read64 (packetList (child.readReg64 .x0) + 16#64)).toNat = 63
    rw [a.scratchPtr, a.packetCount]
    rfl
  refine ⟨?_, ?_, ?_, ?_, fun p h => .inl (ownedStack p (.inl h)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p h
    change (⟨child.pc, 136⟩ : Region).Contains p at h
    rw [a.targetPC] at h
    exact images _ (by simp [sendCode]) p h
  · intro p h
    change (⟨act.pc, 140⟩ : Region).Contains p at h
    rw [qpc, a.targetPC] at h
    exact images _ (by simp [sendCode]) p h
  · intro p h
    change (⟨Discv5.Action.ARM64.childBase act.pc, 40⟩ : Region).Contains p at h
    rw [qpc, a.targetPC] at h
    exact images _ (by simp [sendCode]) p h
  · intro p h
    change (⟨Discv5.SendPacket.ARM64.copyPC child.pc, 48⟩ : Region).Contains p at h
    rw [a.targetPC] at h
    exact images _ (by simp [sendCode]) p h
  · intro p h
    rw [actionStack] at h
    exact .inl (ownedStack p (.inr h))
  · intro p h
    change (⟨child.readReg64 .x0 + 6776#64 + 16#64, 8⟩ : Region).Contains p at h
    rw [a.scratchPtr, BitVec.add_assoc] at h
    exact scratch 6792 8 (by decide) p h
  · intro p h
    change (⟨Discv5.Action.ARM64.scratchField act, 8⟩ : Region).Contains p at h
    rw [sameScratch, Discv5.Action.ARM64.scratchField, a.scratchPtr] at h
    exact scratch 16 8 (by decide) p h
  · intro p h
    change (⟨child.readReg64 .x1, 32⟩ : Region).Contains p at h
    rw [a.endpointPtr] at h
    have inSlot := regionSlice_inside (slot s) 32 32 entry.prep.challengeLoan.valid (by change 32 + 32 ≤ 136; decide) p h
    exact .inl (.inr (.inr (.inr (.inr (.inr inSlot)))))
  · intro p h
    change (⟨child.readReg64 .x0 + 6776#64 + 24#64, Discv5.SendPacket.ARM64.packetLength child⟩ :
      Region).Contains p at h
    rw [a.scratchPtr, packetLength, BitVec.add_assoc] at h
    exact scratch 6800 63 (by decide) p h
  · intro p h
    change (⟨Discv5.Action.ARM64.buffer act, Discv5.Action.ARM64.capacity act⟩ : Region).Contains p at h
    rw [sameBuffer, sameCapacity, buffer, capacity] at h
    exact .inr (.inr h)
  · intro fit p h
    unfold Discv5.SendPacket.ARM64.Fits at fit
    rw [packetLength, capacity, (queue_fields a entry.queue).2.2] at fit
    exact .inr (.inr ((published_in_buffer a entry.queue fit).1 p h))

theorem wrapper_queue_images {s child : State} {copy ctr send : Address} {calls : CallWords}
    {challenge : Challenge} (a : QueueArguments s child send challenge) :
    QueueImages child (LinkedImages s copy ctr send calls) := by
  constructor
  · rw [a.targetPC]; exact .inr (.inr (.inr (.inl rfl)))
  · rw [a.targetPC]; exact .inr (.inr (.inr (.inr (.inl rfl))))
  · rw [a.targetPC]; exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  · rw [a.targetPC]; exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))

private theorem admitted_return : ∀ op ∈ [Instr.ret Reg.lr], LinkedOperation op := by
  intro op hit
  rw [List.mem_singleton] at hit
  rw [hit]
  exact .localStep (by decide +kernel)

theorem scheduled_whole {s final : State} {copy ctr send : Address} {calls : CallWords}
    {actual : Nat} {challenge : Challenge} {trace : Transcript} {mid : Boundaries}
    (entry : Entry s copy ctr send calls challenge actual)
    (ran : Executes s final copy ctr send calls trace mid)
    (admitted : CallsAdmitted s copy send actual mid) (facts : PhaseFacts s ctr challenge trace mid)
    (env : BorrowEnvironment (scope s copy ctr send calls) (fun _ => True)) :
    ∃ out, ∃ events : List InstructionObservation, Interleaved (LinkedImages s copy ctr send calls) env 0 s events out ∧
      CPUProjection final = CPUProjection out ∧ SameCellsOn (scope s copy ctr send calls).protected final.mem out.mem ∧
      events.length = trace.length ∧ RegisterFrame platformReserved s final := by
  let own := program calls s.pc
  let permission := scope s copy ctr send calls
  let images := LinkedImages s copy ctr send calls
  have exec (p) (h : Within own.base own.code.length p) : permission.shared p := .inl h
  have stackLoan (p) (h : (stack s).Contains p) : permission.exclusive p := .inl h
  have ownImage : images own := .inl rfl
  have args := queueArgs (target := send) facts.packet
  have queueScope := wrapper_queue_scope entry args admitted.queue
  have queueImages : QueueImages (mid.queue send) images := wrapper_queue_images args
  obtain ⟨q, prefixTrace, front, qCPU, qCells, prefixLength⟩ := scheduled_prefix entry ran admitted facts env
  obtain ⟨r, queueTrace, queue, queueLength, rCPU, rCells, queueFrame⟩ :=
    schedule_queue admitted.queue ran.send env queueImages queueScope front.finishTick q qCPU qCells
  have enqueued := front.append queue
  have epilogue := ran.restore.append ran.returnStep
  have allowed (op) (h : op ∈ Fragment.restore.operations ++ [Instr.ret Reg.lr]) : LinkedOperation op := by
    rcases List.mem_append.mp h with h | h
    · exact admitted_fragment .restore op h
    · exact admitted_return op h
  have access := epilogue_accesses entry.prep.stackLoan facts.restore ran.restore ran.returnStep exec stackLoan
  obtain ⟨out, tail, oCPU, oCells⟩ :=
    schedule_fragment epilogue env allowed access enqueued.finishTick r rCPU rCells
  refine ⟨out, _, enqueued.append (tail.interleaved ownImage), oCPU, oCells, ?_, execution_platform ran admitted queueFrame.platform⟩
  simp only [Transcript.length, Transcript.wrapper, Transcript.prefixLength, List.length_append, prefixLength, queueLength]
  omega

end Discv5.SendWhoareyou.ARM64
