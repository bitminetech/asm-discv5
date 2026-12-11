import ImportedProofs.Discv5SendWhoareyouARM64.Finish

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrNativeRun wrapperSuccessBudget wrapperScope)

set_option maxRecDepth 8192

structure Transcript where
  headerSetup : List InstructionObservation
  headerBL : List InstructionObservation
  headerCopy : List Discv5.Copy.ARM64.Observation
  maskSetup : List InstructionObservation
  maskBL : List InstructionObservation
  aes : List InstructionObservation
  ivSetup : List InstructionObservation
  ivBL : List InstructionObservation
  ivCopy : List Discv5.Copy.ARM64.Observation
  packetSetup : List InstructionObservation
  packetBL : List InstructionObservation
  packetCopy : List Discv5.Copy.ARM64.Observation
  sendSetup : List InstructionObservation
  sendBL : List InstructionObservation
  send : Discv5.SendPacket.ARM64.Transcript
  restore : List InstructionObservation
  returnStep : List InstructionObservation

def Transcript.wrapper (trace : Transcript) : List InstructionObservation :=
  trace.headerSetup ++ trace.headerBL ++ trace.maskSetup ++ trace.maskBL ++
    trace.ivSetup ++ trace.ivBL ++ trace.packetSetup ++ trace.packetBL ++
    trace.sendSetup ++ trace.sendBL ++ trace.restore ++ trace.returnStep

def Transcript.length (trace : Transcript) : Nat :=
  trace.wrapper.length + trace.headerCopy.length + trace.aes.length + trace.ivCopy.length +
    trace.packetCopy.length + trace.send.length

structure Boundaries where
  afterHeader : State
  afterMask : State
  afterIV : State
  afterPacket : State
  queued : State

def Boundaries.mask (mid : Boundaries) (ctr : Address) : State :=
  called (maskPrepared mid.afterHeader) (CtrRoutine.wrapper.address ctr)

def Boundaries.queue (mid : Boundaries) (send : Address) : State :=
  called (sendPrepared mid.afterPacket) send

/-- The wrapper retires its actual instructions and each callee follows its own
native execution relation. The intermediate states are the call boundaries. -/
structure Executes (s t : State) (copy ctr send : Address) (calls : CallWords)
    (trace : Transcript) (mid : Boundaries) : Prop where
  headerSetup : Replay (program calls s.pc) s Fragment.prepareHeader.operations trace.headerSetup (headerPrepared s)
  headerBL : Replay (program calls s.pc) (headerPrepared s)
    [.bl (Callee.copyHeader.displacement s.pc copy (CtrRoutine.wrapper.address ctr) send)]
    trace.headerBL (called (headerPrepared s) copy)
  headerCopy : Discv5.Copy.ARM64.Completed (called (headerPrepared s) copy) mid.afterHeader trace.headerCopy
  maskSetup : Replay (program calls s.pc) mid.afterHeader Fragment.prepareMask.operations trace.maskSetup
    (maskPrepared mid.afterHeader)
  maskBL : Replay (program calls s.pc) (maskPrepared mid.afterHeader)
    [.bl (Callee.maskHeader.displacement s.pc copy (CtrRoutine.wrapper.address ctr) send)] trace.maskBL (mid.mask ctr)
  aes : CtrNativeRun ctr (mid.mask ctr) trace.aes mid.afterMask
  aesReturn : mid.afterMask.pc = s.pc + 128#64
  ivSetup : Replay (program calls s.pc) mid.afterMask Fragment.prepareIV.operations trace.ivSetup (ivPrepared mid.afterMask)
  ivBL : Replay (program calls s.pc) (ivPrepared mid.afterMask)
    [.bl (Callee.copyIV.displacement s.pc copy (CtrRoutine.wrapper.address ctr) send)]
    trace.ivBL (called (ivPrepared mid.afterMask) copy)
  ivCopy : Discv5.Copy.ARM64.Completed (called (ivPrepared mid.afterMask) copy) mid.afterIV trace.ivCopy
  packetSetup : Replay (program calls s.pc) mid.afterIV Fragment.prepareMasked.operations trace.packetSetup
    (maskedPrepared mid.afterIV)
  packetBL : Replay (program calls s.pc) (maskedPrepared mid.afterIV)
    [.bl (Callee.copyMasked.displacement s.pc copy (CtrRoutine.wrapper.address ctr) send)]
    trace.packetBL (called (maskedPrepared mid.afterIV) copy)
  packetCopy : Discv5.Copy.ARM64.Completed (called (maskedPrepared mid.afterIV) copy) mid.afterPacket trace.packetCopy
  sendSetup : Replay (program calls s.pc) mid.afterPacket Fragment.prepareSend.operations trace.sendSetup (sendPrepared mid.afterPacket)
  sendBL : Replay (program calls s.pc) (sendPrepared mid.afterPacket)
    [.bl (Callee.enqueue.displacement s.pc copy (CtrRoutine.wrapper.address ctr) send)] trace.sendBL (mid.queue send)
  send : Discv5.SendPacket.ARM64.Completed (mid.queue send) mid.queued trace.send
  restore : Replay (program calls s.pc) mid.queued Fragment.restore.operations trace.restore
    (Discv5.Reseed.ARM64.restoreState mid.queued 96#64)
  returnStep : Replay (program calls s.pc) (Discv5.Reseed.ARM64.restoreState mid.queued 96#64)
    [.ret .lr] trace.returnStep t

def Serial (s t : State) (copy ctr send : Address) (calls : CallWords) (trace : Transcript) : Prop :=
  ∃ mid, Executes s t copy ctr send calls trace mid

structure CallsAdmitted (s : State) (copy send : Address) (actual : Nat) (mid : Boundaries) : Prop where
  header : Discv5.Copy.ARM64.Entry (called (headerPrepared s) copy)
  iv : Discv5.Copy.ARM64.Entry (called (ivPrepared mid.afterMask) copy)
  packet : Discv5.Copy.ARM64.Entry (called (maskedPrepared mid.afterIV) copy)
  queue : Discv5.SendPacket.ARM64.Entry actual (mid.queue send)

def stepBound : Nat := 57 + (5 * 47 + 4) + wrapperSuccessBudget 47 + (5 * 16 + 4) + (5 * 47 + 4) + 900

private theorem wrapper_count {s t : State} {copy ctr send : Address} {calls : CallWords}
    {trace : Transcript} {mid : Boundaries} (ran : Executes s t copy ctr send calls trace mid) :
    trace.wrapper.length = 57 := by
  simp only [Transcript.wrapper, List.length_append, ran.headerSetup.event_count, ran.headerBL.event_count,
    ran.maskSetup.event_count, ran.maskBL.event_count, ran.ivSetup.event_count, ran.ivBL.event_count,
    ran.packetSetup.event_count, ran.packetBL.event_count, ran.sendSetup.event_count, ran.sendBL.event_count,
    ran.restore.event_count, ran.returnStep.event_count]
  simp only [List.length_cons, List.length_nil]
  decide +kernel

private theorem copy_bound {s t : State} {events : List Discv5.Copy.ARM64.Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (ran : Discv5.Copy.ARM64.Completed s t events) :
    events.length ≤ 5 * Discv5.Copy.ARM64.size s + 4 := by
  obtain ⟨_, trace, _, _, _, bound, unique, _⟩ := _root_.ARM64.discv5_copy.equal.termination s entry
  rw [(unique _ _ ran).2]
  exact bound

structure PhaseFacts (s : State) (ctr : Address) (challenge : Challenge) (trace : Transcript)
    (mid : Boundaries) : Prop where
  header : HeaderArguments s mid.afterHeader
  aesEntry : ∃ mask : MaskEntry ctr, mask.cpu = mid.mask ctr ∧ MaskPrepared mask challenge
  aesAccess : ∀ event ∈ trace.aes, CallAccess (wrapperScope ctr (mid.mask ctr) 72 72) (observedAccessEvent event)
  mask : MaskExit s mid.afterMask challenge
  packet : PacketCopiesExit s mid.afterPacket challenge
  restore : RestoreReady s mid.queued

/-- The architectural context saved in the wrapper's explicit stack frame. -/
def SavedABI (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
    ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

theorem serial_execution {s : State} {copy ctr send : Address} {calls : CallWords}
    {challenge : Challenge} {actual : Nat} (entry : Entry s copy ctr send calls challenge actual) :
    ∃ final trace mid, Executes s final copy ctr send calls trace mid ∧ CallsAdmitted s copy send actual mid ∧
      Result s final challenge ∧ SavedABI s final ∧ trace.length ≤ stepBound ∧
      PhaseFacts s ctr challenge trace mid := by
  obtain ⟨afterHeader, headerSetup, headerBL, headerCopy, maskSetup, maskBL, mask, r₁, r₂, r₃, r₄, r₅,
    call, headerArgs, ready, headerEntry⟩ := prefix_execution entry.prep
  obtain ⟨afterMask, aesTrace, r₆, masked, aesBudget, aesAccess⟩ := masked_exit headerArgs entry.prep.stackLoan entry.prep.scratchLoan
    entry.prep.scratchStack call ready
  obtain ⟨afterIV, afterPacket, ivSetup, ivBL, ivCopy, packetSetup, packetBL, packetCopy, r₇, r₈, r₉, r₁₀,
    r₁₁, r₁₂, copied, ivEntry, packetEntry⟩ :=
    packet_copies entry.prep masked entry.afterIVOutside entry.afterMaskedOutside
  obtain ⟨queued, final, sendSetup, sendBL, sendTrace, restoreTrace, returnTrace, r₁₃, r₁₄, r₁₅, r₁₆,
    r₁₇, output, pc, sp, status, saved, queueEntry, queueBudget, restoreReady⟩ := enqueue_restore entry copied
  let trace : Transcript := ⟨headerSetup, headerBL, headerCopy, maskSetup, maskBL, aesTrace,
    ivSetup, ivBL, ivCopy, packetSetup, packetBL, packetCopy, sendSetup, sendBL, sendTrace, restoreTrace, returnTrace⟩
  let mid : Boundaries := ⟨afterHeader, afterMask, afterIV, afterPacket, queued⟩
  unfold MaskEntry.scope at aesAccess
  rw [call] at r₅ r₆ aesAccess
  have ran : Executes s final copy ctr send calls trace mid :=
    ⟨r₁, r₂, r₃, r₄, r₅, r₆, masked.pc, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅, r₁₆, r₁₇⟩
  have h := copy_bound headerEntry r₃
  have i := copy_bound ivEntry r₉
  have p := copy_bound packetEntry r₁₂
  have length_h : Discv5.Copy.ARM64.size (called (headerPrepared s) copy) = 47 := (header_args s copy).2.2.2.2.2.2.1
  have length_i : Discv5.Copy.ARM64.size (called (ivPrepared afterMask) copy) = 16 := (iv_args afterMask copy).2.2.2.2.2.2.1
  have length_p : Discv5.Copy.ARM64.size (called (maskedPrepared afterIV) copy) = 47 := (masked_args afterIV copy).2.2.2.2.2.2.2.1
  rw [length_h] at h
  rw [length_i] at i
  rw [length_p] at p
  refine ⟨final, trace, mid, ran, ⟨headerEntry, ivEntry, packetEntry, queueEntry⟩,
    output, ⟨pc, sp, status, saved⟩, ?_, ⟨headerArgs, ⟨mask, call, ready⟩, aesAccess, masked, copied, restoreReady⟩⟩
  unfold Transcript.length stepBound
  rw [wrapper_count ran]
  change 57 + headerCopy.length + aesTrace.length + ivCopy.length + packetCopy.length + sendTrace.length ≤ _
  omega

end Discv5.SendWhoareyou.ARM64
