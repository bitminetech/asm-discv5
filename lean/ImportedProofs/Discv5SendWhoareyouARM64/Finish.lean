import ImportedProofs.Discv5SendWhoareyouARM64.Queue

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset codeLoaded_iff)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
open Crypto.AES128CTR.ARM64 (CtrRoutine)
open Discv5.Copy.ARM64 (Within continuation)
open Discv5.Reseed.ARM64 (codeLoaded_through_cells)

set_option maxRecDepth 8192

structure Entry (s : State) (copy ctr send : Address) (calls : CallWords) (challenge : Challenge) (actual : Nat) : Prop where
  prep : PrefixEntry s copy ctr send calls challenge
  queue : QueueLoan s actual
  sendCode : QueueCode s send
  afterIVOutside : ¬ Within copy 48 (s.pc + 176#64)
  afterMaskedOutside : ¬ Within copy 48 (s.pc + 188#64)
  wrapperOffQueue : ∀ p, Within (program calls s.pc).base (program calls s.pc).code.length p →
    ¬ (actionBuffer s).Contains p

abbrev QueueResult (initial child final : State) (challenge : Challenge) : Prop :=
  match reference (Discv5.Action.ARM64.capacity initial) (Discv5.Action.ARM64.used initial) challenge with
  | none => ∀ a, ¬ Discv5.SendPacket.ARM64.LocalWrite child a → final.mem.cells a = child.mem.cells a
  | some record => Discv5.SendPacket.ARM64.Published child record final ∧
      ∀ a, ¬ Discv5.SendPacket.ARM64.LocalWrite child a →
        ¬ (Discv5.SendPacket.ARM64.actionBytes child).Contains a →
        ¬ (Discv5.SendPacket.ARM64.usedWord child).Contains a → final.mem.cells a = child.mem.cells a

def actionRecord (s : State) : Discv5.Baseline.Region :=
  ⟨Discv5.Action.ARM64.output s, 120⟩

def actionCount (s : State) : Discv5.Baseline.Region :=
  ⟨Discv5.Action.ARM64.countField s, 8⟩

def Published (s : State) (record : Discv5.SendPacket.Send) (out : State) : Prop :=
  out.mem.read64 (actionCount s).base = BitVec.ofNat 64 record.reservation.usedAfter ∧
  (∀ i < Discv5.SendPacket.endpointOffset, out.mem.read8 ((actionRecord s).base + BitVec.ofNat 64 i) =
    record.reservation.byte i) ∧
  (∀ i : Fin 32, out.mem.read8 ((actionRecord s).base + BitVec.ofNat 64 (Discv5.SendPacket.endpointOffset + i.val)) =
    Discv5.SendPacket.endpointBytes record.destination record.padding i) ∧
  out.mem.read64 ((actionRecord s).base + BitVec.ofNat 64 Discv5.SendPacket.lengthOffset) =
    BitVec.ofNat 64 record.packet.size ∧
  (∀ i < record.packet.size, out.mem.read8 ((actionRecord s).base + BitVec.ofNat 64 (Discv5.SendPacket.dataOffset + i)) =
    record.packet[i]!.toBitVec) ∧
  (∀ i, Discv5.SendPacket.dataOffset + record.packet.size ≤ i → i < Discv5.SendPacket.length record.packet.size →
    out.mem.read8 ((actionRecord s).base + BitVec.ofNat 64 i) = 0)

def OutsideLocals (s : State) (p : Address) : Prop :=
  ¬ (stack s).Contains p ∧ ¬ (scratch s).Contains p

def Result (s out : State) (challenge : Challenge) : Prop :=
  match reference (Discv5.Action.ARM64.capacity s) (Discv5.Action.ARM64.used s) challenge with
  | none => ∀ p, OutsideLocals s p → out.mem.cells p = s.mem.cells p
  | some record => Published s record out ∧
      ∀ p, OutsideLocals s p → ¬ (actionRecord s).Contains p → ¬ (actionCount s).Contains p →
        out.mem.cells p = s.mem.cells p

theorem queueArgs {s before : State} {target : Address} {challenge : Challenge}
    (prepared : PacketCopiesExit s before challenge) : QueueArguments s (called (sendPrepared before) target) target challenge := by
  obtain ⟨pc, live, sp, mem, ret, scratch, endpoint⟩ := enqueue_args before target
  have link : continuation (called (sendPrepared before) target) = s.pc + 200#64 := by
    rw [ret, prepared.pc, BitVec.add_assoc]
    rfl
  exact ⟨pc, link, sp.trans prepared.sp, scratch.trans prepared.scratchReg, by rw [endpoint, prepared.slotReg],
    live.trans prepared.live, mem ▸ prepared.count, mem ▸ prepared.packet,
    ⟨prepared.memory.stable, prepared.memory.scratchPrefix, prepared.memory.reads, prepared.memory.writes,
      prepared.memory.frame⟩⟩

theorem enqueue_stack_geometry {s child : State} {target : Address} {challenge : Challenge}
    (a : QueueArguments s child target challenge) (loan : StackLoan s) :
    (∀ p, Discv5.SendPacket.ARM64.LocalWrite child p → (stack s).Contains p) ∧
      (∀ p, Within (s.sp - 96#64) 96 p → ¬ Discv5.SendPacket.ARM64.LocalWrite child p) := by
  have top : regionSlice (stack s) 1424 96 = stackRegion s.sp 96 := stackRegion_slice s.sp 1520 1424 96 (by decide)
  have valid : (stack s).Valid := stackRegion_valid _ _ loan.available
  have word1 : ∀ p, (Discv5.SendPacket.ARM64.stack child).Contains p ↔ (regionSlice (stack s) 1328 96).Contains p := by
    intro p
    unfold stack
    rw [stackRegion_slice s.sp 1520 1328 96 (by decide)]
    unfold Discv5.SendPacket.ARM64.stack Discv5.Baseline.Region.Contains
    simp only [a.sp, BitVec.sub_sub]
    rfl
  have word2 : ∀ p, (Discv5.SendPacket.ARM64.actionStack child).Contains p ↔ (regionSlice (stack s) 1232 96).Contains p := by
    intro p
    unfold stack
    rw [stackRegion_slice s.sp 1520 1232 96 (by decide)]
    unfold Discv5.SendPacket.ARM64.actionStack Discv5.Baseline.Region.Contains
    simp only [a.sp, BitVec.sub_sub]
    rfl
  refine ⟨?_, ?_⟩
  · rintro p (h | h)
    · exact regionSlice_inside _ _ _ valid (by change 1328 + 96 ≤ 1520; decide) p ((word1 p).mp h)
    · exact regionSlice_inside _ _ _ valid (by change 1232 + 96 ≤ 1520; decide) p ((word2 p).mp h)
  · intro p h
    have topStack : (regionSlice (stack s) 1424 96).Contains p := by
      rw [top]
      exact (contains_iff_within _ (stackRegion_valid _ _ (by have := loan.available; omega)) _).mpr h
    rintro (write | write)
    · exact Crypto.HMACSHA256.regionSlices_disjoint (stack s) 1328 96 1424 96 valid
        (by decide) (by change 1424 + 96 ≤ 1520; decide) p ⟨(word1 p).mp write, topStack⟩
    · exact Crypto.HMACSHA256.regionSlices_disjoint (stack s) 1232 96 1424 96 valid
        (by decide) (by change 1424 + 96 ≤ 1520; decide) p ⟨(word2 p).mp write, topStack⟩

theorem published_in_buffer {s child : State} {target : Address} {actual : Nat} {challenge : Challenge}
    (a : QueueArguments s child target challenge) (queue : QueueLoan s actual)
    (fits : 120 ≤ Discv5.Action.ARM64.capacity s - Discv5.Action.bufferHeader - Discv5.Action.ARM64.used s) :
    (∀ p, (Discv5.SendPacket.ARM64.actionBytes child).Contains p → (actionBuffer s).Contains p) ∧
      (∀ p, (Discv5.SendPacket.ARM64.usedWord child).Contains p → (actionBuffer s).Contains p) := by
  obtain ⟨buffer, capacity, used⟩ := queue_fields a queue
  have n : Discv5.SendPacket.ARM64.packetLength child = 63 := by
    change (child.mem.read64 (packetList (child.readReg64 .x0) + 16#64)).toNat = 63
    rw [a.scratchPtr, a.packetCount]
    rfl
  have lower := queue.usedFits
  rw [← queue.capacity] at lower
  have bytes : Discv5.Action.bufferHeader + Discv5.Action.ARM64.used s + 120 ≤ Discv5.Action.ARM64.capacity s := by
    omega
  refine ⟨?_, ?_⟩
  · intro p h
    unfold Discv5.SendPacket.ARM64.actionBytes Discv5.Action.ARM64.output at h
    rw [n, buffer, used] at h
    have same : (regionSlice (actionBuffer s) (Discv5.Action.bufferHeader + Discv5.Action.ARM64.used s) 120).Contains p := h
    exact regionSlice_inside _ _ _ queue.valid bytes p same
  · intro p h
    unfold Discv5.SendPacket.ARM64.usedWord Discv5.Action.ARM64.countField at h
    rw [buffer] at h
    have same : (regionSlice (actionBuffer s) 16 8).Contains p := h
    exact regionSlice_inside _ _ _ queue.valid (by change 16 + 8 ≤ Discv5.Action.ARM64.capacity s; omega) p same

private theorem queue_frame {s child out : State} {target : Address} {challenge : Challenge} {actual : Nat}
    (a : QueueArguments s child target challenge) (loan : QueueLoan s actual)
    (result : QueueResult s child out challenge) (p : Address)
    (offStack : ¬ Discv5.SendPacket.ARM64.LocalWrite child p) (remote : ¬ (actionBuffer s).Contains p) :
    out.mem.cells p = child.mem.cells p := by
  unfold QueueResult at result
  by_cases enough : 120 ≤ Discv5.Action.ARM64.capacity s - Discv5.Action.bufferHeader - Discv5.Action.ARM64.used s
  · rw [reference_fits _ _ _ enough] at result
    have bounds := published_in_buffer a loan enough
    exact result.2 p offStack (fun h => remote (bounds.1 p h)) (fun h => remote (bounds.2 p h))
  · rw [reference_short _ _ _ (Nat.lt_of_not_ge enough)] at result
    exact result p offStack

private theorem root_result {s child out : State} {target : Address} {challenge : Challenge} {actual : Nat}
    (a : QueueArguments s child target challenge) (stackLoan : StackLoan s) (loan : QueueLoan s actual)
    (result : QueueResult s child out challenge) : Result s out challenge := by
  have writes := (enqueue_stack_geometry a stackLoan).1
  obtain ⟨buffer, _, used⟩ := queue_fields a loan
  have n : Discv5.SendPacket.ARM64.packetLength child = 63 := by
    change (child.mem.read64 (packetList (child.readReg64 .x0) + 16#64)).toNat = 63
    rw [a.scratchPtr, a.packetCount]
    rfl
  have recordAddress : Discv5.SendPacket.ARM64.actionBytes child = actionRecord s := by
    unfold Discv5.SendPacket.ARM64.actionBytes actionRecord Discv5.Action.ARM64.output
    rw [n, buffer, used]
    rfl
  have countAddress : Discv5.SendPacket.ARM64.usedWord child = actionCount s := by
    unfold Discv5.SendPacket.ARM64.usedWord actionCount Discv5.Action.ARM64.countField
    rw [buffer]
  unfold Result QueueResult at *
  cases selected : reference (Discv5.Action.ARM64.capacity s) (Discv5.Action.ARM64.used s) challenge <;>
    simp only [selected] at result ⊢
  · intro p off
    exact (result p (fun h => off.1 (writes p h))).trans (a.memory.stable p off.1 off.2)
  · obtain ⟨published, outside⟩ := result
    unfold Discv5.SendPacket.ARM64.Published at published
    rw [recordAddress, countAddress] at published
    refine ⟨published, fun p off r c => ?_⟩
    rw [← recordAddress] at r
    rw [← countAddress] at c
    exact (outside p (fun h => off.1 (writes p h)) r c).trans (a.memory.stable p off.1 off.2)

structure RestoreReady (s queued : State) : Prop where
  stack : queued.sp = s.sp - 96#64
  aligned : queued.spAligned = true
  read : ∀ i : Fin 12, queued.mem.canRead (queued.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem enqueue_restore {s before : State} {copy ctr send : Address} {calls : CallWords}
    {challenge : Challenge} {actual : Nat} (entry : Entry s copy ctr send calls challenge actual)
    (prepared : PacketCopiesExit s before challenge) :
    ∃ queued restored sendSetup sendBL sendTrace restoreTrace returnTrace,
      Replay (program calls s.pc) before Fragment.prepareSend.operations sendSetup (sendPrepared before) ∧
      Replay (program calls s.pc) (sendPrepared before) [.bl (Callee.enqueue.displacement s.pc copy
        (CtrRoutine.wrapper.address ctr) send)] sendBL (called (sendPrepared before) send) ∧
      Discv5.SendPacket.ARM64.Completed (called (sendPrepared before) send) queued sendTrace ∧
      Replay (program calls s.pc) queued Fragment.restore.operations restoreTrace
        (Discv5.Reseed.ARM64.restoreState queued 96#64) ∧
      Replay (program calls s.pc) (Discv5.Reseed.ARM64.restoreState queued 96#64) [.ret .lr] returnTrace restored ∧
      Result s restored challenge ∧ restored.pc = s.readReg64 .lr ∧
      restored.sp = s.sp ∧ restored.status = .Running ∧
      (∀ i : Fin 12, restored.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      Discv5.SendPacket.ARM64.Entry actual (called (sendPrepared before) send) ∧
      sendTrace.length ≤ 900 ∧ RestoreReady s queued := by
  let child := called (sendPrepared before) send
  have a := queueArgs (target := send) prepared
  have preparedCode : (program calls s.pc).CodeLoaded before.mem := prepared.memory.code entry.prep.own
  have sendLive : (sendPrepared before).status = .Running := (enqueue_args before send).2.1.trans prepared.live
  obtain ⟨sendSetup, prepRan, sendPC⟩ := fragment_execution (calls := calls) Fragment.prepareSend prepared.pc
    preparedCode ((prepare_send _).symm ▸ sendLive)
  rw [prepare_send before] at prepRan sendPC
  have sendBL := call_execution Callee.enqueue entry.prep.relocated sendPC preparedCode sendLive
  have admitted := queue_entry a entry.prep.stackLoan entry.prep.scratchLoan entry.prep.challengeLoan
    entry.queue entry.sendCode entry.prep.scratchStack entry.prep.slotStack entry.prep.own
  have inputs := queue_input a entry.prep.challengeLoan entry.prep.slotStack entry.prep.slotScratch
  obtain ⟨queued, sendTrace, sendRan, budget, result, live, ret, sameSP, _⟩ := linked_enqueue admitted inputs
  obtain ⟨_, capacity, used⟩ := queue_fields a entry.queue
  have output : QueueResult s child queued challenge := by
    unfold Discv5.SendPacket.ARM64.Result at result
    rw [capacity, used, ← reference_agrees] at result
    exact result
  have stack := enqueue_stack_geometry a entry.prep.stackLoan
  have saved (p) (h : Within (s.sp - 96#64) 96 p) : queued.mem.cells p = (frameMem s 96#64).cells p := by
    refine (queue_frame a entry.queue output p (stack.2 p h) ?_).trans (prepared.memory.frame p h)
    exact fun hit => entry.queue.stackApart p ⟨hit, frame_inside _ entry.prep.stackLoan p h⟩
  have sp : queued.sp = s.sp - 96#64 := sameSP.trans a.sp
  have savedData (i : Fin 12) : queued.mem.read64 (queued.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
    rw [sp]
    refine (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun j => ?_)).trans (saved_words s i)
    apply saved
    refine ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have stackRead (i : Fin 12) : queued.mem.canRead (queued.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have base : (stackRegion s.sp 96).Valid := stackRegion_valid _ _ (by have := entry.prep.stackLoan.available; omega)
    have start := Crypto.ARM64.Imported.caller_region_read s.mem (stackRegion s.sp 96) base
      (fun p h => entry.prep.stackLoan.read p (frame_inside _ entry.prep.stackLoan p ((contains_iff_within _ base p).mp h)))
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
    rw [sp]
    have readBefore := prepared.memory.reads _ _ start
    apply Eq.trans (Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ _) readBefore
    intro j hj
    let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j
    have inside : Within (s.sp - 96#64) 96 p := ⟨8 * i.val + j, by have := i.isLt; omega, by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]⟩
    exact (saved p inside).trans (prepared.memory.frame p inside).symm
  have aligned : queued.spAligned = true := by
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    change queued.sp.toNat &&& 15 = 0
    rw [show 15 = 2^4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, sameSP]
    exact admitted.stackAligned
  have code : (program calls s.pc).CodeLoaded queued.mem := by
    apply codeLoaded_through_cells preparedCode
    intro i hi
    let p := (program calls s.pc).base + BitVec.ofNat 64 i
    exact queue_frame a entry.queue output p (fun h => entry.prep.own.stackApart p ⟨i, hi, rfl⟩ (stack.1 p h))
      (entry.wrapperOffQueue p ⟨i, hi, rfl⟩)
  have afterSend : queued.pc = s.pc + 200#64 := ret.trans a.returnPC
  have restore := restore_effect queued aligned stackRead
  have restoreLive : (Discv5.Reseed.ARM64.restoreState queued 96#64).status = .Running := live
  obtain ⟨restoreTrace, restoreRan, beforeRet⟩ := fragment_execution (calls := calls) Fragment.restore afterSend
    code (restore.symm ▸ restoreLive)
  rw [restore] at restoreRan beforeRet
  have finalReturn := return_execution (calls := calls) beforeRet code restoreLive
  have finalABI := restoredABI s queued (by rw [sp, BitVec.sub_add_cancel]) savedData
  have restored : (Discv5.Reseed.ARM64.restoreState queued 96#64).setPC
      ((Discv5.Reseed.ARM64.restoreState queued 96#64).readReg64 .lr) = returned queued := returned_eq queued
  rw [restored] at finalReturn
  have finalOutput : QueueResult s child (returned queued) challenge := by
    unfold QueueResult at output ⊢
    cases h : reference (Discv5.Action.ARM64.capacity s) (Discv5.Action.ARM64.used s) challenge <;>
      simp only [h, Discv5.SendPacket.ARM64.Published, finalABI.2.2.1] at output ⊢ <;> exact output
  have parts : Discv5.SendPacket.ARM64.packetLength child = 63 := by
    change (child.mem.read64 (packetList (child.readReg64 .x0) + 16#64)).toNat = 63
    rw [a.scratchPtr, a.packetCount]
    rfl
  unfold Discv5.SendPacket.ARM64.executionBound at budget
  rw [parts] at budget
  exact ⟨queued, returned queued, sendSetup, _, sendTrace, restoreTrace, _, prepRan, sendBL, sendRan, restoreRan,
    finalReturn, root_result a entry.prep.stackLoan entry.queue finalOutput, finalABI.1, finalABI.2.1,
    finalABI.2.2.2.1.trans live, finalABI.2.2.2.2, admitted, budget, ⟨sp, aligned, stackRead⟩⟩

end Discv5.SendWhoareyou.ARM64
