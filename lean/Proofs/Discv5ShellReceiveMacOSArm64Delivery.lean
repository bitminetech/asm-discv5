import Proofs.Discv5ShellReceiveMacOSArm64ReceiveNative
import Proofs.Discv5ShellReceiveMacOSArm64Idle
import Proofs.Discv5ShellReceiveMacOSArm64PacketTrace

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellReceive (eventCapacity tailPadding)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within)

def senderOutput (s : State) : State := senderStatus.foldl
  (fun t ins => (linkedProgram Linked.base).evalInst ins t) s

theorem sender_output_effect (base : Address) (s : State)
    (pc : s.pc = LocalCall.endpoint.link base) :
    let out := senderOutput s
    out.pc = (if s.readReg64 .x0 = 0 then sitePC base 212 else sitePC base 196) ∧
      out.mem = s.mem ∧ out.readReg64 (.gpr 9) = 47 ∧
      out.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
      out.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ out.status = s.status ∧ out.sp = s.sp := by
  obtain ⟨next, memory, errno⟩ := sender_status_execution Linked.base s
  have retained := endpoint_status_not_clobbered Linked.base s
  refine ⟨?_, memory, errno, retained⟩
  change (senderStatus.foldl (fun t ins => (linkedProgram Linked.base).evalInst ins t) s).pc = _
  rw [next, pc, endpoint_continuation_is_sender_status]
  by_cases zero : s.readReg64 .x0 = 0
  · rw [if_pos zero, if_pos zero]
    change base + 776#64 + 72#64 = base + 848#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [if_neg zero, if_neg zero]
    change base + 776#64 + 8#64 = base + 784#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]

theorem sender_transition {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = LocalCall.endpoint.link base)
    (away : ∀ i : Fin 2, sitePC base (senderStatusSlot i).val ≠ stop) :
    ∃ trace, trace.length = 2 ∧ (∀ o ∈ trace, o.read = none ∧ o.write = none) ∧ Segment base stop s trace (senderOutput s) := by
  rw [endpoint_continuation_is_sender_status] at pc
  exact sender_status_segment image running pc away

structure OutputLoans (base : Address) (s : State) : Prop where
  separate : ∀ a, Within base (4 * Linked.words.length) a →
    ¬ Within (s.readReg64 (.gpr 21)) eventCapacity a
  writable : s.mem.canWrite (s.readReg64 (.gpr 21)) eventCapacity = true
  nonWrapping : (s.readReg64 (.gpr 21)).toNat + eventCapacity < 2^64
  aligned : s.spAligned = true
  saved : ∀ slot : Fin 8, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true

def emittedOutput (s : State) : State :=
  let start := senderOutput s
  returnState (if s.readReg64 .x0 = 0 then idleWritten start else packetPadded start)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
def SenderAccess (s : State) (o : Discv5.ShellSockaddr.ARM64.Observation) :=
  PacketAccess (s.readReg64 (.gpr 21)) s.sp (s.readReg64 (.gpr 22)).toNat o ∨ o ∈ idleAccess (senderOutput s)

theorem sender_finished {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = LocalCall.endpoint.link base)
    (statusAway : ∀ i : Fin 2, sitePC base (senderStatusSlot i).val ≠ stop)
    (idleAway : ∀ i : Fin 5, sitePC base (idleSlot i).val ≠ stop)
    (headerAway : ∀ i : Fin 9, sitePC base (packetSlot i).val ≠ stop)
    (padAway : ∀ i : Fin 4, sitePC base (padSlot i).val ≠ stop)
    (returnAway : ∀ i : Fin 6, sitePC base (returnSlot i).val ≠ stop)
    (loans : OutputLoans base s) (validLength : (s.readReg64 (.gpr 22)).toNat ≤ 1280) :
    let out := s.readReg64 (.gpr 21)
    let length := s.readReg64 (.gpr 22)
    let result := emittedOutput s
    ∃ trace, trace.length ≤ 47 ∧ (∀ o ∈ trace, SenderAccess s o) ∧ Segment base stop s trace result ∧
      result.readReg64 .x0 = 0 ∧ result.status = .Running ∧
      (if s.readReg64 .x0 = 0 then idleWritten (senderOutput s) else packetPadded (senderOutput s)).sp = s.sp ∧
      result.mem = if s.readReg64 .x0 = 0 then
        ((s.mem.write64 out 24).write64 (out + 8) 8).write64 (out + 16) 47
      else
        (((s.mem.write64 (out + 48) length).write64 out (rounded length)).write64 (out + 8) 1).writeBytes
          (out + 56 + length) (List.replicate (tailPadding length.toNat) 0) := by
  let begin := senderOutput s
  obtain ⟨next, memory, errno, output, length, alive, sp⟩ := sender_output_effect base s pc
  obtain ⟨front, frontCount, quiet, prefixRun⟩ := sender_transition image running pc statusAway
  have loaded : Loaded Linked.words base begin.mem := memory ▸ image
  have active : begin.status = .Running := alive.trans running
  have stack : begin.spAligned = true := by
    change (begin.sp &&& 15#64 == 0#64) = true
    rw [sp]
    exact loans.aligned
  have saved (slot : Fin 8) : begin.mem.canRead
      (begin.sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true := by
    rw [memory, sp]
    exact loans.saved slot
  by_cases zero : s.readReg64 .x0 = 0
  · rw [if_pos zero] at next
    have separate (off : Nat) (fits : off + 8 ≤ 24) (a : Address)
        (inside : Within base (4 * Linked.words.length) a) :
        ¬ Within (begin.readReg64 (.gpr 21) + BitVec.ofNat 64 off) 8 a := by
      rw [output]
      rintro ⟨j, bound, equal⟩
      refine loans.separate a inside ⟨off + j, ?_, ?_⟩
      · unfold eventCapacity
        omega
      · rwa [BitVec.ofNat_add, ← BitVec.add_assoc]
    have writable : begin.mem.canWrite (begin.readReg64 (.gpr 21)) 24 = true := by
      rw [output, memory]
      have grant := Discv5.Action.ARM64.slice_write _ _ _ 0 24 loans.writable (by decide)
      change s.mem.canWrite (s.readReg64 (.gpr 21) + 0#64) 24 = true at grant
      rwa [BitVec.add_zero] at grant
    let suffix := idleAccess begin ++ returnAccess (idleWritten begin)
    have count : suffix.length = 11 := rfl
    obtain ⟨finished, writes, status⟩ :=
      idle_return_exact loaded active next idleAway returnAway separate writable stack saved
    have result : emittedOutput s = returnState (idleWritten begin) := by rw [emittedOutput, if_pos zero]
    refine ⟨front ++ suffix, by simp [frontCount, count], ?_, result.symm ▸ prefixRun.append finished, ?_, ?_, ?_, ?_⟩
    · intro o ho
      rcases List.mem_append.mp ho with head|tail
      · exact .inl (.inl ⟨(quiet o head).1,.inl (quiet o head).2⟩)
      rcases List.mem_append.mp tail with idle|last
      · exact .inr idle
      exact .inl (.inr (.inr ⟨idleWritten begin,sp,last⟩))
    · rw [result]
      exact status
    · rw [result]
      exact active
    · rw [if_pos zero]; exact sp
    · rw [result, writes, if_pos zero, memory, output, errno]
  · rw [if_neg zero] at next
    have separate : ∀ a, Within base (4 * Linked.words.length) a →
        ¬ Within (begin.readReg64 (.gpr 21)) eventCapacity a := by
      rw [output]
      exact loans.separate
    have writable : begin.mem.canWrite (begin.readReg64 (.gpr 21)) eventCapacity = true := by
      rw [output, memory]
      exact loans.writable
    have wraps : (begin.readReg64 (.gpr 21)).toNat + eventCapacity < 2^64 := by
      rw [output]
      exact loans.nonWrapping
    have bounded : (begin.readReg64 (.gpr 22)).toNat ≤ 1280 := by rwa [length]
    obtain ⟨suffix, count, packet, finished, writes, status, paddedSP, paddedLive⟩ :=
      packet_return_segment loaded active next headerAway padAway returnAway separate writable bounded
        wraps stack saved
    have result : emittedOutput s = returnState (packetPadded begin) := by rw [emittedOutput, if_neg zero]
    refine ⟨front ++ suffix, ?_, ?_, result.symm ▸ prefixRun.append finished, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, frontCount]
      omega
    · intro o ho
      rcases List.mem_append.mp ho with head|tail
      · exact .inl (.inl ⟨(quiet o head).1,.inl (quiet o head).2⟩)
      apply Or.inl
      have data := packet o tail
      rw [output,sp,length] at data
      exact data
    · rw [result]
      exact status
    · rw [result]
      exact paddedLive
    · rw [if_neg zero]; exact paddedSP.trans sp
    · rw [result, writes, if_neg zero, memory, output, length]

end Discv5.ShellReceive.MacOS.ARM64
