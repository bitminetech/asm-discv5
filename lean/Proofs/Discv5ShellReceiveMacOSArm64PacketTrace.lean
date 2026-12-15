import Proofs.Discv5ShellReceiveMacOSArm64ImageFrame
import Proofs.Discv5ShellReceiveMacOSArm64PaddingTrace
import Proofs.Discv5ShellReceiveMacOSArm64ABI

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)

private def payloadStart (s : State) : State :=
  ((packetWritten s).writeReg64 (.gpr 10) (s.readReg64 (.gpr 21) + 56)).advancePC

def packetState (s : State) : Nat → State
  | 0 => s
  | 1 => packetLength s
  | 2 => roundingInput s
  | 3 => packetRound s
  | 4 => packetSize s
  | 5 => packetKind s
  | 6 => packetWritten s
  | 7 => payloadStart s
  | 8 => ((payloadStart s).writeReg64 (.gpr 10)
      (s.readReg64 (.gpr 21) + 56 + s.readReg64 (.gpr 22))).advancePC
  | _ => paddingEntry s

def packetSlot (i : Fin 9) : Slot := ⟨196 + i.val, by
  rw [Linked.length]
  have := i.isLt
  omega⟩

theorem packet_cases (i : Fin 9) : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
    i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by have := i.isLt; omega

private theorem packet_slot_decode (i : Fin 9) :
    decode Linked.words[(packetSlot i).val] = some (packetBlock[i.val]'(by exact i.isLt)) := by
  obtain ⟨n, hn⟩ := i
  have cases := packet_cases ⟨n, hn⟩
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel +revert

private theorem packet_add (base : Address) (t : State) (dst left right : Reg) :
    (linkedProgram base).evalInst (.addSubShift .W64 .ADD dst left right .LSL 0) t =
      (t.writeReg64 dst (t.readReg64 left + t.readReg64 right)).advancePC := by
  change (t.writeReg64 dst (AddWithCarry64 (t.readReg64 left)
    (t.readReg64 right <<< 0) false).1).advancePC = _
  rw [BitVec.shiftLeft_zero]
  have sum : (AddWithCarry64 (t.readReg64 left) (t.readReg64 right) false).1 =
      t.readReg64 left + t.readReg64 right := by
    change (0#65 + ((t.readReg64 right).setWidth 65 + (t.readReg64 left).setWidth 65)).setWidth 64 = _
    rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
  rw [sum]

set_option maxHeartbeats 2500000 in
theorem packet_step_execution (base : Address) (s : State)
    (grantLength : s.mem.canWrite (s.readReg64 (.gpr 21) + 48) 8 = true)
    (grantSize : (packetRound s).mem.canWrite (s.readReg64 (.gpr 21)) 8 = true)
    (grantKind : (packetKind s).mem.canWrite (s.readReg64 (.gpr 21) + 8) 8 = true) (i : Fin 9) :
    (linkedProgram base).evalInst (packetBlock[i.val]'(by exact i.isLt)) (packetState s i.val) =
      packetState s (i.val + 1) := by
  obtain ⟨n, hn⟩ := i
  rcases packet_cases ⟨n, hn⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Discv5.Action.ARM64.store_gpr base _ 22 21 48 grantLength
  · exact Discv5.Bucket.ARM64.add_imm base _ _ _ _
  · rfl
  · have writes : (packetRound s).mem.canWrite ((packetRound s).readReg64 (.gpr 21) + 0#64) 8 = true := by
      rwa [BitVec.add_zero]
    have stored := Discv5.Action.ARM64.store_gpr base (packetRound s) 9 21 0#64 writes
    rw [BitVec.add_zero] at stored
    exact stored
  · rfl
  · exact Discv5.Action.ARM64.store_gpr base _ 10 21 8 grantKind
  · exact Discv5.Bucket.ARM64.add_imm base _ _ _ _
  · exact packet_add base _ _ _ _
  · exact packet_add base _ _ _ _

def HeaderAccess (event : Address) (o : Observation) :=
  o.read = none ∧ (o.write = none ∨ o.write = some (event+48,8) ∨
    o.write = some (event,8) ∨ o.write = some (event+8,8))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem packet_segment {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base 196)
    (away : ∀ i : Fin 9, sitePC base (packetSlot i).val ≠ stop)
    (apart : ∀ n ∈ ([0, 8, 48] : List Nat), ∀ a, Within base (4 * Linked.words.length) a →
      ¬ Within (s.readReg64 (.gpr 21) + BitVec.ofNat 64 n) 8 a)
    (grantLength : s.mem.canWrite (s.readReg64 (.gpr 21) + 48) 8 = true)
    (grantSize : (packetRound s).mem.canWrite (s.readReg64 (.gpr 21)) 8 = true)
    (grantKind : (packetKind s).mem.canWrite (s.readReg64 (.gpr 21) + 8) 8 = true) :
    ∃ trace, trace.length = 9 ∧ (∀ o ∈ trace, HeaderAccess (s.readReg64 (.gpr 21)) o) ∧ Segment base stop s trace (paddingEntry s) ∧
      Loaded Linked.words base (paddingEntry s).mem := by
  have image₁ : Loaded Linked.words base (packetLength s).mem :=
    loaded_write_word image (s.readReg64 (.gpr 22)) (apart 48 (by simp))
  have image₄ : Loaded Linked.words base (packetSize s).mem := by
    apply loaded_write_word image₁ (rounded (s.readReg64 (.gpr 22)))
    have shape := apart 0 (by simp)
    change (∀ a, Within base (4 * Linked.words.length) a →
      ¬ Within (s.readReg64 (.gpr 21) + 0#64) 8 a) at shape
    simpa only [BitVec.add_zero] using shape
  have image₆ : Loaded Linked.words base (packetWritten s).mem :=
    loaded_write_word image₄ 1 (apart 8 (by simp))
  have location (i : Fin 9) : (packetState s i.val).pc = sitePC base (packetSlot i).val := by
    obtain ⟨n, hn⟩ := i
    rcases packet_cases ⟨n, hn⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [packetState, packetLength, roundingInput, packetRound, packetSize,
        packetKind, packetWritten, payloadStart, State.advancePC, State.setMem, State.writeReg64,
        pc, packetSlot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
      try rfl
  have active (i : Fin 9) : (packetState s i.val).status = .Running := by
    obtain ⟨n, hn⟩ := i
    rcases packet_cases ⟨n, hn⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact running
  have loaded (i : Fin 9) : Loaded Linked.words base (packetState s i.val).mem := by
    obtain ⟨n, hn⟩ := i
    rcases packet_cases ⟨n, hn⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact image
    · exact image₁
    · exact image₁
    · exact image₁
    · exact image₄
    · exact image₄
    · exact image₆
    · exact image₆
    · exact image₆
  have run (n : Nat) (fit : n ≤ 9) :
      ∃ trace, trace.length = n ∧ (∀ o ∈ trace, HeaderAccess (s.readReg64 (.gpr 21)) o) ∧ Segment base stop s trace (packetState s n) := by
    induction n with
    | zero => exact ⟨[], rfl, by simp, .done _⟩
    | succ n ih =>
      obtain ⟨front, count, safe, before⟩ := ih (by omega)
      let i : Fin 9 := ⟨n, by omega⟩
      have actual := linked_step (s := packetState s i.val) (loaded i) (active i)
        (location i ▸ away i) (packetSlot i) (location i) (packet_slot_decode i)
      have next := packet_step_execution base s grantLength grantSize grantKind i
      have after := Eq.mp (congrArg (Segment base stop (packetState s i.val) _) next) actual
      refine ⟨_, by simp [count], ?_, before.append after⟩
      intro o m
      rcases List.mem_append.mp m with prev|last
      · exact safe o prev
      obtain rfl := List.mem_singleton.mp last
      have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨rfl,.inr (.inl rfl)⟩
      · exact ⟨rfl,.inl rfl⟩
      · exact ⟨rfl,.inl rfl⟩
      · refine ⟨rfl,.inr (.inr (.inl ?_))⟩
        change some (s.readReg64 (.gpr 21)+0#64,8) = _
        simp
      · exact ⟨rfl,.inl rfl⟩
      · exact ⟨rfl,.inr (.inr (.inr rfl))⟩
      all_goals exact ⟨rfl,.inl rfl⟩
  obtain ⟨trace, count, safe, done⟩ := run 9 (by decide)
  exact ⟨trace, count, safe, done, image₆⟩

open Discv5.ShellReceive (eventCapacity tailPadding padded_fit)
open Discv5.Bucket.ARM64 (write64_bytes write_bytes_preserves_read)
open Discv5.Action.ARM64 (slice_write)

def packetPadded (s : State) : State :=
  padEnd (paddingEntry s) (tailPadding (s.readReg64 (.gpr 22)).toNat)

/-- A padding store starts after the copied bytes. -/
def TailAccess (event : Address) (len : Nat) (o : Observation) :=
  o.read = none ∧ (o.write = none ∨
    ∃ i < eventCapacity, 56 + len ≤ i ∧ o.write = some (event + BitVec.ofNat 64 i,1))

def PacketAccess (out stack : Address) (len : Nat) (o : Observation) :=
  HeaderAccess out o ∨ TailAccess out len o ∨
    ∃ t : State, t.sp = stack ∧ o ∈ returnAccess t

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem packet_return_segment {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base 196)
    (headerAway : ∀ i : Fin 9, sitePC base (packetSlot i).val ≠ stop)
    (padAway : ∀ i : Fin 4, sitePC base (padSlot i).val ≠ stop)
    (returnAway : ∀ i : Fin 6, sitePC base (returnSlot i).val ≠ stop)
    (apart : ∀ a, Within base (4 * Linked.words.length) a →
      ¬ Within (s.readReg64 (.gpr 21)) eventCapacity a)
    (event : s.mem.canWrite (s.readReg64 (.gpr 21)) eventCapacity = true)
    (fit : (s.readReg64 (.gpr 22)).toNat ≤ 1280)
    (nonWrapping : (s.readReg64 (.gpr 21)).toNat + eventCapacity < 2^64)
    (aligned : s.spAligned = true)
    (saved : ∀ slot : Fin 8, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true) :
    let out := s.readReg64 (.gpr 21)
    let length := s.readReg64 (.gpr 22)
    ∃ trace, trace.length ≤ 45 ∧ (∀ o ∈ trace, PacketAccess out s.sp length.toNat o) ∧
      Segment base stop s trace (returnState (packetPadded s)) ∧
      (returnState (packetPadded s)).mem =
        (((s.mem.write64 (out + 48) length).write64 out (rounded length)).write64 (out + 8) 1).writeBytes
          (out + 56 + length) (List.replicate (tailPadding length.toNat) 0) ∧
      (returnState (packetPadded s)).readReg64 .x0 = 0 ∧ (packetPadded s).sp = s.sp ∧
      (packetPadded s).status = .Running := by
  let out := s.readReg64 (.gpr 21)
  let length := s.readReg64 (.gpr 22)
  let n := tailPadding length.toNat
  let p := paddingEntry s
  have headerSeparate (n : Nat) (small : n ∈ ([0, 8, 48] : List Nat)) (a : Address)
      (inside : Within base (4 * Linked.words.length) a) :
      ¬ Within (out + BitVec.ofNat 64 n) 8 a := by
    rintro ⟨j, hj, atByte⟩
    have off : n + j < eventCapacity := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at small
      rcases small with rfl | rfl | rfl <;> unfold eventCapacity <;> omega
    exact apart a inside ⟨n + j, off, by rwa [BitVec.ofNat_add, ← BitVec.add_assoc]⟩
  have offsetGrant (offset width : Nat) (fits : offset + width ≤ eventCapacity) :
      s.mem.canWrite (out + BitVec.ofNat 64 offset) width = true :=
    slice_write _ _ _ _ _ event fits
  have canWriteWord (memory : Memory) (a b v : Address) (width : Nat) :
      (memory.write64 a v).canWrite b width = memory.canWrite b width := by
    rw [write64_bytes]
    exact Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _
  have lengthGrant : s.mem.canWrite (out + 48) 8 = true := offsetGrant 48 8 (by decide)
  have sizeGrant : (packetRound s).mem.canWrite out 8 = true := by
    change (s.mem.write64 (out + 48) length).canWrite out 8 = true
    rw [canWriteWord]
    have h := offsetGrant 0 8 (by decide)
    change s.mem.canWrite (out + 0#64) 8 = true at h
    rwa [BitVec.add_zero] at h
  have kindGrant : (packetKind s).mem.canWrite (out + 8) 8 = true := by
    change ((s.mem.write64 (out + 48) length).write64 out (rounded length)).canWrite (out + 8) 8 = true
    rw [canWriteWord, canWriteWord]
    exact offsetGrant 8 8 (by decide)
  obtain ⟨header, headerCount, fields, body, padImage⟩ :=
    packet_segment image running pc headerAway headerSeparate lengthGrant sizeGrant kindGrant
  obtain ⟨headerMemory, headerPC, start, last⟩ := packet_effect s
  have padPC : p.pc = sitePC base 205 := by
    change (paddingEntry s).pc = _
    rw [headerPC, pc]
    change base + 784#64 + 36#64 = base + 820#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨ordered, distance, limited⟩ := padding_budget out length fit nonWrapping
  have exactly : (p.readReg64 (.gpr 11)).toNat = (p.readReg64 (.gpr 10)).toNat + n := by
    rw [start, last]
    change (out + rounded length).toNat = (out + 56 + length).toNat + tailPadding length.toNat
    omega
  have padAddress (i : Nat) : p.readReg64 (.gpr 10) + BitVec.ofNat 64 i =
      out + BitVec.ofNat 64 (56 + length.toNat + i) := by
    rw [start, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, ← BitVec.add_assoc, ← BitVec.add_assoc]
    rfl
  have inEvent (i : Nat) (bound : i < n) : 56 + length.toNat + i < eventCapacity := by
    have valid := padded_fit fit
    change 56 + length.toNat + tailPadding length.toNat ≤ eventCapacity at valid
    change i < tailPadding length.toNat at bound
    omega
  have padGrant (i : Nat) (bound : i < n) :
      p.mem.canWrite (p.readReg64 (.gpr 10) + BitVec.ofNat 64 i) 1 = true := by
    rw [padAddress i, headerMemory, canWriteWord, canWriteWord, canWriteWord]
    exact offsetGrant _ _ (inEvent i bound)
  have padSeparate (i : Nat) (bound : i < n) (slot : Slot) :
      Apart (p.readReg64 (.gpr 10) + BitVec.ofNat 64 i) (sitePC base slot.val) 4 := by
    rw [padAddress i]
    intro j hj hit
    have code : Within base (4 * Linked.words.length) (out + BitVec.ofNat 64 (56 + length.toNat + i)) := by
      refine ⟨4 * slot.val + j, by have := slot.isLt; omega, ?_⟩
      rw [← hit, sitePC, BitVec.ofNat_add, BitVec.add_assoc]
    exact apart _ code ⟨_, inEvent i bound, rfl⟩
  obtain ⟨padding, paddingCount, padSafe, padRun, returnImage⟩ :=
    padding_segment (s := p) n padImage running padPC padAway exactly padGrant padSeparate
  obtain ⟨finishPC, _, finalMemory, finalSP, finalStatus⟩ := padding_execution p n exactly padGrant
  have returnPC : (packetPadded s).pc = sitePC base 217 := by
    change (padEnd p n).pc = _
    change (padEnd p n).pc = p.pc + 48 at finishPC
    rw [finishPC, padPC]
    change base + 820#64 + 48#64 = base + 868#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  have paddedMem : (packetPadded s).mem = p.mem.writeBytes (p.readReg64 (.gpr 10)) (List.replicate n 0) :=
    finalMemory
  have paddedSP : (packetPadded s).sp = s.sp := finalSP
  have paddedStatus : (packetPadded s).status = .Running := finalStatus.trans running
  have paddedAligned : (packetPadded s).spAligned = true := by
    change ((packetPadded s).sp &&& 15#64 == 0#64) = true
    rwa [paddedSP]
  have retained : ∀ slot : Fin 8,
      (packetPadded s).mem.canRead ((packetPadded s).sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true := by
    intro slot
    rw [paddedSP, paddedMem, headerMemory, write64_bytes, write64_bytes, write64_bytes]
    exact write_bytes_preserves_read _ _ _ _ _ (write_bytes_preserves_read _ _ _ _ _
      (write_bytes_preserves_read _ _ _ _ _ (write_bytes_preserves_read _ _ _ _ _ (saved slot))))
  let suffix := returnAccess (packetPadded s)
  have suffixCount : suffix.length = 6 := rfl
  have status :=
    return_segment_exact (s := packetPadded s) returnImage paddedStatus returnPC returnAway paddedAligned retained
  refine ⟨header ++ padding ++ suffix, ?_, ?_, (body.append padRun).append status, ?_, rfl, paddedSP, paddedStatus⟩
  · rw [List.length_append, List.length_append, headerCount, paddingCount, suffixCount]
    have count : n ≤ 7 := by rw [distance] at limited; exact limited
    omega
  · intro o m
    rcases List.mem_append.mp m with earlier|last
    · rcases List.mem_append.mp earlier with head|mid
      · exact .inl (fields o head)
      rcases padSafe o mid with ⟨rd,quiet|⟨i,hi,wr⟩⟩
      · exact .inr (.inl ⟨rd,.inl quiet⟩)
      exact .inr (.inl ⟨rd,.inr ⟨_,inEvent i hi,Nat.le_add_right _ _,by rw [wr,padAddress]⟩⟩)
    exact .inr (.inr ⟨_,paddedSP,last⟩)
  · change (packetPadded s).mem = _
    rw [paddedMem, headerMemory, start]

end Discv5.ShellReceive.MacOS.ARM64
