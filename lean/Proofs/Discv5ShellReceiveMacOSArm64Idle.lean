import Proofs.Discv5ShellReceiveMacOSArm64ImageFrame
import Proofs.Discv5ShellReceiveMacOSArm64ABI
import Proofs.Discv5ShellReceiveMacOSArm64Output

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within)

def idleSlot (i : Fin 5) : Slot := ⟨212 + i.val, by
  rw [Linked.length]
  have := i.isLt
  omega⟩

private theorem idle_slot_decode (i : Fin 5) :
    decode Linked.words[(idleSlot i).val] = some (idleBlock[i.val]'(by exact i.isLt)) := by
  obtain ⟨n, hn⟩ := i
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel +revert

open Discv5.ShellSockaddr.ARM64 (observe Observation)

def idleAccess (s : State) : List Observation :=
  [observe idleBlock[0] s, observe idleBlock[1] (idleSize s),
   observe idleBlock[2] (idleSized s), observe idleBlock[3] (idleKind s),
   observe idleBlock[4] (idleKinded s)]

set_option maxRecDepth 5000 in
theorem idle_segment_exact {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base 212) (away : ∀ i : Fin 5, sitePC base (idleSlot i).val ≠ stop)
    (apart : ∀ (n : Nat), n + 8 ≤ 24 → ∀ a, Within base (4 * Linked.words.length) a →
      ¬ Within (s.readReg64 (.gpr 21) + BitVec.ofNat 64 n) 8 a)
    (grantSize : s.mem.canWrite (s.readReg64 (.gpr 21)) 8 = true)
    (grantKind : (idleSized s).mem.canWrite (s.readReg64 (.gpr 21) + 8) 8 = true)
    (grantError : (idleKinded s).mem.canWrite (s.readReg64 (.gpr 21) + 16) 8 = true) :
    Segment base stop s (idleAccess s) (idleWritten s) ∧
      Loaded Linked.words base (idleWritten s).mem := by
  have a : (linkedProgram base).evalInst idleBlock[0] s = idleSize s := rfl
  have b : (linkedProgram base).evalInst idleBlock[1] (idleSize s) = idleSized s := by
    have raw := Discv5.Action.ARM64.store_gpr base (idleSize s) 10 21 0#64 (by
      change s.mem.canWrite (s.readReg64 (.gpr 21) + 0#64) 8 = true
      rwa [BitVec.add_zero])
    rw [BitVec.add_zero] at raw
    exact raw
  have c : (linkedProgram base).evalInst idleBlock[2] (idleSized s) = idleKind s := rfl
  have d : (linkedProgram base).evalInst idleBlock[3] (idleKind s) = idleKinded s :=
    Discv5.Action.ARM64.store_gpr base _ 10 21 8 grantKind
  have e : (linkedProgram base).evalInst idleBlock[4] (idleKinded s) = idleWritten s :=
    Discv5.Action.ARM64.store_gpr base _ 9 21 16 grantError
  have linkPC (i : Fin 5) : s.pc + BitVec.ofNat 64 (4 * i.val) = sitePC base (idleSlot i).val := by
    rw [pc]
    simp only [sitePC, idleSlot, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm 4 (i.val)]
    congr 2
    omega
  have pc₁ : (idleSize s).pc = sitePC base (idleSlot 1).val := linkPC 1
  have pc₂ : (idleSized s).pc = sitePC base (idleSlot 2).val := by
    change s.pc + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact linkPC 2
  have pc₃ : (idleKind s).pc = sitePC base (idleSlot 3).val := by
    change s.pc + 4#64 + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact linkPC 3
  have pc₄ : (idleKinded s).pc = sitePC base (idleSlot 4).val := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact linkPC 4
  have image₂ : Loaded Linked.words base (idleSized s).mem := by
    apply loaded_write_word image 24
    have shape := apart 0 (by decide)
    change (∀ a, Within base (4 * Linked.words.length) a →
      ¬ Within (s.readReg64 (.gpr 21) + 0#64) 8 a) at shape
    simpa only [BitVec.add_zero] using shape
  have image₄ : Loaded Linked.words base (idleKinded s).mem := loaded_write_word image₂ 8 (apart 8 (by decide))
  have image₅ : Loaded Linked.words base (idleWritten s).mem :=
    loaded_write_word image₄ (s.readReg64 (.gpr 9)) (apart 16 (by decide))
  have step₀ := linked_step (s := s) image running (pc ▸ away 0) (idleSlot 0) pc (idle_slot_decode 0)
  have step₁ := linked_step (s := idleSize s) image running (pc₁ ▸ away 1) (idleSlot 1) pc₁
    (idle_slot_decode 1)
  have step₂ := linked_step (s := idleSized s) image₂ running (pc₂ ▸ away 2) (idleSlot 2) pc₂
    (idle_slot_decode 2)
  have step₃ := linked_step (s := idleKind s) image₂ running (pc₃ ▸ away 3) (idleSlot 3) pc₃
    (idle_slot_decode 3)
  have step₄ := linked_step (s := idleKinded s) image₄ running (pc₄ ▸ away 4) (idleSlot 4) pc₄
    (idle_slot_decode 4)
  have done₀ := Eq.mp (congrArg (Segment base stop s _) a) step₀
  have done₁ := Eq.mp (congrArg (Segment base stop (idleSize s) _) b) step₁
  have done₂ := Eq.mp (congrArg (Segment base stop (idleSized s) _) c) step₂
  have done₃ := Eq.mp (congrArg (Segment base stop (idleKind s) _) d) step₃
  have done₄ := Eq.mp (congrArg (Segment base stop (idleKinded s) _) e) step₄
  exact ⟨done₀.append (done₁.append (done₂.append (done₃.append done₄))), image₅⟩

theorem idle_segment {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base 212) (away : ∀ i : Fin 5, sitePC base (idleSlot i).val ≠ stop)
    (apart : ∀ (n : Nat), n + 8 ≤ 24 → ∀ a, Within base (4 * Linked.words.length) a →
      ¬ Within (s.readReg64 (.gpr 21) + BitVec.ofNat 64 n) 8 a)
    (grantSize : s.mem.canWrite (s.readReg64 (.gpr 21)) 8 = true)
    (grantKind : (idleSized s).mem.canWrite (s.readReg64 (.gpr 21) + 8) 8 = true)
    (grantError : (idleKinded s).mem.canWrite (s.readReg64 (.gpr 21) + 16) 8 = true) :
    ∃ trace, trace.length = 5 ∧ Segment base stop s trace (idleWritten s) ∧
      Loaded Linked.words base (idleWritten s).mem := by
  obtain ⟨run,img⟩ := idle_segment_exact image running pc away apart grantSize grantKind grantError
  exact ⟨idleAccess s,rfl,run,img⟩

open Discv5.Action.ARM64 (slice_write)
open Discv5.Bucket.ARM64 (write64_bytes write_bytes_preserves_read)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem idle_return_exact {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base 212)
    (idleAway : ∀ i : Fin 5, sitePC base (idleSlot i).val ≠ stop)
    (returnAway : ∀ i : Fin 6, sitePC base (returnSlot i).val ≠ stop)
    (apart : ∀ (n : Nat), n + 8 ≤ 24 → ∀ a, Within base (4 * Linked.words.length) a →
      ¬ Within (s.readReg64 (.gpr 21) + BitVec.ofNat 64 n) 8 a)
    (event : s.mem.canWrite (s.readReg64 (.gpr 21)) 24 = true)
    (aligned : s.spAligned = true)
    (saved : ∀ slot : Fin 8, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true) :
    Segment base stop s (idleAccess s ++ returnAccess (idleWritten s)) (returnState (idleWritten s)) ∧
      (returnState (idleWritten s)).mem =
        ((s.mem.write64 (s.readReg64 (.gpr 21)) 24).write64 (s.readReg64 (.gpr 21) + 8) 8).write64
          (s.readReg64 (.gpr 21) + 16) (s.readReg64 (.gpr 9)) ∧
      (returnState (idleWritten s)).readReg64 .x0 = 0 := by
  let out := s.readReg64 (.gpr 21)
  have grant (n : Nat) (fits : n + 8 ≤ 24) : s.mem.canWrite (out + BitVec.ofNat 64 n) 8 = true :=
    slice_write _ _ _ _ _ event fits
  have size : s.mem.canWrite out 8 = true := by
    have h := grant 0 (by decide)
    change s.mem.canWrite (out + 0#64) 8 = true at h
    rwa [BitVec.add_zero] at h
  have writePermission (m : Memory) (p v a : Address) :
      (m.write64 p v).canWrite a 8 = m.canWrite a 8 := by
    rw [write64_bytes]
    exact Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _
  have kind : (idleSized s).mem.canWrite (out + 8) 8 = true := by
    change (s.mem.write64 out 24).canWrite (out + 8) 8 = true
    rw [writePermission]
    exact grant 8 (by decide)
  have error : (idleKinded s).mem.canWrite (out + 16) 8 = true := by
    change ((s.mem.write64 out 24).write64 (out + 8) 8).canWrite (out + 16) 8 = true
    rw [writePermission, writePermission]
    exact grant 16 (by decide)
  obtain ⟨idle, returnedImage⟩ :=
    idle_segment_exact image running pc idleAway apart size kind error
  have returnPC : (idleWritten s).pc = sitePC base 217 := by
    rw [(idle_effect s).2, pc]
    change base + 848#64 + 20#64 = base + 868#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  have retained : ∀ slot : Fin 8,
      (idleWritten s).mem.canRead ((idleWritten s).sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true := by
    intro slot
    change (((s.mem.write64 out 24).write64 (out + 8) 8).write64 (out + 16)
      (s.readReg64 (.gpr 9))).canRead (s.sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true
    rw [write64_bytes, write64_bytes, write64_bytes]
    exact write_bytes_preserves_read _ _ _ _ _ (write_bytes_preserves_read _ _ _ _ _
      (write_bytes_preserves_read _ _ _ _ _ (saved slot)))
  have status :=
    return_segment_exact (s := idleWritten s) returnedImage running returnPC returnAway aligned retained
  exact ⟨idle.append status,rfl,rfl⟩

theorem idle_return_segment {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base 212)
    (idleAway : ∀ i : Fin 5, sitePC base (idleSlot i).val ≠ stop)
    (returnAway : ∀ i : Fin 6, sitePC base (returnSlot i).val ≠ stop)
    (apart : ∀ (n : Nat), n + 8 ≤ 24 → ∀ a, Within base (4 * Linked.words.length) a →
      ¬ Within (s.readReg64 (.gpr 21) + BitVec.ofNat 64 n) 8 a)
    (event : s.mem.canWrite (s.readReg64 (.gpr 21)) 24 = true)
    (aligned : s.spAligned = true)
    (saved : ∀ slot : Fin 8, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true) :
    ∃ trace, trace.length = 11 ∧ Segment base stop s trace (returnState (idleWritten s)) ∧
      (returnState (idleWritten s)).mem =
        ((s.mem.write64 (s.readReg64 (.gpr 21)) 24).write64 (s.readReg64 (.gpr 21) + 8) 8).write64
          (s.readReg64 (.gpr 21) + 16) (s.readReg64 (.gpr 9)) ∧
      (returnState (idleWritten s)).readReg64 .x0 = 0 :=
  ⟨idleAccess s ++ returnAccess (idleWritten s),rfl,
    idle_return_exact image running pc idleAway returnAway apart event aligned saved⟩


end Discv5.ShellReceive.MacOS.ARM64
