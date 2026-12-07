import Proofs.Discv5LookupDistancesX86_64Frame

namespace Discv5.LookupDistances.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (afterPush withGap spills spillAddress spill_one_less immediate_sub call_effect
  writeN_outside offset_in read_write_word)

def callMemory (s : Cpu) : Mem := (spills s 6).writeSize .q (spillAddress s 8) (resume s.rip)

def entered (s : Cpu) : Cpu :=
  { withGap s with
    regs := {(withGap s).regs with rsp := spillAddress s 8}
    mem := callMemory s
    rip := calleeAddress s.rip }

def invokeTrace (s : Cpu) : List Access :=
  [⟨s.rip + 10, none, none⟩, ⟨s.rip + 14, none, some (spillAddress s 8, 8)⟩]

theorem call_memory_outside {a : Authority} {s : Cpu} (entry : Entry a s)
    {p : Address} (outside : ¬(stack s).Contains p) : (callMemory s).read p = s.mem.read p := by
  unfold callMemory Mem.writeSize
  rw [writeN_outside, spill_untouched entry 6 (by decide) outside]
  intro i hi equal
  exact outside (equal ▸ slot_contains entry (n := 8) (by decide) (by decide) hi)

theorem callee_image_after_call {a : Authority} {s : Cpu} (entry : Entry a s) :
    Discv5.LogDistance.X86_64.ImageLoaded (calleeAddress s.rip) (callMemory s) := by
  have loaded := entry.calleeImage
  change Discv5.LogDistance.X86_64.memoryImage (calleeAddress s.rip) s.mem = _ at loaded
  change Discv5.LogDistance.X86_64.memoryImage (calleeAddress s.rip) (callMemory s) = _
  rw [← loaded]
  unfold Discv5.LogDistance.X86_64.memoryImage
  apply List.map_congr_left
  intro i inRange
  rw [call_memory_outside entry]
  intro hit
  exact (entry.stackSeparate _ hit).2.1 (offset_in entry.calleeCodeValid (List.mem_range.mp inRange))

private theorem resume_pc (base : Address) : base + 14#64 + 5#64 = resume base := by
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 5000 in
theorem invoke {a : Authority} {s : Cpu} (entry : Entry a s) :
    Replay s.rip (continuation s) (afterPush s 6) (invokeTrace s) (entered s) := by
  have unchanged := caller_image_after entry (m := spills s 6) (fun _ => spill_untouched entry 6 (by decide))
  have gap : step instructions[6]! (afterPush s 6) = withGap s := by
    change step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ (afterPush s 6) = _
    rw [immediate_sub (afterPush s 6) .rsp 8 4 entry.running]
    change {afterPush s 6 with
      regs := {(afterPush s 6).regs with rsp := spillAddress s 6 - 8#64},
      flags := Flags.sub .q (afterPush s 6).regs.rsp 8 (afterPush s 6).flags,
      rip := s.rip + 10#64 + 4#64} = _
    rw [spill_one_less, BitVec.add_assoc]
    rfl
  have jump : step instructions[7]! (withGap s) = entered s := by
    change step ⟨.call (.rel (-11459)), 5⟩ (withGap s) = _
    have canJump : canonical ((withGap s).rip + 5#64 + (-11459#64)) = true := by
      change canonical (s.rip + 14#64 + 5#64 + (-11459#64)) = true
      rw [call_target]
      exact entry.calleeCanonical
    rw [call_effect (withGap s) (-11459) entry.running canJump]
    change { withGap s with
      regs := {(withGap s).regs with rsp := spillAddress s 7 - 8#64}
      mem := (spills s 6).writeSize .q (spillAddress s 7 - 8#64) (s.rip + 14#64 + 5#64)
      rip := s.rip + 14#64 + 5#64 + (-11459#64) } = _
    rw [spill_one_less, call_target, resume_pc]
    rfl
  have one := retire_at (u := afterPush s 6) entry 6 unchanged entry.running rfl gap
  have two := retire_at (u := withGap s) entry 7 unchanged entry.running rfl jump
  change Replay s.rip (continuation s) (withGap s)
    [⟨s.rip + 14, none, some (spillAddress s 7 - 8#64, 8)⟩] (entered s) at two
  rw [spill_one_less] at two
  exact one.append two

theorem callee_continuation (s : Cpu) : Discv5.LogDistance.X86_64.continuation (entered s) = resume s.rip := by
  change (callMemory s).readSize .q (spillAddress s 8) = resume s.rip
  exact read_write_word (spills s 6) (spillAddress s 8) (resume s.rip)

theorem reopened_stack (s : Cpu) : (entered s).regs.rsp + 8#64 = spillAddress s 7 := by
  change spillAddress s 8 + 8#64 = spillAddress s 7
  rw [← spill_one_less]
  exact BitVec.sub_add_cancel _ _

set_option maxRecDepth 5000 in
theorem callee_entry {a : Authority} {s : Cpu} (entry : Entry a s) :
    Discv5.LogDistance.X86_64.Entry a.toAuthority (entered s) := by
  have stackNat : (spillAddress s 8).toNat = s.regs.rsp.toNat - 64 := BitVec.toNat_sub_of_le entry.stackLower
  have stackValid : (Discv5.LogDistance.X86_64.stackSlot (entered s)).Valid := by
    change (spillAddress s 8).toNat + 8 ≤ 2 ^ 64
    rw [stackNat]
    have := s.regs.rsp.isLt
    have := entry.stackLower
    omega
  have stackAlign : (entered s).regs.rsp.toNat % 16 = 8 := by
    change (spillAddress s 8).toNat % 16 = 8
    rw [stackNat]
    have := entry.stackLower
    have := entry.stackAligned
    omega
  have resumeCode : (callerCode s).Contains (resume s.rip) :=
    offset_in entry.callerCodeValid (i := 19) (by change 19 < 127; decide)
  refine ⟨entry.running, callee_image_after_call entry, entry.calleeCodeValid, entry.targetIdValid,
    entry.remoteIdValid, stackValid, stackAlign, entry.directionClear, ?_, entry.calleeLoopCanonical,
    entry.calleeHitCanonical, ?_, entry.calleeExecutable, entry.targetReadable, entry.remoteReadable,
    ?_, ?_, ?_⟩
  · rw [reopened_stack]
    exact entry.stackCanonical
  · rw [callee_continuation]
    exact entry.resumeCanonical
  · intro addr inside
    apply entry.stackReadable
    change (spillAddress s 8).toNat ≤ addr.toNat ∧ addr.toNat < (spillAddress s 8).toNat + 8 at inside
    change (spillAddress s 8).toNat ≤ addr.toNat ∧ addr.toNat < (spillAddress s 8).toNat + 64
    omega
  · rw [callee_continuation]
    intro inside
    exact entry.separateCode _ inside resumeCode
  · rw [callee_continuation]
    exact entry.callerExecutable _ resumeCode

private theorem callee_fetch {a : Authority} {s u : Cpu} (entry : Entry a s)
    (atCallee : (calleeCode s).Contains u.rip) :
    fetch s.rip u = Discv5.LogDistance.X86_64.fetch (calleeAddress s.rip) u := by
  have other : ¬(u.rip - s.rip).toNat < image.length := by
    intro inside
    apply entry.separateCode u.rip atCallee
    have measured := offset_in entry.callerCodeValid inside
    change (callerCode s).Contains (s.rip + BitVec.ofNat 64 (u.rip - s.rip).toNat) at measured
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at measured
    exact measured
  simp only [fetch, if_neg other]

abbrev logAccess := Discv5.Bucket.X86_64.logAccess

private theorem log_observe {s : Cpu} {i : Instr} (member : i ∈ Discv5.LogDistance.X86_64.instructions) :
    observe s i = logAccess (Discv5.LogDistance.X86_64.observe i s) := by
  simp only [Discv5.LogDistance.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem inline_log_replay {a : Authority} {s u v : Cpu} {events : List Discv5.LogDistance.X86_64.Access}
    (entry : Entry a s) (run : Discv5.LogDistance.X86_64.Retires (calleeAddress s.rip) u events v)
    (inside : ∀ event ∈ events, (calleeCode s).Contains event.1) :
    Replay s.rip (continuation s) u (events.map logAccess) v := by
  induction run with
  | done => exact .done _
  | next i live fetched member exec _ _ ih =>
    have within : (calleeCode s).Contains _ := inside _ List.mem_cons_self
    have away : _ ≠ continuation s := fun eq => entry.returnSeparate.2.1 (eq ▸ within)
    have tail := ih (fun event seen => inside event (List.mem_cons_of_mem _ seen))
    rw [← exec] at tail
    have full : Replay s.rip (continuation s) _ (observe _ i :: _) _ :=
      .next live away ((callee_fetch entry within).trans fetched) tail
    simpa only [List.map_cons, log_observe member] using full

end Discv5.LookupDistances.X86_64
