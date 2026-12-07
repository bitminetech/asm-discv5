import Proofs.Discv5BucketX86_64Prologue

set_option maxRecDepth 4000

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

def withGap (s : Cpu) : Cpu :=
  let p := afterPush s 6
  { p with
    regs := {p.regs with rsp := spillAddress s 7}
    flags := Flags.sub .q p.regs.rsp 8 p.flags
    rip := s.rip + 14#64 }

def prepared (s : Cpu) : Cpu :=
  let p := withGap s
  { p with
    regs := {p.regs with rdi := (localId s).base}
    flags := Flags.add .q p.regs.rdi 72 p.flags
    rip := s.rip + 18#64 }

def callMemory (s : Cpu) : Mem := (spills s 6).writeSize .q (spillAddress s 8) (resume s.rip)

def entered (s : Cpu) : Cpu :=
  { prepared s with
    regs := {(prepared s).regs with rsp := spillAddress s 8}
    mem := callMemory s
    rip := target s.rip }

def invokeTrace (s : Cpu) : List Access :=
  [⟨s.rip + 10, none, none⟩, ⟨s.rip + 14, none, none⟩,
   ⟨s.rip + 18, none, some (spillAddress s 8, 8)⟩]

theorem call_memory_outside {a : Authority} {s : Cpu} (entry : Entry a s)
    {p : Address} (outside : ¬(stack s).Contains p) : (callMemory s).read p = s.mem.read p := by
  unfold callMemory Mem.writeSize
  rw [writeN_outside, spills_outside entry 6 (by decide) outside]
  intro i hi equal
  exact outside (equal ▸ slot_inside entry (n := 8) (by decide) (by decide) hi)

theorem caller_image_after_call {a : Authority} {s : Cpu} (entry : Entry a s) :
    ImageLoaded s.rip (callMemory s) := by
  change memoryImage s.rip (callMemory s) = image
  have loaded := entry.callerImage
  change memoryImage s.rip s.mem = image at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i inRange
  rw [call_memory_outside entry]
  intro hit
  exact (entry.stackSeparate _ hit).1 (offset_in entry.callerCodeValid (List.mem_range.mp inRange))

private theorem callee_image_after_call {a : Authority} {s : Cpu} (entry : Entry a s) :
    Discv5.LogDistance.X86_64.ImageLoaded (target s.rip) (callMemory s) := by
  have loaded := entry.calleeImage
  change Discv5.LogDistance.X86_64.memoryImage (target s.rip) s.mem =
    Discv5.LogDistance.X86_64.byteImage at loaded
  change Discv5.LogDistance.X86_64.memoryImage (target s.rip) (callMemory s) = _
  rw [← loaded]
  unfold Discv5.LogDistance.X86_64.memoryImage
  apply List.map_congr_left
  intro i inRange
  rw [call_memory_outside entry]
  intro hit
  exact (entry.stackSeparate _ hit).2.1 (offset_in entry.calleeCodeValid (List.mem_range.mp inRange))

theorem invoke {a : Authority} {s : Cpu} (entry : Entry a s) :
    Replay s.rip (continuation s) (afterPush s 6) (invokeTrace s) (entered s) := by
  have loaded := afterPush_image entry 6 (by decide)
  have gap : step instructions[6]! (afterPush s 6) = withGap s := by
    change step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ (afterPush s 6) = _
    rw [immediate_sub (afterPush s 6) .rsp 8 4 entry.running]
    change {afterPush s 6 with
      regs := {(afterPush s 6).regs with rsp := spillAddress s 6 - 8#64},
      flags := Flags.sub .q (afterPush s 6).regs.rsp 8 (afterPush s 6).flags,
      rip := s.rip + 10#64 + 4#64} = _
    rw [spill_one_less, BitVec.add_assoc]
    rfl
  have arg : step instructions[7]! (withGap s) = prepared s := by
    change step ⟨.bin .add .q (.reg .rdi) (.imm 72), 4⟩ (withGap s) = _
    rw [immediate_add (withGap s) .rdi 72 4 entry.running]
    change {withGap s with
      regs := {(withGap s).regs with rdi := (localId s).base},
      flags := Flags.add .q (withGap s).regs.rdi 72 (withGap s).flags,
      rip := s.rip + 14#64 + 4#64} = _
    rw [BitVec.add_assoc]
    rfl
  have jump : step instructions[8]! (prepared s) = entered s := by
    change step ⟨.call (.rel callDisplacement), 5⟩ (prepared s) = _
    have canJump : canonical ((prepared s).rip + 5#64 + callDisplacement) = true := by
      change canonical (s.rip + 18#64 + 5#64 + callDisplacement) = true
      rw [call_target]
      exact entry.calleeCanonical
    rw [call_effect (prepared s) callDisplacement entry.running canJump]
    change {prepared s with
      regs := {(prepared s).regs with rsp := spillAddress s 7 - 8#64},
      mem := (spills s 6).writeSize .q (spillAddress s 7 - 8#64) (s.rip + 18#64 + 5#64),
      rip := s.rip + 18#64 + 5#64 + callDisplacement} = _
    rw [spill_one_less, call_target, call_resume]
    rfl
  have first := retireAt (u := afterPush s 6) entry 6 loaded entry.running rfl gap
  have second := retireAt (u := withGap s) entry 7 loaded entry.running rfl arg
  have third := retireAt (u := prepared s) entry 8 loaded entry.running rfl jump
  change Replay s.rip (continuation s) (prepared s)
    [⟨s.rip + 18, none, some (spillAddress s 7 - 8#64, 8)⟩] (entered s) at third
  rw [spill_one_less] at third
  exact first.append (second.append third)

theorem callee_continuation (s : Cpu) : Discv5.LogDistance.X86_64.continuation (entered s) = resume s.rip :=
  read_write_word _ _ _

theorem reopened_stack (s : Cpu) : (entered s).regs.rsp + 8#64 = spillAddress s 7 := by
  change spillAddress s 8 + 8#64 = spillAddress s 7
  rw [← spill_one_less]
  exact BitVec.sub_add_cancel _ _

theorem log_entry {a : Authority} {s : Cpu} (entry : Entry a s) :
    Discv5.LogDistance.X86_64.Entry a.toAuthority (entered s) := by
  have stackNat : (spillAddress s 8).toNat = s.regs.rsp.toNat - 64 := by
    exact BitVec.toNat_sub_of_le entry.stackLower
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
    offset_in entry.callerCodeValid (i := 23) (by change 23 < 50; decide)
  refine ⟨entry.running, callee_image_after_call entry, entry.calleeCodeValid, entry.localIdValid,
    entry.candidateIdValid, stackValid, stackAlign, entry.directionClear, ?_, entry.calleeLoopCanonical,
    entry.calleeHitCanonical, ?_, entry.calleeExecutable, entry.localReadable, entry.candidateReadable,
    ?_, ?_, ?_⟩
  · rw [reopened_stack]
    exact entry.stackCanonical
  · rw [callee_continuation]
    exact entry.resumeCanonical
  · intro addr inside
    have start : (Discv5.LogDistance.X86_64.stackSlot (entered s)).base = (stack s).base := rfl
    apply entry.stackReadable
    simp only [Region.Contains] at inside ⊢
    change (spillAddress s 8).toNat ≤ addr.toNat ∧ addr.toNat < (spillAddress s 8).toNat + 8 at inside
    change (spillAddress s 8).toNat ≤ addr.toNat ∧ addr.toNat < (spillAddress s 8).toNat + 64
    omega
  · rw [callee_continuation]
    intro inside
    exact entry.separateCode _ inside resumeCode
  · rw [callee_continuation]
    exact entry.callerExecutable _ resumeCode

end Discv5.Bucket.X86_64
