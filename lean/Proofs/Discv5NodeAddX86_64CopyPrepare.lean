import Proofs.Discv5NodeAddX86_64SlotWrite

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def copy1Arg1 (initial ready final : Cpu) :=
  movePC (timerReady initial ready final) .rdi (timerReady initial ready final).regs.r12 (sitePC initial.rip ⟨89, by decide⟩)
def copy1Arg2 (initial ready final : Cpu) :=
  movePC (copy1Arg1 initial ready final) .rsi (copy1Arg1 initial ready final).regs.rbx (sitePC initial.rip ⟨90, by decide⟩)
def copy1Arg3 (initial ready final : Cpu) :=
  movePC (copy1Arg2 initial ready final) .rdx (Value.trunc .d 32) (sitePC initial.rip ⟨91, by decide⟩)
def copy1Call (initial ready final : Cpu) :=
  ((copy1Arg3 initial ready final).push .q (sitePC initial.rip ⟨92, by decide⟩)).setRip (childPC initial.rip .copy)

theorem copy1_prepare {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (live : final.ms = none) (slot : final.regs.r12 = ready.regs.r12)
    (base : final.regs.r15 = scratchBase initial) :
    ∃ events, Replay initial.rip (continuation initial) final events (copy1Arg3 initial ready final) ∧
      Cursor initial ⟨91, by decide⟩ (copy1Arg3 initial ready final) ∧ events.length ≤ 13 := by
  obtain ⟨events, path, cursor, count⟩ := timer_ready entry facts complete live slot
    (timer_context_pointer entry facts complete base)
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨89, by decide⟩) entry .rdi .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨89, by decide⟩ (copy1Arg1 initial ready final) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨90, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨90, by decide⟩ (copy1Arg2 initial ready final) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨91, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨91, by decide⟩ (copy1Arg3 initial ready final) at cc
  exact ⟨_, ((path.append a).append b).append c, cc, by simp; omega⟩

theorem copy1_target (base : Val) :
    sitePC base ⟨91, by decide⟩ + 5#64 + (-8897 : Val) = childPC base .copy := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem native_copy1_call {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨91, by decide⟩ (copy1Arg3 initial ready final)) :
    Replay initial.rip (continuation initial) (copy1Arg3 initial ready final)
      [observe (copy1Arg3 initial ready final) (instructionAt ⟨91, by decide⟩)] (copy1Call initial ready final) := by
  let i : Site := ⟨91, by decide⟩
  have member : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .copy).Contains (childPC initial.rip .copy) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (show 0 < childExtent .copy by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .copy) = true := (entry.codeGrant _ member _ position).2
  have effect : step (instructionAt i) (copy1Arg3 initial ready final) = copy1Call initial ready final := by
    change step ⟨.call (.rel (-8897)), 5⟩ (copy1Arg3 initial ready final) = _
    have can : canonical ((copy1Arg3 initial ready final).rip + 5#64 + (-8897 : Val)) = true := by
      rw [cursor.pc, copy1_target]; exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ cursor.live can, cursor.pc, copy1_target]
    have next : sitePC initial.rip ⟨91, by decide⟩ + 5#64 = sitePC initial.rip ⟨92, by decide⟩ := by
      apply site_add; decide +kernel
    rw [next]; rfl
  exact cursor.instruction entry effect rfl

end Discv5.NodeAdd.X86_64
