import Proofs.Discv5EntrySetARM64WriteArgs

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (destination source size kept readBytes_length)
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 6500

theorem kept_register {s t : State} (frame : kept t = kept s) (r : BitVec 5)
    (above : 4 ≤ r.toNat) : t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have k := congrArg (fun m : State => m.readReg64 (.gpr r)) frame
  have off : ¬ (r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5) := by
    intro reaches
    rcases reaches with rfl | rfl | rfl | rfl <;> contradiction
  simpa [kept, State.readReg64, RegFile.read, off] using k

theorem transfer_payload {initial s : State} (copy : CheckedCopy) (entry : Entry initial)
    (frame : DataFrame initial s.mem) (live : s.status = .Running)
    {site next : Site} (nativeSite : CopySite site)
    (pc : s.pc = sitePC initial.pc site) (nextPC : sitePC initial.pc site + 4 = sitePC initial.pc next)
    (loan : Discv5.Copy.ARM64.Entry (linkedState initial.pc site s))
    (inside : ∀ i < size s, (table initial).Contains (destination s + BitVec.ofNat 64 i)) :
    ∃ (t : State) (copied : List Discv5.Copy.ARM64.Observation),
      Replay initial.pc (continuation initial) s (marked initial site :: copied.map Event.copy) t ∧
      t.pc = sitePC initial.pc next ∧ t.status = .Running ∧
      t.mem = s.mem.writeBytes (destination s) (Discv5.Copy.ARM64.readBytes s.mem (source s) (size s)) ∧
      DataFrame initial t.mem ∧ t.sp = s.sp ∧
      copied = Discv5.Copy.ARM64.callTrace (copyPC initial.pc) (destination s) (source s) (size s) ∧
      (∀ r : BitVec 5, 4 ≤ r.toNat → r.toNat ≤ 29 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have away : s.pc ≠ continuation initial := by
    intro atReturn
    apply entry.returnOutside (code initial) (by simp [textRegions])
    rw [← atReturn, pc]
    exact Discv5.Bucket.ARM64.offset_in (region := code initial) (i := 4 * site.val)
      (entry.codeValid (code initial) (by simp [textRegions])) (by change 4 * site.val < 324; have := site.isLt; omega)
  obtain ⟨t, copied, run, complete, _, _, _, _, preserved⟩ :=
    call_copy (s := s) (base := initial.pc) (stop := continuation initial)
      copy site nativeSite (frame.caller_image entry) live away pc loan
  have mem := child_exact copy loan complete
  change t.mem = s.mem.writeBytes (destination s) (Discv5.Copy.ARM64.readBytes s.mem (source s) (size s)) at mem
  have nextFrame := frame.write (destination s) (Discv5.Copy.ARM64.readBytes s.mem (source s) (size s)) (fun a inWrite => by
    obtain ⟨i, hi, rfl⟩ := inWrite
    rw [readBytes_length] at hi
    exact .inr (inside i hi))
  have returnHere := complete.2.1.trans ((linked_resume _ _ _).trans nextPC)
  have stableSP := congrArg State.sp preserved
  have stepObs : observe s instructions[site.val]! = ⟨sitePC initial.pc site, none, none⟩ := by
    obtain ⟨delta, op, _⟩ := linked_target initial.pc site nativeSite
    rw [op]
    change (⟨s.pc, none, none⟩ : Discv5.Bucket.ARM64.Access) = _
    rw [pc]
  rw [stepObs] at run
  refine ⟨t, copied, run, returnHere, complete.2.2, mem, mem.symm ▸ nextFrame, stableSP, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, unique, _⟩ := copy.termination (linkedState initial.pc site s) loan
    obtain ⟨canonical, replay, returned, survives, _, _⟩ := Discv5.Copy.ARM64.wholeCall loan.cursor rfl
    have valid : Discv5.Copy.ARM64.Completed (linkedState initial.pc site s) canonical _ :=
      ⟨replay, returned, (Discv5.Copy.ARM64.kept_status survives).trans loan.cursor.live.running⟩
    exact (unique _ _ complete).2.trans (unique _ _ valid).2.symm
  · intro r low high
    have same := kept_register preserved r low
    have nl : r ≠ 30#5 := by
      intro equality
      subst r
      contradiction
    simpa [linkedState, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, nl] using same

end Discv5.EntrySet.ARM64
