import Models.Discv5EntrySetARM64Boundary
import Proofs.Discv5EntrySetARM64

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline

theorem Replay.append {base stop : Address} {s u t : State} {head tail : List Event}
    (first : Replay base stop s head u) (rest : Replay base stop u tail t) :
    Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact rest
  | next site live inside pc fetch _ ih => exact .next site live inside pc fetch (ih rest)
  | copy site callSite pc link native _ ih =>
    rw [List.append_assoc]
    exact .copy site callSite pc link native (ih rest)

theorem retire_at {base stop : Address} {s t : State} (i : Site)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (internal : s.pc ≠ stop)
    (pc : s.pc = sitePC base i)
    (effect : (program base).evalInst instructions[i.val]! s = t) :
    Replay base stop s [.caller (observe s instructions[i.val]!)] t := by
  rw [← effect]
  exact .next i live internal pc (by rw [pc]; exact fetch_image loaded i) (.done _)

theorem linked_target (base : Address) (i : Site) (callSite : CopySite i) :
    ∃ displ : Address, instructions[i.val]! = .bl displ ∧ sitePC base i + displ = copyPC base := by
  rcases callSite with rfl | rfl | rfl
  · exact ⟨-5312#64, rfl, shift_target base⟩
  · exact ⟨-5368#64, rfl, key_target base⟩
  · exact ⟨-5384#64, rfl, value_target base⟩

def linkedState (base : Address) (i : Site) (s : State) : State :=
  (s.writeReg64 .lr (sitePC base i + 4)).setPC (copyPC base)

theorem enter_copy {base stop : Address} {s : State} (i : Site) (callSite : CopySite i)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (inside : s.pc ≠ stop)
    (pc : s.pc = sitePC base i) :
    Replay base stop s [.caller (observe s instructions[i.val]!)] (linkedState base i s) := by
  apply retire_at i loaded live inside pc
  obtain ⟨displ, op, target⟩ := linked_target base i callSite
  rw [op]
  change ((s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + displ)) = linkedState base i s
  rw [pc, target]
  rfl

theorem linked_resume (base : Address) (i : Site) (s : State) :
    Discv5.Copy.ARM64.continuation (linkedState base i s) = sitePC base i + 4 := by
  simp [Discv5.Copy.ARM64.continuation, linkedState, State.setPC, State.writeReg64, State.readReg64,
    RegFile.write, RegFile.read]

/-- Call the registered copy contract at a fetched linked BL. The result gives
the copied prefix, the frame outside its destination, and the exact retired
count for the child call. -/
theorem call_copy {base stop : Address} {s : State} (checked : CheckedCopy) (i : Site) (callSite : CopySite i)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (inside : s.pc ≠ stop)
    (pc : s.pc = sitePC base i) (loan : Discv5.Copy.ARM64.Entry (linkedState base i s)) :
    let child := linkedState base i s
    ∃ t copied, Replay base stop s (.caller (observe s instructions[i.val]! ) :: copied.map Event.copy) t ∧
      Discv5.Copy.ARM64.Completed child t copied ∧
      copied.length = 6 * (Discv5.Copy.ARM64.size child / 8) + 5 * (Discv5.Copy.ARM64.size child % 8) + 4 ∧
      Discv5.Copy.ARM64.readBytes t.mem (Discv5.Copy.ARM64.destination child) (Discv5.Copy.ARM64.size child) =
        Discv5.Copy.ARM64.readBytes child.mem (Discv5.Copy.ARM64.source child) (Discv5.Copy.ARM64.size child) ∧
      (∀ a, ¬ Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination child) (Discv5.Copy.ARM64.size child) a →
        t.mem.cells a = child.mem.cells a) ∧
      (∀ a, t.mem.perm a = child.mem.perm a) ∧
      Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept child := by
  let child := linkedState base i s
  obtain ⟨t, trace, native, _, length, _, _⟩ := checked.termination child loan
  have result := (checked.reference child t trace loan native).2
  have frame := (checked.memorySafety child t trace loan native).2
  have abi := (checked.abi child t trace loan native).2
  have run := enter_copy i callSite loaded live inside pc
  have copyRun : Replay base stop child (trace.map Event.copy) t := by
    have segment : Replay base stop child (trace.map Event.copy ++ []) t :=
      Replay.copy i callSite rfl (linked_resume base i s) native (.done _)
    simpa only [List.append_nil] using segment
  exact ⟨t, trace, run.append copyRun, native, length, result, frame.1, frame.2, abi⟩

end Discv5.EntrySet.ARM64
