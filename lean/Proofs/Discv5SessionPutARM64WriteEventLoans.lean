import Proofs.Discv5SessionPutARM64WriteEvents
import Proofs.Discv5CopyARM64Memory
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false

theorem restore_events_code (base sp : Address) (n : Nat) : ∀ start,
    start+n ≤ 5 → ∀ e ∈ restoreEvents base sp start n, ∃ i : Site, e.pc = sitePC base i := by
  induction n with
  | zero => simp [restoreEvents]
  | succ n ih =>
    intro start bound e h
    simp only [restoreEvents,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨⟨53+start,by omega⟩,rfl⟩
    · exact ih (start+1) (by omega) e h

theorem write_events_code (base : Address) (s : State) :
    ∀ e ∈ writeEvents base s, ∃ i : Site, e.pc = sitePC base i := by
  intro e h
  simp only [writeEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h) | (rfl | rfl)
  · exact ⟨43,rfl⟩
  · exact ⟨44,rfl⟩
  · exact ⟨45,rfl⟩
  · exact ⟨46,rfl⟩
  · exact ⟨47,rfl⟩
  · exact ⟨48,rfl⟩
  · exact ⟨49,rfl⟩
  · exact ⟨50,rfl⟩
  · exact ⟨51,rfl⟩
  · exact ⟨52,rfl⟩
  · exact restore_events_code base s.sp 5 0 (by decide) e h
  · exact ⟨58,rfl⟩
  · exact ⟨59,rfl⟩
theorem read16_of_halves (m : Memory) (a : Address)
    (h0 : m.canRead a 8 = true) (h1 : m.canRead (a+8#64) 8 = true) : m.canRead a 16 = true := by
  change m.canRead a (8+8) = true
  rw [Discv5.Copy.ARM64.canRead_split]
  simp [h0,h1]

theorem write16_of_halves (m : Memory) (a : Address)
    (h0 : m.canWrite a 8 = true) (h1 : m.canWrite (a+8#64) 8 = true) : m.canWrite a 16 = true := by
  unfold Memory.canWrite at *
  change m.allPerm _ a (8+8) = true
  rw [Discv5.Zero.ARM64.allPerm_split]
  simp [h0,h1]

def WriteEventPermission (s : State) (e : Access) : Prop :=
  (∀ a w, e.read = some (a,w) → s.mem.canRead a w = true) ∧
  (∀ a w, e.write = some (a,w) → s.mem.canWrite a w = true)

theorem restore_events_permission (base : Address) (s : State)
    (saved : ∀ j < 12, s.mem.canRead (s.sp+BitVec.ofNat 64 (8*j)) 8 = true) :
    ∀ e ∈ restoreEvents base s.sp 0 5, WriteEventPermission s e := by
  have r80 : s.mem.canRead (s.sp+80#64) 16 = true := read16_of_halves _ _ (by simpa using saved 10 (by decide)) (by simpa [BitVec.add_assoc] using saved 11 (by decide))
  have r64 : s.mem.canRead (s.sp+64#64) 16 = true := read16_of_halves _ _ (by simpa using saved 8 (by decide)) (by simpa [BitVec.add_assoc] using saved 9 (by decide))
  have r48 : s.mem.canRead (s.sp+48#64) 16 = true := read16_of_halves _ _ (by simpa using saved 6 (by decide)) (by simpa [BitVec.add_assoc] using saved 7 (by decide))
  have r32 : s.mem.canRead (s.sp+32#64) 16 = true := read16_of_halves _ _ (by simpa using saved 4 (by decide)) (by simpa [BitVec.add_assoc] using saved 5 (by decide))
  have r16 : s.mem.canRead (s.sp+16#64) 16 = true := read16_of_halves _ _ (by simpa using saved 2 (by decide)) (by simpa [BitVec.add_assoc] using saved 3 (by decide))
  intro e h
  simp only [restoreEvents,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [WriteEventPermission,restoreOffset,r80,r64,r48,r32,r16]

theorem write_events_permission {base stop : Address} {s : State}
    (ready : WriteReady base stop s) :
    ∀ e ∈ writeEvents base s, WriteEventPermission s e := by
  have r0 : s.mem.canRead (s.readReg64 (.gpr 21)) 16 = true := read16_of_halves _ _ ready.rd0 ready.rd1
  have r1 : s.mem.canRead (s.readReg64 (.gpr 22)) 16 = true := read16_of_halves _ _ ready.rd2 ready.rd3
  have w0 : s.mem.canWrite (s.readReg64 (.gpr 23)+72#64) 16 = true := write16_of_halves _ _ ready.wr0 ready.wr1
  have w1 : s.mem.canWrite (s.readReg64 (.gpr 23)+88#64) 16 = true := write16_of_halves _ _ ready.wr2 ready.wr3
  have saved0 : s.mem.canRead s.sp 16 = true := read16_of_halves _ _ (by simpa using ready.saved 0 (by decide)) (by simpa using ready.saved 1 (by decide))
  intro e h
  simp only [writeEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h) | (rfl | rfl)
  all_goals try (simp [WriteEventPermission,r0,r1,w0,w1,ready.counter,ready.clock,ready.marker,saved0])
  all_goals try exact restore_events_permission base s ready.saved e h
  all_goals first | exact r0 | exact r1 | exact w0 | exact w1 | exact ready.counter | exact ready.clock | exact ready.marker


end Discv5.SessionPut.ARM64
