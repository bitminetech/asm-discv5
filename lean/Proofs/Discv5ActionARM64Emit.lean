import Proofs.Discv5ActionARM64Return
import Proofs.Discv5ZeroARM64Replay
import Proofs.Discv5BucketARM64Replay

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed slot offset_in read64_same wordBytes write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside)
open Discv5.Zero.ARM64 (wholeCall kept_status fill)

theorem SavedWords.write_buffer {actual : Nat} {s : State} (entry : Entry actual s)
    {m : Memory} (prior : SavedWords s m) (base : Address) (bytes : List (BitVec 8))
    (writes : ContainsSpan (loan s) base bytes.length) : SavedWords s (m.writeBytes base bytes) := by
  have word (i : Nat) (fit : i < 12) :
      (m.writeBytes base bytes).read64 (slot (frame s).base i) = m.read64 (slot (frame s).base i) := by
    apply read64_same
    intro j bj
    apply writeBytes_outside
    rintro ⟨k, within, hit⟩
    have stackByte : (frame s).Contains (slot (frame s).base i + BitVec.ofNat 64 j) :=
      group_span (stack_ok entry) (offset := 8 * i) (width := 8)
        (by change 8 * i + 8 ≤ 96; omega) j bj
    exact (entry.frameApart _ stackByte).2.2.2 (hit.symm ▸ writes k within)
  intro i fit
  rw [word (2 * i) (by omega), word (2 * i + 1) (by omega)]
  exact prior i fit

private theorem count_span {actual : Nat} {s : State} (entry : Entry actual s) :
    ContainsSpan (loan s) (countField s) 8 := by
  have enough := entry.usedFits
  rw [← entry.sizeHeader] at enough
  change 24 + used s ≤ capacity s at enough
  exact group_span (borrow_valid entry) (offset := 16) (by change 16 + 8 ≤ capacity s; omega)

theorem saved_counted {actual : Nat} {s : State} (entry : Entry actual s) : SavedWords s (counted s) := by
  rw [counted, write64_bytes]
  exact (saved_six s).write_buffer entry _ _ (count_span entry)

def cleared (s : State) : Memory := fill (counted s) (output s) (size s)

theorem cleared_frame {actual : Nat} {s : State} (entry : Entry actual s) (fit : size s ≤ available s) :
    MemoryFrame s (cleared s) := by
  unfold cleared fill
  apply (counted_frame entry).write
  intro i hi
  rw [List.length_replicate] at hi
  exact .inr (allocated_output entry fit i hi)

theorem saved_cleared {actual : Nat} {s : State} (entry : Entry actual s) (fit : size s ≤ available s) :
    SavedWords s (cleared s) := by
  apply (saved_counted entry).write_buffer entry
  simpa only [List.length_replicate] using allocated_output entry fit

def recordMemory (s : State) : Memory :=
  ((cleared s).write64 (output s) (s.readReg64 .x2)).write64 (output s + 8#64) (kind s)

theorem header_piece {actual : Nat} {s : State} (entry : Entry actual s) (fit : size s ≤ available s)
    (offset : Nat) (piece : offset + 8 ≤ actionHeader) :
    ContainsSpan (loan s) (output s + BitVec.ofNat 64 offset) 8 := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have minimum := entry.requestFitsHeader
  exact allocated_output entry fit (offset + i) (by omega)

theorem header_write {actual : Nat} {s : State} {m : Memory} (entry : Entry actual s)
    (openMem : MemoryFrame s m) (fit : size s ≤ available s) (offset : Nat) (piece : offset + 8 ≤ actionHeader) :
    m.canWrite (output s + BitVec.ofNat 64 offset) 8 = true := by
  have enough := capacity_success entry fit
  rw [entry.sizeHeader] at enough
  have minimum := entry.requestFitsHeader
  unfold Memory.canWrite
  rw [write_permission _ _ _ _ openMem.permissions]
  unfold output
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact slice_write s.mem (buffer s) actual (bufferHeader + used s + offset) 8 entry.bufferWritable (by omega)

theorem written_frame {actual : Nat} {s : State} (entry : Entry actual s) (fit : size s ≤ available s) :
    MemoryFrame s (recordMemory s) ∧ SavedWords s (recordMemory s) := by
  unfold recordMemory
  rw [write64_bytes, write64_bytes]
  have left : ContainsSpan (loan s) (output s) 8 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using header_piece entry fit 0 (by decide)
  have right := header_piece entry fit 8 (by decide)
  let leftBytes := wordBytes (s.readReg64 .x2)
  let rightBytes := wordBytes (kind s)
  let leftMem := (cleared s).writeBytes (output s) leftBytes
  have firstFrame : MemoryFrame s leftMem :=
    (cleared_frame entry fit).write (output s) leftBytes (fun i hi => .inr (left i hi))
  have firstSaved : SavedWords s leftMem := (saved_cleared entry fit).write_buffer entry (output s) leftBytes left
  exact ⟨firstFrame.write (output s + 8#64) rightBytes (fun i hi => .inr (right i hi)),
    firstSaved.write_buffer entry (output s + 8#64) rightBytes right⟩

theorem zero_replay (callee : Discv5.Baseline.Equal Discv5.Zero.ARM64.requirements)
    {actual : Nat} {s : State} (entry : Entry actual s) (fit : size s ≤ available s) :
    ∃ t, Discv5.Zero.ARM64.Completed (calleeEntry s) t
      (Discv5.Zero.ARM64.callTrace (childBase s.pc) (output s) (size s)) ∧
      t.mem = cleared s ∧ t.pc = resumePC s.pc ∧
      Discv5.Zero.ARM64.kept t = Discv5.Zero.ARM64.kept (calleeEntry s) := by
  have ready := zero_entry entry fit
  obtain ⟨t, run, pc, tags, mem, _, _⟩ := wholeCall ready.cursor rfl
  have ended : Discv5.Zero.ARM64.Completed (calleeEntry s) t
      (Discv5.Zero.ARM64.callTrace (childBase s.pc) (output s) (size s)) :=
    ⟨run, pc, (kept_status tags).trans entry.running⟩
  obtain ⟨back, keeps⟩ := callee.abi _ _ _ ready ended
  exact ⟨t, ended, mem, back, keeps⟩

theorem zero_kept_gpr {s t : State} (same : Discv5.Zero.ARM64.kept t = Discv5.Zero.ARM64.kept s)
    (r : BitVec 5) (not0 : r ≠ 0#5) (not1 : r ≠ 1#5) : t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have fields := congrArg (fun u : State => u.readReg64 (.gpr r)) same
  unfold Discv5.Zero.ARM64.kept at fields
  by_cases zero : r = 31#5
  · simp [State.readReg64, zero]
  · simpa [State.readReg64, RegFile.read, zero, not0, not1] using fields

def emitTrace (s : State) : List Access :=
  [⟨sitePC s.pc 25, none, some (output s, 8)⟩,
   ⟨sitePC s.pc 26, none, some (output s + 8#64, 8)⟩, plain s 27]

def oneHeader (s : State) : Memory := (cleared s).write64 (output s) (s.readReg64 .x2)

def emitted (s t : State) : State :=
  writeAt (t.setMem (recordMemory s)) 0 (output s) (retirePC s.pc)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
theorem emit {actual : Nat} {s t : State} (entry : Entry actual s) (fit : size s ≤ available s)
    (resume : t.pc = resumePC s.pc) (mem : t.mem = cleared s)
    (preserved : Discv5.Zero.ARM64.kept t = Discv5.Zero.ARM64.kept (calleeEntry s)) :
    Replay s.pc (continuation s) t (emitTrace s) (emitted s t) ∧ ReadyToReturn s (emitted s t) := by
  let u26 := (t.setMem (oneHeader s)).setPC (sitePC s.pc 26)
  let u27 := (u26.setMem (recordMemory s)).setPC (sitePC s.pc 27)
  have running : t.status = .Running := (kept_status preserved).trans entry.running
  have savedSP : t.sp = (frame s).base := congrArg State.sp preserved
  have a : t.readReg64 (.gpr 22) = output s := zero_kept_gpr preserved 22 (by decide) (by decide)
  have n : t.readReg64 (.gpr 20) = s.readReg64 .x2 := zero_kept_gpr preserved 20 (by decide) (by decide)
  have k : t.readReg64 (.gpr 19) = kind s := zero_kept_gpr preserved 19 (by decide) (by decide)
  have working : MemoryFrame s t.mem := by rw [mem]; exact cleared_frame entry fit
  have sizeGrant : t.mem.canWrite (t.readReg64 (.gpr 22) + 0#64) 8 = true := by
    rw [a]
    exact header_write entry working fit 0 (by decide)
  have sizeEffect : (program s.pc).evalInst instructions[25]! t = u26 := by
    have h := store_gpr s.pc t 20 22 0 sizeGrant
    change (program s.pc).evalInst instructions[25]! t =
      (t.setMem (t.mem.write64 (t.readReg64 (.gpr 22) + 0#64) (t.readReg64 (.gpr 20)))).advancePC at h
    rw [h, a, n, mem, BitVec.add_zero]
    change (t.setMem (oneHeader s)).setPC (t.pc + 4#64) = _
    rw [resume, show resumePC s.pc = sitePC s.pc 25 from rfl, site_advance]
  have first := scalar_site (u := t) entry working 25 running resume
    ⟨sitePC s.pc 25, none, some (output s, 8)⟩ sizeEffect (by
      change (⟨t.pc, none, some (t.readReg64 (.gpr 22) + 0#64, 8)⟩ : Access) = _
      rw [resume, show resumePC s.pc = sitePC s.pc 25 from rfl, a, BitVec.add_zero])
  have headerFrame : MemoryFrame s (oneHeader s) := by
    unfold oneHeader
    rw [write64_bytes]
    apply (cleared_frame entry fit).write
    intro i hi
    have inside := header_piece entry fit 0 (by decide) i hi
    exact .inr (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inside)
  have kindGrant : u26.mem.canWrite (u26.readReg64 (.gpr 22) + 8#64) 8 = true := by
    change (oneHeader s).canWrite (t.readReg64 (.gpr 22) + 8#64) 8 = true
    rw [a]
    exact header_write entry headerFrame fit 8 (by decide)
  have kindEffect : (program s.pc).evalInst instructions[26]! u26 = u27 := by
    have h := store_gpr s.pc u26 19 22 8 kindGrant
    change (program s.pc).evalInst instructions[26]! u26 = (u26.setMem
      ((oneHeader s).write64 (t.readReg64 (.gpr 22) + 8#64) (t.readReg64 (.gpr 19)))).advancePC at h
    rw [h, a, k]
    change (u26.setMem (recordMemory s)).setPC (sitePC s.pc 26 + 4#64) = _
    rw [site_advance]
  have second := scalar_site (u := u26) entry headerFrame 26 running rfl
    ⟨sitePC s.pc 26, none, some (output s + 8#64, 8)⟩ kindEffect (by
      change (⟨sitePC s.pc 26, none, some (t.readReg64 (.gpr 22) + 8#64, 8)⟩ : Access) = _
      rw [a])
  obtain ⟨done, saved⟩ := written_frame entry fit
  have value : (program s.pc).evalInst instructions[27]! u27 = (u27.writeReg64 .x0 (output s)).advancePC := by
    have h := move_gpr s.pc u27 .x0 (.gpr 22)
    change (program s.pc).evalInst instructions[27]! u27 = (u27.writeReg64 .x0 (t.readReg64 (.gpr 22))).advancePC at h
    rwa [a] at h
  have last := write_site (u := u27) entry done 27 running rfl 0 (output s) none value rfl
  exact ⟨(first.append second).append last, ⟨rfl, running, savedSP, done, saved⟩⟩

end Discv5.Action.ARM64
