import Proofs.Discv5BucketARM64Frame

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (writeBytes_append writeBytes_readable)

def saveOrder : Nat → Reg × Reg
  | 0 => (.gpr 29, .lr)
  | 1 => (.gpr 19, .gpr 20)
  | 2 => (.gpr 21, .gpr 22)
  | 3 => (.gpr 23, .gpr 24)
  | 4 => (.gpr 25, .gpr 26)
  | _ => (.gpr 27, .gpr 28)

def savedBytes (s : State) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => savedBytes s n ++
    (wordBytes (s.readReg64 (saveOrder n).1) ++ wordBytes (s.readReg64 (saveOrder n).2))

theorem saved_length (s : State) (n : Nat) : (savedBytes s n).length = 16 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [savedBytes, List.length_append, wordBytes, List.length_cons, List.length_nil, ih]
    omega

def firstPushed (s : State) : State :=
  ((s.setMem (s.mem.writeBytes (stack s).base (savedBytes s 1))).writeReg64 .sp (stack s).base).advancePC

def pushed (s : State) (n : Nat) : State :=
  let withStack := (s.setMem (s.mem.writeBytes (stack s).base (savedBytes s n))).writeReg64 .sp (stack s).base
  (withStack.writeReg64 (.gpr 29) (stack s).base).setPC (s.pc + BitVec.ofNat 64 (4 * (n + 1)))

def saveTrace (s : State) : Nat → List Access
  | 0 => []
  | n + 1 => saveTrace s n ++
    [⟨s.pc + BitVec.ofNat 64 (4 * (n + 2)), none, some ((stack s).base + BitVec.ofNat 64 (16 * (n + 1)), 16)⟩]

def setupTrace (s : State) : List Access :=
  [⟨s.pc, none, some ((stack s).base, 16)⟩, ⟨s.pc + 4, none, none⟩] ++ saveTrace s 5

theorem retire_at {s current next : State} (entry : Entry s) (i : Fin 18)
    (loaded : ImageLoaded s.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = s.pc + BitVec.ofNat 64 (4 * i.val))
    (exec : (program s.pc).evalInst instructions[i.val]! current = next) :
    Replay s.pc (continuation s) current [observe current instructions[i.val]!] next := by
  have internal : current.pc ≠ continuation s := by
    intro eq
    exact entry.continuationSeparate.1 (eq ▸ pc ▸ offset_in entry.callerCodeValid
      (show 4 * i.val < (callerCode s).size by change 4 * i.val < 72; have := i.isLt; omega))
  rw [← exec]
  exact .next running internal (by rw [pc]; exact image_fetch loaded i) (.done _)

set_option maxRecDepth 5000 in
theorem initial_pair {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) s [⟨s.pc, none, some ((stack s).base, 16)⟩] (firstPushed s) := by
  have aligns := sp_aligned entry.stackAligned
  have first : s.mem.canWrite (s.sp - 96#64) 8 = true := by
    simpa [stack] using stack_grant entry [] 0 8 (by decide)
  have second : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true :=
    stack_grant entry [] 8 8 (by decide)
  have stepped : (program s.pc).evalInst instructions[0]! s = firstPushed s := by
    change (program s.pc).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s = _
    rw [save_first _ _ aligns first second]
    unfold firstPushed savePair
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (stack s).base (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
        ((stack s).base + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
        (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (stack s).base).advancePC = _
    rw [← writeBytes_append]
    rfl
  have firstFetch := retire_at entry 0 entry.callerImage entry.running (by simp) stepped
  change Replay s.pc (continuation s) s
    [⟨s.pc, none, some (s.sp + (-96#64), 16)⟩] (firstPushed s) at firstFetch
  rw [← BitVec.sub_eq_add_neg] at firstFetch
  exact firstFetch

theorem assign_fp {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) (firstPushed s) [⟨s.pc + 4, none, none⟩] (pushed s 1) := by
  have loaded : ImageLoaded s.pc (firstPushed s).mem :=
    caller_image_after_pushes entry (by simp [saved_length])
  have step : (program s.pc).evalInst instructions[1]! (firstPushed s) = pushed s 1 := by
    change (program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPushed s) = _
    rw [add_imm]
    change ((firstPushed s).writeReg64 (.gpr 29) ((stack s).base + 0#64)).advancePC = _
    rw [BitVec.add_zero]
    change _ = _
    unfold firstPushed pushed
    simp only [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    rfl
  exact retire_at entry 1 loaded entry.running rfl step

private theorem pair_decode (k : Nat) (hk : 0 < k) (fit : k < 6) :
    instructions[k + 1]! =
      .stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k))) := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases one with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem pair_values (s : State) (k : Nat) (hk : 0 < k) (fit : k < 6) :
    (pushed s k).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      (pushed s k).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases one with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1600000 in
theorem save_next {s : State} (entry : Entry s) (k : Nat) (positive : 0 < k) (fit : k < 6) :
    Replay s.pc (continuation s) (pushed s k)
      [⟨s.pc + BitVec.ofNat 64 (4 * (k + 1)), none, some ((stack s).base + BitVec.ofNat 64 (16 * k), 16)⟩]
      (pushed s (k + 1)) := by
  let i : Fin 18 := ⟨k + 1, by omega⟩
  let saved := savedBytes s k
  let a := (stack s).base + BitVec.ofNat 64 (16 * k)
  have load : ImageLoaded s.pc (pushed s k).mem :=
    caller_image_after_pushes entry (bytes := savedBytes s k) (by rw [saved_length]; omega)
  have align : (pushed s k).spAligned = true := sp_aligned (stack_aligned entry)
  have left : (pushed s k).mem.canWrite a 8 = true :=
    stack_grant entry saved (16 * k) 8 (by omega)
  have right : (pushed s k).mem.canWrite (a + 8) 8 = true := by
    change (pushed s k).mem.canWrite ((stack s).base + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_grant entry saved (16 * k + 8) 8 (by omega)
  have merged := append_word_pair s.mem (stack s).base saved
    (s.readReg64 (saveOrder k).1) (s.readReg64 (saveOrder k).2)
  change ((((s.mem.writeBytes (stack s).base (savedBytes s k)).write64
      ((stack s).base + BitVec.ofNat 64 (savedBytes s k).length) (s.readReg64 (saveOrder k).1)).write64
      ((stack s).base + BitVec.ofNat 64 (savedBytes s k).length + 8) (s.readReg64 (saveOrder k).2))) =
    s.mem.writeBytes (stack s).base (savedBytes s (k + 1)) at merged
  rw [saved_length] at merged
  have executed : (program s.pc).evalInst instructions[i.val]! (pushed s k) = pushed s (k + 1) := by
    change (program s.pc).evalInst instructions[k + 1]! (pushed s k) = _
    rw [pair_decode k positive fit, save_offset _ _ _ _ _ align left right]
    obtain ⟨aValue, bValue⟩ := pair_values s k positive fit
    unfold savePair
    rw [aValue, bValue]
    change ((pushed s k).setMem (((s.mem.writeBytes (stack s).base saved).write64 a
      (s.readReg64 (saveOrder k).1)).write64 (a + 8) (s.readReg64 (saveOrder k).2))).advancePC = _
    rw [merged]
    have pc : s.pc + BitVec.ofNat 64 (4 * (k + 1)) + 4#64 = s.pc + BitVec.ofNat 64 (4 * (k + 1 + 1)) := by
      rw [BitVec.add_assoc]
      change s.pc + (BitVec.ofNat 64 (4 * (k + 1)) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add, show 4 * (k + 1) + 4 = 4 * (k + 1 + 1) by omega]
    simp only [pushed, State.setMem, State.setPC, State.advancePC, pc]
    rfl
  have retired := retire_at entry i load entry.running rfl executed
  change Replay s.pc (continuation s) (pushed s k) [observe (pushed s k) instructions[k + 1]!] (pushed s (k + 1)) at retired
  rw [pair_decode k positive fit] at retired
  exact retired

theorem saves {s : State} (entry : Entry s) (n : Nat) (bound : n ≤ 5) :
    Replay s.pc (continuation s) (pushed s 1) (saveTrace s n) (pushed s (n + 1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    exact (ih (by omega)).append (save_next entry (n + 1) (by omega) (by omega))

theorem setup {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) s (setupTrace s) (pushed s 6) :=
  (initial_pair entry).append ((assign_fp entry).append (saves entry 5 (by decide)))

def prepared (s : State) : State :=
  ((pushed s 6).writeReg64 .x0 (localId s).base).advancePC

def entered (s : State) : State :=
  ((prepared s).writeReg64 .lr (resume s.pc)).setPC (target s.pc)

theorem invoke {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) (pushed s 6)
      [⟨s.pc + 28, none, none⟩, ⟨s.pc + 32, none, none⟩] (entered s) := by
  have loaded := caller_image_after_pushes entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have prepare : (program s.pc).evalInst instructions[7]! (pushed s 6) = prepared s := by
    change (program s.pc).evalInst (.addSubImm .W64 .ADD .x0 .x0 72 false) (pushed s 6) = _
    rw [add_imm]
    rfl
  have jump : (program s.pc).evalInst instructions[8]! (prepared s) = entered s := by
    change (((prepared s).writeReg64 .lr ((prepared s).pc + 4#64)).setPC ((prepared s).pc + (-7712#64))) = _
    have pc : (prepared s).pc = s.pc + 32 := by
      change s.pc + 28 + 4 = _
      rw [BitVec.add_assoc]
      rfl
    rw [pc, call_target]
    change ((prepared s).writeReg64 .lr (s.pc + 32 + 4)).setPC (target s.pc) = _
    rw [call_resume]
    rfl
  have first := retire_at (current := pushed s 6) entry 7 loaded entry.running rfl prepare
  have pc : (prepared s).pc = s.pc + 32 := by
    change s.pc + 28 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have second := retire_at (current := prepared s) entry 8 loaded entry.running pc jump
  have obs : observe (prepared s) instructions[8]! = ⟨s.pc + 32, none, none⟩ := by
    change Access.mk (prepared s).pc none none = _
    rw [pc]
  change Replay s.pc (continuation s) (prepared s) [observe (prepared s) instructions[8]!] (entered s) at second
  rw [obs] at second
  exact first.append second

theorem log_entry {s : State} (entry : Entry s) : Discv5.LogDistance.ARM64.Entry (entered s) := by
  let bytes := savedBytes s 6
  have size : bytes.length ≤ 96 := by rw [saved_length]; decide
  have left : Discv5.LogDistance.ARM64.leftBuffer (entered s) = localId s := rfl
  have right : Discv5.LogDistance.ARM64.rightBuffer (entered s) = candidateId s := rfl
  have resumeHere : (resume s.pc).toNat % 4 = 0 ∧ (entered s).mem.canExec (resume s.pc) 4 = true := by
    have loaded := caller_image_after_pushes entry size 9
    exact ⟨loaded.1, loaded.2.1⟩
  have resumeOutside : ¬(calleeCode s).Contains (resume s.pc) := by
    intro point
    exact entry.separateCode _ point (offset_in entry.callerCodeValid (i := 36) (by change 36 < 72; decide))
  refine ⟨entry.running, callee_image_after_pushes entry size, entry.calleeCodeValid, left.symm ▸ entry.localIdValid,
    right.symm ▸ entry.candidateIdValid, ?_, ?_, stack_aligned entry, resumeOutside, resumeHere.1, resumeHere.2⟩
  · intro i hi
    rw [left]
    change (s.mem.writeBytes (stack s).base bytes).canRead ((localId s).base + BitVec.ofNat 64 (8 * i)) 8 = true
    rw [writeBytes_readable]
    · exact entry.localIdRead i hi
    · intro address read spilled
      obtain ⟨j, hj, atRead⟩ := read
      obtain ⟨k, hk, atStack⟩ := spilled
      have inStack : (stack s).Contains address := atStack.symm ▸ offset_in (stack_valid entry) (by
        change k < 96
        omega)
      apply (entry.stackSeparate _ inStack).2.2.1
      rw [atRead, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact offset_in entry.localIdValid (by change 8 * i + j < 32; omega)
  · intro i hi
    rw [right]
    change (s.mem.writeBytes (stack s).base bytes).canRead ((candidateId s).base + BitVec.ofNat 64 (8 * i)) 8 = true
    rw [writeBytes_readable]
    · exact entry.candidateIdRead i hi
    · intro address read spilled
      obtain ⟨j, hj, atRead⟩ := read
      obtain ⟨k, hk, atStack⟩ := spilled
      have inStack : (stack s).Contains address := atStack.symm ▸ offset_in (stack_valid entry) (by
        change k < 96
        omega)
      apply (entry.stackSeparate _ inStack).2.2.2
      rw [atRead, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact offset_in entry.candidateIdValid (by change 8 * i + j < 32; omega)

end Discv5.Bucket.ARM64
