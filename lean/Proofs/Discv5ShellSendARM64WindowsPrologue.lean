import Proofs.Discv5ShellSendARM64WindowsReplay
import Proofs.Discv5SendPacketARM64Stack
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (allPerm_split)
open Discv5.Copy.ARM64 (writeBytes_allPerm writeBytes_append writeBytes_outside writeBytes_perm)
open Discv5.Bucket.ARM64 (wordBytes write64_bytes saveOrder savedBytes saved_length
  add_imm sp_aligned savePair offset_in read32_agrees save_offset append_word_pair)

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def savesBase (s : State) : Address := s.sp - 64#64

theorem savesBase_eq (s : State) : savesBase s = (frame s).base + 128#64 := by
  simp [savesBase, frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]

def firstPushed (s : State) : State :=
  ((s.setMem (s.mem.writeBytes (savesBase s) (savedBytes s 1))).writeReg64 .sp (savesBase s)).advancePC

def pushed (s : State) (n : Nat) : State :=
  let withStack := (s.setMem (s.mem.writeBytes (savesBase s) (savedBytes s n))).writeReg64 .sp (savesBase s)
  (withStack.writeReg64 (.gpr 29) (savesBase s)).setPC (s.pc + BitVec.ofNat 64 (4 * (n + 1)))

theorem stack_grant {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) (bytes : List (BitVec 8)) (off w : Nat)
    (fits : off + w ≤ 64) :
    (s.mem.writeBytes (savesBase s) bytes).canWrite (savesBase s + BitVec.ofNat 64 off) w = true := by
  have outer : s.mem.canWrite (savesBase s) 64 = true := by
    have granted := write_permission (MemoryFrame.same (s := s) rfl)
      (entry.write (frame s) (by simp)) (off := 128) (width := 64) (by change 128 + 64 ≤ 192; decide)
    exact savesBase_eq s ▸ granted
  unfold Memory.canWrite at outer ⊢
  rw [writeBytes_allPerm]
  have split : 64 = off + (w + (64 - off - w)) := by omega
  rw [split, allPerm_split (p := off)] at outer
  have remaining := (Bool.and_eq_true_iff.mp outer).2
  rw [allPerm_split (p := w)] at remaining
  exact (Bool.and_eq_true_iff.mp remaining).1

theorem stack_prefix_outside {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) {bytes : List (BitVec 8)}
    (size : bytes.length ≤ 64) {p : Address} (outside : ¬(frame s).Contains p) :
    (s.mem.writeBytes (savesBase s) bytes).cells p = s.mem.cells p := by
  apply writeBytes_outside
  rintro ⟨i, hi, rfl⟩
  apply outside
  rw [savesBase_eq, BitVec.add_assoc, ← show BitVec.ofNat 64 128 = 128#64 from rfl,
    ← BitVec.ofNat_add]
  exact offset_in (entry.valid (frame s) (by simp)) (by change 128 + i < 192; omega)

private theorem pushes_readable (m : Memory) (address a : Address) (bytes : List (BitVec 8))
    (n : Nat) (readable : m.canRead a n = true) :
    (m.writeBytes address bytes).canRead a n = true := by
  induction bytes generalizing m address with
  | nil => exact readable
  | cons byte rest ih =>
    exact ih _ _ (Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ readable)

theorem caller_frame_after_pushes {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s)
    {bytes : List (BitVec 8)} (size : bytes.length ≤ 64) {t : State}
    (mem : t.mem = s.mem.writeBytes (savesBase s) bytes) : MemoryFrame s t := by
  refine ⟨?_, fun a => ?_, fun a n granted => ?_⟩
  · intro a outside
    rw [mem]
    exact stack_prefix_outside entry size (fun stack => outside (.inl stack))
  · rw [mem, writeBytes_perm]
  · rw [mem]
    exact pushes_readable _ _ _ _ _ granted

private theorem save_first (base : Address) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp - 64#64) 8 = true)
    (right : s.mem.canWrite (s.sp - 64#64 + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64))) s =
      ((savePair s (s.sp - 64#64) (.gpr 29) .lr).writeReg64 .sp (s.sp - 64#64)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + (-64#64)) 8 && s.mem.canWrite (s.sp + (-64#64) + 8) 8) then _ else _) = _
  rw [← BitVec.sub_eq_add_neg, left, right]
  change ((savePair s (s.sp + (-64#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp + (-64#64))).advancePC = _
  rw [← BitVec.sub_eq_add_neg]

theorem initial_pair {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle s [.ordinary ⟨s.pc, none, some (savesBase s, 16)⟩] [] .idle (firstPushed s) := by
  have aligns := sp_aligned entry.stackAligned
  have first : s.mem.canWrite (s.sp - 64#64) 8 = true := by
    simpa [savesBase] using stack_grant entry [] 0 8 (by decide)
  have second : s.mem.canWrite (s.sp - 64#64 + 8) 8 = true :=
    stack_grant entry [] 8 8 (by decide)
  have stepped : (program s.pc).evalInst instructions[0]! s = firstPushed s := by
    change (program s.pc).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64))) s = _
    rw [save_first _ _ aligns first second]
    unfold firstPushed savePair
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (savesBase s) (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
        (savesBase s + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
        (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (savesBase s)).advancePC = _
    rw [← writeBytes_append]
    rfl
  have firstFetch := retire entry env .idle ⟨0, by decide⟩ ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ h => h⟩ entry.running ((BitVec.add_zero _).symm) stepped
  change Replay env s.pc (continuation s) sendAPI errorAPI .idle s
    [.ordinary ⟨s.pc, none, some (s.sp + (-64#64), 16)⟩] [] .idle (firstPushed s) at firstFetch
  rw [← BitVec.sub_eq_add_neg] at firstFetch
  exact firstFetch

theorem assign_fp {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle (firstPushed s) [.ordinary ⟨s.pc + 4, none, none⟩] [] .idle (pushed s 1) := by
  have stable : MemoryFrame s (firstPushed s) :=
    caller_frame_after_pushes entry (by rw [saved_length]; decide) rfl
  have step : (program s.pc).evalInst instructions[1]! (firstPushed s) = pushed s 1 := by
    change (program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPushed s) = _
    change (Discv5.Bucket.ARM64.program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPushed s) = _
    rw [add_imm]
    change ((firstPushed s).writeReg64 (.gpr 29) (savesBase s + 0#64)).advancePC = _
    rw [BitVec.add_zero]
    unfold firstPushed pushed
    simp only [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    rfl
  exact retire entry env .idle ⟨1, by decide⟩ stable entry.running rfl step

theorem frame_aligned {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) : (savesBase s).toNat % 16 = 0 := by
  change (s.sp - 64#64).toNat % 16 = 0
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ s.sp.toNat; have := entry.stackRoom; omega)]
  change (s.sp.toNat - 64) % 16 = 0
  have aligned := entry.stackAligned
  have room := entry.stackRoom
  omega

private theorem pair_decode (k : Nat) (hk : 0 < k) (fit : k < 4) :
    instructions[k + 1]! =
      .stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k))) := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases one with rfl | rfl | rfl <;> rfl

private theorem pair_values (s : State) (k : Nat) (hk : 0 < k) (fit : k < 4) :
    (pushed s k).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      (pushed s k).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases one with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1600000 in
theorem save_next {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) (k : Nat) (positive : 0 < k) (fit : k < 4) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle (pushed s k)
      [.ordinary ⟨s.pc + BitVec.ofNat 64 (4 * (k + 1)), none, some (savesBase s + BitVec.ofNat 64 (16 * k), 16)⟩]
      [] .idle (pushed s (k + 1)) := by
  let i : Site := ⟨k + 1, by change k + 1 < 43; omega⟩
  let saved := savedBytes s k
  let a := savesBase s + BitVec.ofNat 64 (16 * k)
  have stable : MemoryFrame s (pushed s k) :=
    caller_frame_after_pushes entry (bytes := savedBytes s k) (by rw [saved_length]; omega) rfl
  have align : (pushed s k).spAligned = true := sp_aligned (frame_aligned entry)
  have left : (pushed s k).mem.canWrite a 8 = true :=
    stack_grant entry saved (16 * k) 8 (by omega)
  have right : (pushed s k).mem.canWrite (a + 8) 8 = true := by
    change (pushed s k).mem.canWrite (savesBase s + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_grant entry saved (16 * k + 8) 8 (by omega)
  have merged := append_word_pair s.mem (savesBase s) saved
    (s.readReg64 (saveOrder k).1) (s.readReg64 (saveOrder k).2)
  change ((((s.mem.writeBytes (savesBase s) (savedBytes s k)).write64
      (savesBase s + BitVec.ofNat 64 (savedBytes s k).length) (s.readReg64 (saveOrder k).1)).write64
      (savesBase s + BitVec.ofNat 64 (savedBytes s k).length + 8) (s.readReg64 (saveOrder k).2))) =
    s.mem.writeBytes (savesBase s) (savedBytes s (k + 1)) at merged
  rw [saved_length] at merged
  have executed : (program s.pc).evalInst instructions[i.val]! (pushed s k) = pushed s (k + 1) := by
    change (program s.pc).evalInst instructions[k + 1]! (pushed s k) = _
    rw [pair_decode k positive fit]
    change (Discv5.Bucket.ARM64.program s.pc).evalInst
      (.stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k)))) (pushed s k) = _
    rw [save_offset _ _ _ _ _ align left right]
    obtain ⟨aValue, bValue⟩ := pair_values s k positive fit
    unfold savePair
    rw [aValue, bValue]
    change ((pushed s k).setMem (((s.mem.writeBytes (savesBase s) saved).write64 a
      (s.readReg64 (saveOrder k).1)).write64 (a + 8) (s.readReg64 (saveOrder k).2))).advancePC = _
    rw [merged]
    have pc : s.pc + BitVec.ofNat 64 (4 * (k + 1)) + 4#64 = s.pc + BitVec.ofNat 64 (4 * (k + 1 + 1)) := by
      rw [BitVec.add_assoc]
      change s.pc + (BitVec.ofNat 64 (4 * (k + 1)) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add, show 4 * (k + 1) + 4 = 4 * (k + 1 + 1) by omega]
    simp only [pushed, State.setMem, State.setPC, State.advancePC, pc]
    rfl
  have retired := retire entry env .idle i stable entry.running rfl executed
  change Replay env s.pc (continuation s) sendAPI errorAPI .idle (pushed s k)
    [.ordinary (Discv5.ShellSockaddr.ARM64.observe instructions[k + 1]! (pushed s k))] []
    .idle (pushed s (k + 1)) at retired
  rw [pair_decode k positive fit] at retired
  exact retired


def saveTrace (s : State) : Nat → List Observation
  | 0 => []
  | n + 1 => saveTrace s n ++
    [.ordinary ⟨s.pc + BitVec.ofNat 64 (4 * (n + 2)), none,
      some (savesBase s + BitVec.ofNat 64 (16 * (n + 1)), 16)⟩]

def setupTrace (s : State) : List Observation :=
  [.ordinary ⟨s.pc, none, some (savesBase s, 16)⟩, .ordinary ⟨s.pc + 4, none, none⟩] ++ saveTrace s 3

theorem saves {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) (n : Nat) (bound : n ≤ 3) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle (pushed s 1) (saveTrace s n) [] .idle (pushed s (n + 1)) := by
  induction n with
  | zero => exact .done _ _
  | succ n ih =>
    exact (ih (by omega)).append (save_next entry env (n + 1) (by omega) (by omega))

theorem setup {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle s (setupTrace s) [] .idle (pushed s 4) :=
  (initial_pair entry env).append ((assign_fp entry env).append (saves entry env 3 (by decide)))

def reserved (s : State) : State :=
  ((pushed s 4).writeReg64 .sp (frame s).base).setPC (sitePC s.pc 6)

theorem reserve {sendAPI errorAPI table socket act s}
    (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle (pushed s 4)
      [.ordinary ⟨sitePC s.pc 5, none, none⟩] [] .idle (reserved s) := by
  have stable : MemoryFrame s (pushed s 4) :=
    caller_frame_after_pushes entry (bytes := savedBytes s 4) (by rw [saved_length]; decide) rfl
  have stepped : (program s.pc).evalInst instructions[5]! (pushed s 4) = reserved s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.addSubImm .W64 .SUB .sp .sp 128 false)
      (pushed s 4) = reserved s
    rw [Discv5.Action.ARM64.sub_imm]
    have stack : savesBase s - 128#64 = (frame s).base := by
      simp only [savesBase, frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    change ((pushed s 4).writeReg64 .sp (savesBase s - 128#64)).advancePC = reserved s
    rw [stack]
    change ((pushed s 4).writeReg64 .sp (frame s).base).setPC ((s.pc + 20#64) + 4#64) = reserved s
    rw [BitVec.add_assoc]
    rfl
  exact retire entry env .idle ⟨5, by decide⟩ stable entry.running rfl stepped

end Discv5.ShellSend.ARM64.Windows
