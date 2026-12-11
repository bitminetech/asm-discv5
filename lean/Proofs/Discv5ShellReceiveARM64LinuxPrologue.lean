import Proofs.Discv5ShellReceiveARM64LinuxMemory
import Proofs.Discv5SendPacketARM64Stack

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (wordBytes write64_bytes saveOrder savedBytes saved_length
  add_imm sp_aligned savePair offset_in save_offset append_word_pair)
open Discv5.Copy.ARM64 (writeBytes_append writeBytes_outside writeBytes_perm)

def localBase (s : State) : Address := s.sp - 224

def firstPush (s : State) : State :=
  ((s.setMem (s.mem.writeBytes (localBase s) (savedBytes s 1))).writeReg64 .sp (localBase s)).advancePC

def pushed (s : State) (n : Nat) : State :=
  let withStack := (s.setMem (s.mem.writeBytes (localBase s) (savedBytes s n))).writeReg64 .sp (localBase s)
  (withStack.writeReg64 (.gpr 29) (localBase s)).setPC (s.pc + BitVec.ofNat 64 (4 * (n + 1)))

theorem local_start (s : State) : localBase s = (frame s).base + 16 := by
  simp only [localBase, frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem local_aligned {table socket deadline s} (entry : Entry table socket deadline s) :
    (localBase s).toNat % 16 = 0 := by
  rw [localBase, BitVec.toNat_sub_of_le (by change 224 ≤ s.sp.toNat; have := entry.stackRoom; omega)]
  change (s.sp.toNat - 224) % 16 = 0
  have aligned := entry.stackAligned
  have room := entry.stackRoom
  omega

theorem local_span {table socket deadline s} (entry : Entry table socket deadline s)
    {off width : Nat} (fits : off + width ≤ 224) :
    ∀ j < width, (frame s).Contains (localBase s + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  intro j inside
  rw [local_start, BitVec.add_assoc ((frame s).base), ← show BitVec.ofNat 64 16 = 16 from rfl, ← BitVec.ofNat_add]
  exact offset_span (entry.regions _ (by simp [writableRegions])) (off := 16+off) (width := width) (by
    change 16 + off + width ≤ 240
    omega) j inside

theorem local_writable {table socket deadline s u} (entry : Entry table socket deadline s)
    (stable : Frame s u) {off width : Nat} (fits : off + width ≤ 224) :
    u.mem.canWrite (localBase s + BitVec.ofNat 64 off) width = true := by
  rw [local_start, BitVec.add_assoc, ← show BitVec.ofNat 64 16 = 16 from rfl, ← BitVec.ofNat_add]
  exact write_permission stable (entry.writes _ (by simp [writableRegions])) (off := 16+off)
    (by change 16 + off + width ≤ 240; omega)

theorem local_read_loan {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) {off width : Nat} (fits : off + width ≤ 224) :
    ReadLoan s t (localBase s + BitVec.ofNat 64 off) width := by
  rw [local_start, BitVec.add_assoc, ← show BitVec.ofNat 64 16 = 16 from rfl, ← BitVec.ofNat_add]
  exact read_loan e stable (r := frame s) (by simp [readableRegions])
    (by change 16 + off + width ≤ 240; omega)

theorem local_write_loan {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) {off width : Nat} (fits : off + width ≤ 224) :
    WriteLoan s t (localBase s + BitVec.ofNat 64 off) width :=
  ⟨fun j inside => ⟨frame s, by simp [writableRegions], local_span e fits j inside⟩,
    local_writable e stable fits⟩

private theorem pushes_readable (m : Memory) (address a : Address) (bytes : List (BitVec 8))
    (n : Nat) (readable : m.canRead a n = true) :
    (m.writeBytes address bytes).canRead a n = true := by
  induction bytes generalizing m address with
  | nil => exact readable
  | cons byte rest ih =>
    exact ih _ _ (Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ readable)

theorem pushed_frame {table socket deadline s t} (entry : Entry table socket deadline s)
    {bytes : List (BitVec 8)} (size : bytes.length ≤ 224)
    (mem : t.mem = s.mem.writeBytes (localBase s) bytes) : Frame s t := by
  refine ⟨?_, fun a => ?_, fun a n granted => ?_⟩
  · intro a outside
    rw [mem]
    apply writeBytes_outside
    rintro ⟨i, fits, rfl⟩
    apply outside
    refine ⟨frame s, by simp [writableRegions], ?_⟩
    have inside := local_span entry (off := 0) (width := bytes.length) (by omega) i fits
    change (frame s).Contains (localBase s + 0#64 + BitVec.ofNat 64 i) at inside
    rwa [BitVec.add_zero] at inside
  · rw [mem, writeBytes_perm]
  · rw [mem]
    exact pushes_readable _ _ _ _ _ granted

private theorem save_preindexed (s : State) (offset : Address)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + offset) 8 = true)
    (right : s.mem.canWrite (s.sp + offset + 8) 8 = true) :
    (userProgram s.pc).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp offset)) s =
      ((savePair s (s.sp + offset) (.gpr 29) .lr).writeReg64 .sp (s.sp + offset)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + offset) 8 && s.mem.canWrite (s.sp + offset + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

private theorem retire_first_pair (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (localBase s) 8 = true)
    (right : s.mem.canWrite (localBase s + 8) 8 = true) :
    (userProgram s.pc).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-224))) s =
      ((savePair s (localBase s) (.gpr 29) .lr).writeReg64 .sp (localBase s)).advancePC := by
  have address : s.sp + (-224#64) = localBase s := (BitVec.sub_eq_add_neg _ _).symm
  have first : s.mem.canWrite (s.sp + (-224#64)) 8 = true := by rw [address]; exact left
  have second : s.mem.canWrite (s.sp + (-224#64) + 8) 8 = true := by rw [address]; exact right
  calc
    _ = ((savePair s (s.sp + (-224#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp + (-224#64))).advancePC :=
      save_preindexed s (-224#64) aligned first second
    _ = _ := by rw [address]

theorem first_pair {table socket deadline s} (entry : Entry table socket deadline s) :
    ∃ trace, Replay s s trace [] (firstPush s) ∧ trace.length = 1 := by
  have step : (userProgram s.pc).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-224))) s = firstPush s := by
    have first : s.mem.canWrite (localBase s) 8 = true := by
      have grant := local_writable entry (.refl s) (off := 0) (width := 8) (by decide)
      change s.mem.canWrite (localBase s + 0#64) 8 = true at grant
      simpa only [BitVec.add_zero] using grant
    rw [retire_first_pair s (sp_aligned entry.stackAligned) first
      (local_writable entry (.refl s) (off := 8) (width := 8) (by decide))]
    unfold firstPush savePair
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (localBase s) (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
       (localBase s + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
       (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (localBase s)).advancePC = _
    rw [← writeBytes_append]
    rfl
  exact ⟨_, retire entry (.refl s) (i := 0) (BitVec.add_zero _).symm entry.running rfl (by decide) step (by
    change WriteLoan s s (s.sp + (-224#64)) 16
    rw [← BitVec.sub_eq_add_neg]
    simpa only [BitVec.add_zero] using local_write_loan entry (.refl s) (off := 0) (width := 16) (by decide)), rfl⟩

theorem set_fp {table socket deadline s} (entry : Entry table socket deadline s) :
    ∃ trace, Replay s (firstPush s) trace [] (pushed s 1) ∧ trace.length = 1 := by
  have stable : Frame s (firstPush s) :=
    pushed_frame entry (by rw [saved_length]; decide) rfl
  have step : (userProgram s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false)
      (firstPush s) = pushed s 1 := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPush s) = _
    rw [add_imm]
    change ((firstPush s).writeReg64 (.gpr 29) (localBase s + 0#64)).advancePC = _
    rw [BitVec.add_zero]
    unfold firstPush pushed
    simp only [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    rfl
  exact ⟨_, retire entry stable (i := 1) rfl entry.running rfl (by decide) step, rfl⟩

private theorem pair_values (s : State) (k : Nat) (hk : 0 < k) (fit : k < 4) :
    (pushed s k).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      (pushed s k).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases one with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩


set_option maxHeartbeats 1600000 in
theorem save_next {table socket deadline s} (entry : Entry table socket deadline s)
    (k : Nat) (positive : 0 < k) (fit : k < 4) :
    ∃ trace, Replay s (pushed s k) trace [] (pushed s (k + 1)) ∧
      trace.length = 1 := by
  let i : Slot := ⟨k + 1, by omega⟩
  let a := localBase s + BitVec.ofNat 64 (16 * k)
  let instr := Instr.stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k)))
  have decodedPair : decoded i = some instr := by
    have cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl | rfl
    · change decoded ⟨2, by decide⟩ = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16))
      decide +kernel
    · change decoded ⟨3, by decide⟩ = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32))
      decide +kernel
    · change decoded ⟨4, by decide⟩ = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48))
      decide +kernel
  have stable : Frame s (pushed s k) :=
    pushed_frame entry (by rw [saved_length]; omega) rfl
  have align : (pushed s k).spAligned = true := sp_aligned (local_aligned entry)
  have left : (pushed s k).mem.canWrite a 8 = true :=
    local_writable entry stable (off := 16 * k) (width := 8) (by omega)
  have right : (pushed s k).mem.canWrite (a + 8) 8 = true := by
    change (pushed s k).mem.canWrite (localBase s + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact local_writable entry stable (off := 16 * k + 8) (width := 8) (by omega)
  have merged := append_word_pair s.mem (localBase s) (savedBytes s k)
    (s.readReg64 (saveOrder k).1) (s.readReg64 (saveOrder k).2)
  change (((s.mem.writeBytes (localBase s) (savedBytes s k)).write64
      (localBase s + BitVec.ofNat 64 (savedBytes s k).length) (s.readReg64 (saveOrder k).1)).write64
      (localBase s + BitVec.ofNat 64 (savedBytes s k).length + 8) (s.readReg64 (saveOrder k).2)) =
    s.mem.writeBytes (localBase s) (savedBytes s (k + 1)) at merged
  rw [saved_length] at merged
  have executed : (userProgram s.pc).evalInst instr (pushed s k) = pushed s (k + 1) := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst
      (.stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k)))) (pushed s k) = _
    rw [save_offset _ _ _ _ _ align left right]
    obtain ⟨aValue, bValue⟩ := pair_values s k positive fit
    unfold savePair
    rw [aValue, bValue]
    change ((pushed s k).setMem (((s.mem.writeBytes (localBase s) (savedBytes s k)).write64 a
      (s.readReg64 (saveOrder k).1)).write64 (a + 8) (s.readReg64 (saveOrder k).2))).advancePC = _
    rw [merged]
    have pc : s.pc + BitVec.ofNat 64 (4 * (k + 1)) + 4#64 = s.pc + BitVec.ofNat 64 (4 * (k + 1 + 1)) := by
      rw [BitVec.add_assoc]
      change s.pc + (BitVec.ofNat 64 (4 * (k + 1)) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add, show 4 * (k + 1) + 4 = 4 * (k + 1 + 1) by omega]
    simp only [pushed, State.setMem, State.setPC, State.advancePC, pc]
    rfl
  exact ⟨_, retire entry stable (i := i) (by
    change s.pc + BitVec.ofNat 64 (4 * (k + 1)) = s.pc + BitVec.ofNat 64 ((k + 1) * 4)
    rw [Nat.mul_comm 4]) entry.running decodedPair (by
    unfold instr
    intro impossible
    cases impossible) executed (by
      change WriteLoan s (pushed s k) ((pushed s k).sp + BitVec.ofNat 64 (16 * k)) 16
      change WriteLoan s (pushed s k) (localBase s + BitVec.ofNat 64 (16 * k)) 16
      exact local_write_loan entry stable (by omega)), rfl⟩


def parkedContext (s : State) : State :=
  ((pushed s 4).writeReg64 (.gpr 19) (s.readReg64 .x0)).advancePC

def parkedDeadline (s : State) : State :=
  ((parkedContext s).writeReg64 (.gpr 20) (s.readReg64 .x1)).advancePC

def parkedEvent (s : State) : State :=
  ((parkedDeadline s).writeReg64 (.gpr 21) (s.readReg64 .x2)).advancePC

private theorem eval_move (base : Address) (s : State) (dst src : Reg) :
    (userProgram base).evalInst (.logicalShift .W64 .ORR dst .xzr src .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 src)).advancePC := by
  change (s.writeReg64 dst (0#64 ||| (s.readReg64 src <<< (0 : Nat)))).advancePC = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

private theorem before_context {table socket deadline s} (entry : Entry table socket deadline s) :
    ∃ trace, Replay s (pushed s 4) trace [] (parkedContext s) ∧ trace.length = 1 := by
  have stable : Frame s (pushed s 4) :=
    pushed_frame entry (by rw [saved_length]; decide) rfl
  exact ⟨_, retire entry stable (i := 5) rfl entry.running (by decide +kernel)
    (by decide) (eval_move s.pc (pushed s 4) (.gpr 19) .x0), rfl⟩

private theorem before_deadline {table socket deadline s} (entry : Entry table socket deadline s) :
    ∃ trace, Replay s (parkedContext s) trace [] (parkedDeadline s) ∧ trace.length = 1 := by
  have stable : Frame s (parkedContext s) :=
    pushed_frame entry (by rw [saved_length]; decide) rfl
  exact ⟨_, retire entry stable (i := 6) (by
    change s.pc + 20#64 + 4#64 = s.pc + 24#64
    rw [BitVec.add_assoc]; rfl) entry.running (by decide +kernel)
    (by decide) (eval_move s.pc (parkedContext s) (.gpr 20) .x1), rfl⟩

private theorem before_event {table socket deadline s} (entry : Entry table socket deadline s) :
    ∃ trace, Replay s (parkedDeadline s) trace [] (parkedEvent s) ∧ trace.length = 1 := by
  have stable : Frame s (parkedDeadline s) :=
    pushed_frame entry (by rw [saved_length]; decide) rfl
  exact ⟨_, retire entry stable (i := 7) (by
    change s.pc + 20#64 + 4#64 + 4#64 = s.pc + 28#64
    simp only [BitVec.add_assoc]; rfl) entry.running (by decide +kernel)
    (by decide) (eval_move s.pc (parkedDeadline s) (.gpr 21) .x2), rfl⟩


theorem parked_entry {table socket deadline s} (entry : Entry table socket deadline s) :
    ∃ trace, Replay s s trace [] (parkedEvent s) ∧ trace.length = 8 := by
  obtain ⟨a, first, ha⟩ := first_pair entry
  obtain ⟨b, fp, hb⟩ := set_fp entry
  obtain ⟨c, pair1, hc⟩ := save_next entry 1 (by decide) (by decide)
  obtain ⟨d, pair2, hd⟩ := save_next entry 2 (by decide) (by decide)
  obtain ⟨e, pair3, he⟩ := save_next entry 3 (by decide) (by decide)
  obtain ⟨f, pContext, hf⟩ := before_context entry
  obtain ⟨g, pDeadline, hg⟩ := before_deadline entry
  obtain ⟨h, pEvent, hh⟩ := before_event entry
  exact ⟨_, (((((((first.append fp).append pair1).append pair2).append pair3).append
     pContext).append pDeadline).append pEvent), by simp only [List.length_append, ha, hb, hc, hd, he, hf, hg, hh]⟩

def initialClockEntry (s : State) : State :=
  ((parkedEvent s).writeReg64 .lr (s.pc + 36)).setPC (clockBase s.pc)

theorem before_clock {table socket deadline s} (entry : Entry table socket deadline s) :
    ∃ trace, Replay s (parkedEvent s) trace [] (initialClockEntry s) ∧
      trace.length = 1 := by
  have stable : Frame s (parkedEvent s) :=
    pushed_frame entry (by rw [saved_length]; decide) rfl
  have atSite : (parkedEvent s).pc = pcAt s.pc 8 := by
    change s.pc + 20#64 + 4#64 + 4#64 + 4#64 = s.pc + 32#64
    simp only [BitVec.add_assoc]
    rfl
  have step : (userProgram s.pc).evalInst (.bl (-736#64)) (parkedEvent s) =
      initialClockEntry s := by
    unfold initialClockEntry
    change (((parkedEvent s).writeReg64 .lr ((parkedEvent s).pc + 4)).setPC
      ((parkedEvent s).pc + (-736#64))) = _
    rw [atSite]
    simp only [pcAt, clockBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact ⟨_, retire entry stable (i := 8) atSite entry.running (by decide +kernel) (by decide) step, rfl⟩

end Discv5.ShellReceive.ARM64.Linux
