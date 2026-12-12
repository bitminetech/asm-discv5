import Proofs.Discv5ShellReceiveARM64WindowsReturn
import Proofs.Discv5BucketARM64Saved

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.Bucket.ARM64 (wordBytes write64_bytes saveOrder savedBytes saved_length
  add_imm sp_aligned savePair offset_in save_offset append_word_pair)
open Discv5.Copy.ARM64 (writeBytes_append writeBytes_outside writeBytes_perm)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private theorem saved_start (s : State) : savedBase s = (stack s).base + 240#64 := by
  simp only [savedBase, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem stack_loan {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (frame : Frame owner s)
    (off width : Nat) (fits : off + width ≤ 304) :
    Writes owner s ((stack owner).base + BitVec.ofNat 64 off) width := by
  have owned : stack owner ∈ ownerWrites owner := by simp [ownerWrites]
  refine ⟨fun j hj => ⟨stack owner, owned, ?_⟩, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (entry.regionsValid _ (by simp [ownerWrites])) (by change off + j < 304; omega)
  · have grant := entry.writes _ owned
    have same (p : Option Perm → Bool) (a : Address) (n : Nat) :
        s.mem.allPerm p a n = owner.mem.allPerm p a n := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih => simp only [Memory.allPerm, frame.2.1, ih]
    unfold Memory.canWrite at grant ⊢
    rw [same]
    have split : (stack owner).size = off + (width + (304 - off - width)) := by
      change 304 = _
      omega
    rw [split, Discv5.Zero.ARM64.allPerm_split (p := off)] at grant
    have rest := (Bool.and_eq_true_iff.mp grant).2
    rw [Discv5.Zero.ARM64.allPerm_split (p := width)] at rest
    exact (Bool.and_eq_true_iff.mp rest).1

private theorem saved_loan {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (frame : Frame owner s)
    (off width : Nat) (fits : off + width ≤ 64) :
    Writes owner s (savedBase owner + BitVec.ofNat 64 off) width := by
  rw [saved_start, BitVec.add_assoc, show 240#64 = BitVec.ofNat 64 240 from rfl, ← BitVec.ofNat_add]
  exact stack_loan entry frame _ _ (by omega)

private theorem pushes_readable (m : Memory) (address a : Address) (bytes : List (BitVec 8))
    (n : Nat) (readable : m.canRead a n = true) :
    (m.writeBytes address bytes).canRead a n = true := by
  induction bytes generalizing m address with
  | nil => exact readable
  | cons byte rest ih =>
    exact ih _ _ (Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ readable)

private theorem pushed_frame {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) {bytes : List (BitVec 8)} (size : bytes.length ≤ 64)
    (mem : s.mem = owner.mem.writeBytes (savedBase owner) bytes) : Frame owner s := by
  refine ⟨?_, ?_, ?_⟩
  · intro a outside
    rw [mem]
    apply writeBytes_outside
    rintro ⟨j, hj, rfl⟩
    apply outside (stack owner) (by simp [ownerWrites])
    rw [saved_start, BitVec.add_assoc, show 240#64 = BitVec.ofNat 64 240 from rfl, ← BitVec.ofNat_add]
    exact offset_in (entry.regionsValid _ (by simp [ownerWrites])) (by change 240 + j < 304; omega)
  · intro a
    rw [mem, writeBytes_perm]
  · intro a n granted
    rw [mem]
    exact pushes_readable _ _ _ _ _ granted

def firstPush (s : State) : State :=
  ((s.setMem (s.mem.writeBytes (savedBase s) (savedBytes s 1))).writeReg64 .sp (savedBase s)).advancePC

def pushed (s : State) (n : Nat) : State :=
  let withStack := (s.setMem (s.mem.writeBytes (savedBase s) (savedBytes s n))).writeReg64 .sp (savedBase s)
  (withStack.writeReg64 (.gpr 29) (savedBase s)).setPC (s.pc + BitVec.ofNat 64 (4 * (n + 1)))

private theorem save_preindexed (base : Address) (s : State) (offset : Address)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + offset) 8 = true)
    (right : s.mem.canWrite (s.sp + offset + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp offset)) s =
      ((savePair s (s.sp + offset) (.gpr 29) .lr).writeReg64 .sp (s.sp + offset)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + offset) 8 && s.mem.canWrite (s.sp + offset + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

private theorem retire_first_pair (base : Address) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (savedBase s) 8 = true)
    (right : s.mem.canWrite (savedBase s + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64))) s =
      ((savePair s (savedBase s) (.gpr 29) .lr).writeReg64 .sp (savedBase s)).advancePC := by
  have address : s.sp + (-64#64) = savedBase s := (BitVec.sub_eq_add_neg _ _).symm
  have first : s.mem.canWrite (s.sp + (-64#64)) 8 = true := by rw [address]; exact left
  have second : s.mem.canWrite (s.sp + (-64#64) + 8) 8 = true := by rw [address]; exact right
  calc
    _ = ((savePair s (s.sp + (-64#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp + (-64#64))).advancePC :=
      save_preindexed base s (-64#64) aligned first second
    _ = _ := by rw [address]

private theorem writer_loan {owner s : State} {instr : Instr} {address : Address}
    (load : (observe instr s).read = none) (write : (observe instr s).write = some (address, 16))
    (granted : Writes owner s address 16) : AccessLoan owner s instr := by
  constructor
  · intro a n seen
    rw [load] at seen
    contradiction
  · intro a n seen
    rw [write, Option.some.injEq, Prod.mk.injEq] at seen
    obtain ⟨rfl, rfl⟩ := seen
    exact granted

theorem first_pair {api table socket deadline s} (entry : Entry api table socket deadline s) :
    ∃ trace, Replay api s socket s none trace [] (firstPush s) none ∧ trace.length = 1 := by
  have frame : Frame s s := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ h => h⟩
  have pair := saved_loan entry frame 0 16 (by decide)
  have left := saved_loan entry frame 0 8 (by decide)
  have right := saved_loan entry frame 8 8 (by decide)
  change Writes s s (savedBase s + 0#64) 8 at left
  change Writes s s (savedBase s + 0#64) 16 at pair
  rw [BitVec.add_zero] at left pair
  let instr := Instr.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64))
  have step : (program s.pc).evalInst instr s = firstPush s := by
    rw [retire_first_pair s.pc s (sp_aligned entry.stackAlignment) left.2 right.2]
    unfold firstPush savePair
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (savedBase s) (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
       (savedBase s + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
       (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (savedBase s)).advancePC = _
    rw [← writeBytes_append]
    rfl
  have loan : AccessLoan s s instr := by
    apply writer_loan rfl _ pair
    change some (s.sp + (-64#64), 16) = some (savedBase s, 16)
    rw [savedBase, BitVec.sub_eq_add_neg]
    rfl
  exact arithmetic_step entry frame entry.running ⟨0, by decide⟩ (BitVec.add_zero _).symm
    (by decide +kernel) loan step

theorem set_fp {api table socket deadline s} (entry : Entry api table socket deadline s) :
    ∃ trace, Replay api s socket (firstPush s) none trace [] (pushed s 1) none ∧ trace.length = 1 := by
  have stable : Frame s (firstPush s) :=
    pushed_frame entry (by rw [saved_length]; decide) rfl
  have step : (program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false)
      (firstPush s) = pushed s 1 := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstPush s) = _
    rw [add_imm]
    change ((firstPush s).writeReg64 (.gpr 29) (savedBase s + 0#64)).advancePC = _
    rw [BitVec.add_zero]
    unfold firstPush pushed
    simp only [State.advancePC, State.setPC, State.writeReg64, State.setMem, BitVec.add_assoc]
    rfl
  exact arithmetic_step entry stable entry.running ⟨1, by decide⟩ rfl (by decide +kernel)
    (by constructor <;> simp [observe]) step

private theorem saved_aligned {api table socket deadline owner} (entry : Entry api table socket deadline owner) :
    (savedBase owner).toNat % 16 = 0 := by
  rw [savedBase, BitVec.toNat_sub_of_le (by change 64 ≤ owner.sp.toNat; have := entry.stackRoom; omega)]
  change (owner.sp.toNat - 64) % 16 = 0
  have := entry.stackAlignment
  have := entry.stackRoom
  omega

private theorem pair_values (s : State) (k : Nat) (hk : 0 < k) (fit : k < 4) :
    (pushed s k).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      (pushed s k).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
  have one : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases one with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩


set_option maxHeartbeats 1600000 in
theorem save_next {api table socket deadline s} (entry : Entry api table socket deadline s)
    (k : Nat) (positive : 0 < k) (fit : k < 4) :
    ∃ trace, Replay api s socket (pushed s k) none trace [] (pushed s (k + 1)) none ∧
      trace.length = 1 := by
  let i : Slot := ⟨k + 1, by change k + 1 < 79; omega⟩
  let a := savedBase s + BitVec.ofNat 64 (16 * k)
  let instr := Instr.stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k)))
  have decodedPair : decode words[i.val] = some instr := by
    have cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl | rfl
    · change decode words[2] = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16))
      decide +kernel
    · change decode words[3] = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32))
      decide +kernel
    · change decode words[4] = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48))
      decide +kernel
  have stable : Frame s (pushed s k) :=
    pushed_frame entry (by rw [saved_length]; omega) rfl
  have align : (pushed s k).spAligned = true := sp_aligned (saved_aligned entry)
  have left : (pushed s k).mem.canWrite a 8 = true :=
    (saved_loan entry stable (16 * k) 8 (by omega)).2
  have right : (pushed s k).mem.canWrite (a + 8) 8 = true := by
    change (pushed s k).mem.canWrite (savedBase s + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (saved_loan entry stable (16 * k + 8) 8 (by omega)).2
  have merged := append_word_pair s.mem (savedBase s) (savedBytes s k)
    (s.readReg64 (saveOrder k).1) (s.readReg64 (saveOrder k).2)
  change (((s.mem.writeBytes (savedBase s) (savedBytes s k)).write64
      (savedBase s + BitVec.ofNat 64 (savedBytes s k).length) (s.readReg64 (saveOrder k).1)).write64
      (savedBase s + BitVec.ofNat 64 (savedBytes s k).length + 8) (s.readReg64 (saveOrder k).2)) =
    s.mem.writeBytes (savedBase s) (savedBytes s (k + 1)) at merged
  rw [saved_length] at merged
  have executed : (program s.pc).evalInst instr (pushed s k) = pushed s (k + 1) := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst
      (.stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k)))) (pushed s k) = _
    rw [save_offset _ _ _ _ _ align left right]
    obtain ⟨aValue, bValue⟩ := pair_values s k positive fit
    unfold savePair
    rw [aValue, bValue]
    change ((pushed s k).setMem (((s.mem.writeBytes (savedBase s) (savedBytes s k)).write64 a
      (s.readReg64 (saveOrder k).1)).write64 (a + 8) (s.readReg64 (saveOrder k).2))).advancePC = _
    rw [merged]
    have pc : s.pc + BitVec.ofNat 64 (4 * (k + 1)) + 4#64 = s.pc + BitVec.ofNat 64 (4 * (k + 1 + 1)) := by
      rw [BitVec.add_assoc]
      change s.pc + (BitVec.ofNat 64 (4 * (k + 1)) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add, show 4 * (k + 1) + 4 = 4 * (k + 1 + 1) by omega]
    simp only [pushed, State.setMem, State.setPC, State.advancePC, pc]
    rfl
  have pc : (pushed s k).pc = pcAt s.pc i := rfl
  have loan : AccessLoan s (pushed s k) instr := by
    apply writer_loan rfl _ (saved_loan entry stable (16 * k) 16 (by omega))
    rfl
  exact arithmetic_step entry stable entry.running i pc decodedPair loan executed

theorem saves {api table socket deadline s} (entry : Entry api table socket deadline s)
    (n : Nat) (positive : 0 < n) (fit : n ≤ 4) :
    ∃ trace, Replay api s socket s none trace [] (pushed s n) none ∧ trace.length = n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases first : n = 0
    · subst n
      obtain ⟨a, runA, countA⟩ := first_pair entry
      obtain ⟨b, runB, countB⟩ := set_fp entry
      exact ⟨a ++ b, runA.append runB, by simp [countA, countB]⟩
    · obtain ⟨a, runA, countA⟩ := ih (by omega) (by omega)
      obtain ⟨b, runB, countB⟩ := save_next entry n (by omega) (by omega)
      exact ⟨a ++ b, runA.append runB, by simp [countA, countB]⟩

def localsReserved (s : State) : State :=
  ((pushed s 4).writeReg64 .sp (localBase s)).advancePC

def parkedContext (s : State) : State :=
  ((localsReserved s).writeReg64 (.gpr 19) (s.readReg64 .x0)).advancePC

def parkedDeadline (s : State) : State :=
  ((parkedContext s).writeReg64 (.gpr 20) (s.readReg64 .x1)).advancePC

def parkedEvent (s : State) : State :=
  ((parkedDeadline s).writeReg64 (.gpr 21) (s.readReg64 .x2)).advancePC

theorem saved_memory (s t : State)
    (memory : t.mem = s.mem.writeBytes (savedBase s) (savedBytes s 4)) : SavedRegisters s t := by
  let baseOwner := s.writeReg64 .sp (s.sp + 32#64)
  have baseEq : (Discv5.Bucket.ARM64.stack baseOwner).base = savedBase s := by
    change s.sp + 32#64 - 96#64 = s.sp - 64#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have bytesEq : savedBytes baseOwner 4 = savedBytes s 4 := rfl
  have memEq : baseOwner.mem.writeBytes (Discv5.Bucket.ARM64.stack baseOwner).base (savedBytes baseOwner 4) =
      t.mem := by
    change s.mem.writeBytes (Discv5.Bucket.ARM64.stack baseOwner).base (savedBytes baseOwner 4) =
      t.mem
    rw [baseEq, bytesEq, memory]
  have pair (n : Nat) (fits : n < 4) := Discv5.Bucket.ARM64.saved_pair baseOwner 4 (by decide) fits
  have a := pair 0 (by decide)
  have b := pair 1 (by decide)
  have c := pair 2 (by decide)
  have d := pair 3 (by decide)
  dsimp only at a b c d
  rw [memEq] at a b c d
  simp only [Discv5.Bucket.ARM64.slot, baseEq] at a b c d
  change t.mem.read64 (savedBase s + 0#64) = _ ∧ _ at a
  rw [BitVec.add_zero] at a
  exact ⟨a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2⟩

theorem prepare {api table socket deadline s} (entry : Entry api table socket deadline s) :
    ∃ trace, Replay api s socket s none trace [] (parkedEvent s) none ∧ trace.length = 9 ∧
      Frame s (parkedEvent s) ∧ SavedRegisters s (parkedEvent s) ∧
      (parkedEvent s).status = .Running ∧ (parkedEvent s).pc = pcAt s.pc ⟨9, by decide⟩ ∧
      (parkedEvent s).sp = localBase s ∧ (parkedEvent s).readReg64 (.gpr 19) = s.readReg64 .x0 ∧
      (parkedEvent s).readReg64 (.gpr 20) = s.readReg64 .x1 ∧
      (parkedEvent s).readReg64 (.gpr 21) = s.readReg64 .x2 := by
  have stable {t : State} (same : t.mem = (pushed s 4).mem) : Frame s t :=
    pushed_frame entry (by rw [saved_length]; decide) same
  obtain ⟨a, runA, nA⟩ := saves entry 4 (by decide) (by decide)
  have allocate : (program s.pc).evalInst (.addSubImm .W64 .SUB .sp .sp 160 false)
      (pushed s 4) = localsReserved s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.addSubImm .W64 .SUB .sp .sp 160 false)
      (pushed s 4) = _
    rw [Discv5.Action.ARM64.sub_imm]
    have base : savedBase s - 160#64 = localBase s := by
      rw [savedBase, BitVec.sub_sub]
      rfl
    change ((pushed s 4).writeReg64 .sp (savedBase s - 160#64)).advancePC = _
    rw [base]
    rfl
  obtain ⟨b, runB, nB⟩ := arithmetic_step (s := pushed s 4) entry (stable rfl) entry.running ⟨5, by decide⟩
    rfl (by decide +kernel) (by constructor <;> simp [observe]) allocate
  have ctx : (program s.pc).evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0)
      (localsReserved s) = parkedContext s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst
      (.logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0) (localsReserved s) = _
    rw [Discv5.Action.ARM64.move_gpr]
    rfl
  have dl : (program s.pc).evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr .x1 .LSL 0)
      (parkedContext s) = parkedDeadline s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst
      (.logicalShift .W64 .ORR (.gpr 20) .xzr .x1 .LSL 0) (parkedContext s) = _
    rw [Discv5.Action.ARM64.move_gpr]
    rfl
  have event : (program s.pc).evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr .x2 .LSL 0)
      (parkedDeadline s) = parkedEvent s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst
      (.logicalShift .W64 .ORR (.gpr 21) .xzr .x2 .LSL 0) (parkedDeadline s) = _
    rw [Discv5.Action.ARM64.move_gpr]
    rfl
  have pcB : (localsReserved s).pc = pcAt s.pc ⟨6, by decide⟩ := by
    change s.pc + 20#64 + 4#64 = s.pc + 24#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨c, runC, nC⟩ := arithmetic_step entry (stable (t := localsReserved s) rfl)
    entry.running ⟨6, by decide⟩ pcB (by decide +kernel) (by constructor <;> simp [observe]) ctx
  have pcC : (parkedContext s).pc = pcAt s.pc ⟨7, by decide⟩ := by
    change (localsReserved s).pc + 4#64 = _
    rw [pcB]
    simp [pcAt, BitVec.add_assoc]
  obtain ⟨d, runD, nD⟩ := arithmetic_step entry (stable (t := parkedContext s) rfl)
    entry.running ⟨7, by decide⟩ pcC (by decide +kernel) (by constructor <;> simp [observe]) dl
  have pcD : (parkedDeadline s).pc = pcAt s.pc ⟨8, by decide⟩ := by
    change (parkedContext s).pc + 4#64 = _
    rw [pcC]
    simp [pcAt, BitVec.add_assoc]
  obtain ⟨f, runE, nE⟩ := arithmetic_step entry (stable (t := parkedDeadline s) rfl)
    entry.running ⟨8, by decide⟩ pcD (by decide +kernel) (by constructor <;> simp [observe]) event
  refine ⟨_, (((runA.append runB).append runC).append runD).append runE,
    by simp [nA, nB, nC, nD, nE], stable rfl, saved_memory s _ rfl, entry.running, ?_, rfl, rfl, rfl, rfl⟩
  change (parkedDeadline s).pc + 4#64 = _
  rw [pcD]
  simp [pcAt, BitVec.add_assoc]

end Discv5.ShellReceive.ARM64.Windows
