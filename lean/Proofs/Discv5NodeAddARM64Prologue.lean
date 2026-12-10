import Models.Discv5NodeAddARM64Contract
import Proofs.Discv5NodeAddARM64Stack

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (savePair save_offset sp_aligned add_imm write64_bytes wordBytes offset_in read32_agrees saveOrder savedBytes saved_length append_word_pair)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm writeBytes_append)

set_option maxRecDepth 7500
set_option maxHeartbeats 1500000

structure StackFrame (s : State) (m : Memory) : Prop where
  outside : ∀ a, ¬ (stack s).Contains a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a

theorem StackFrame.loaded {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr) :
    ImageLoaded s.pc m := by
  intro i
  obtain ⟨aligned, executable,bytes⟩ := entry.ownImage i
  refine ⟨aligned, ?_, ?_⟩
  · change m.canExec (sitePC s.pc i) 4 = true
    have same : m.perm = s.mem.perm := funext frame.perms
    simpa [Memory.canExec,Memory.allPerm,same] using executable
  · apply (read32_agrees (before:=s.mem) ?_).trans bytes
    intro j hj
    apply frame.outside
    intro member
    have valid := entry.textValid (callerCode s) (by simp [codeRegions])
    have fit : 4*i.val+j < (callerCode s).size := by
      change 4*i.val+j < 444
      have := i.isLt
      omega
    have point := offset_in valid fit
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at point
    exact entry.stackSeparate (callerCode s) (by simp [codeRegions])
      (by intro eq; have widths := congrArg Region.size eq; change 444=224 at widths; omega) _ member point

theorem StackFrame.word {s : State} {m : Memory} (frame : StackFrame s m)
    (entry : Entry s enr) (off : Nat) (fit : off+8 ≤ 128) (value : Address) :
    StackFrame s (m.write64 (privateSP s+BitVec.ofNat 64 off) value) := by
  rw [write64_bytes]
  refine ⟨?_, ?_⟩
  · intro a outside
    rw [writeBytes_outside]
    · exact frame.outside a outside
    · rintro ⟨i,hi,rfl⟩
      apply outside
      rw [local_base,BitVec.add_assoc,BitVec.add_assoc,show 96#64 = BitVec.ofNat 64 96 from rfl,
        ← BitVec.ofNat_add,← BitVec.ofNat_add]
      have small : i < 8 := by simpa [wordBytes] using hi
      exact offset_in (stack_valid entry) (by change 96+(off+i)<224; omega)
  · intro a
    rw [writeBytes_perm,frame.perms]

theorem StackFrame.pair {s u : State} (frame : StackFrame s u.mem) (entry : Entry s enr)
    (off : Nat) (fit : off+16 ≤ 128) (a b : Reg) :
    StackFrame s (savePair u (privateSP s+BitVec.ofNat 64 off) a b).mem := by
  have first := frame.word entry off (by omega) (u.readReg64 a)
  have second := first.word entry (off+8) (by omega) (u.readReg64 b)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at second
  exact second

theorem StackFrame.writable {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    (off width : Nat) (fit : off+width ≤ 128) :
    m.canWrite (privateSP s + BitVec.ofNat 64 off) width = true := by
  have agree (p : Option Perm → Bool) (a : Address) (n : Nat) :
      m.allPerm p a n = s.mem.allPerm p a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm,frame.perms,ih]
  unfold Memory.canWrite
  rw [agree]
  exact local_grant entry off width fit

theorem site_edge (base : Address) (i j : Site) (delta : Address)
    (edge : BitVec.ofNat 64 (4*i.val)+delta = BitVec.ofNat 64 (4*j.val)) :
    sitePC base i+delta = sitePC base j := by
  simpa only [sitePC,BitVec.add_assoc] using congrArg (base + ·) edge

theorem save_at {initial s : State} {i j : Site} (entry : Entry initial enr) (image : ImageLoaded initial.pc s.mem) (live : s.status = .Running) (pc : s.pc = sitePC initial.pc i)
    (frame : StackFrame initial s.mem) (sp : s.sp = privateSP initial)
    (a b : Reg) (off : Nat) (fit : off+16 ≤ 128)
    (code : instructions[i.val]! = .stp .W64 a b (.Offset .sp (BitVec.ofNat 64 off)))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let t := (savePair s (privateSP initial+BitVec.ofNat 64 off) a b).setPC (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s
      [.caller ⟨sitePC initial.pc i,none,some (privateSP initial+BitVec.ofNat 64 off,16)⟩] t ∧
      StackFrame initial t.mem := by
  let t := (savePair s (privateSP initial+BitVec.ofNat 64 off) a b).setPC (sitePC initial.pc j)
  have aligned : s.spAligned = true := sp_aligned (sp ▸ local_aligned entry)
  have left := frame.writable entry off 8 (by omega)
  have right := frame.writable entry (off+8) 8 (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at right
  have effect : (program initial.pc).evalInst instructions[i.val]! s = t := by
    rw [code]
    change (Discv5.Bucket.ARM64.program initial.pc).evalInst
      (.stp .W64 a b (.Offset .sp (BitVec.ofNat 64 off))) s = _
    rw [save_offset _ _ _ _ _ aligned (sp.symm ▸ left) (sp.symm ▸ right)]
    change (savePair s (s.sp+BitVec.ofNat 64 off) a b).setPC (s.pc+4#64) = _
    rw [pc,sp,site_edge _ _ _ 4#64 edge]
  have run := retire_inside entry i image live pc effect
  rw [code] at run
  change Replay initial.pc (continuation initial) s
    [.caller ⟨s.pc,none,some (s.sp+BitVec.ofNat 64 off,16)⟩] t at run
  rw [pc,sp] at run
  have built := frame.pair entry off fit a b
  exact ⟨run,built⟩


def marked (s : State) (i : Site) : Event := .caller ⟨sitePC s.pc i,none,none⟩


def saveEvents (s : State) : Nat → List Event
  | 0 => []
  | n+1 => saveEvents s n ++
    [.caller ⟨s.pc+BitVec.ofNat 64 (4*(n+2)),none,some (privateSP s+BitVec.ofNat 64 (16*(n+1)),16)⟩]

def setupEvents (s : State) : List Event :=
  [.caller ⟨s.pc,none,some (privateSP s,16)⟩,marked s 1] ++ saveEvents s 5

theorem spilled_frame {s : State} (entry : Entry s enr) (n : Nat) (fit : n ≤ 6) :
    StackFrame s (pushed s n).mem := by
  refine ⟨?_,?_⟩
  · intro a outside
    apply writeBytes_outside
    rintro ⟨k,span,rfl⟩
    apply outside
    rw [local_base,BitVec.add_assoc,show 96#64 = BitVec.ofNat 64 96 from rfl,← BitVec.ofNat_add]
    rw [saved_length] at span
    exact offset_in (stack_valid entry) (by change 96+k<224; omega)
  · intro a
    exact writeBytes_perm s.mem (privateSP s) a _

private theorem first_memory (s : State) :
    (firstPush s).mem = s.mem.writeBytes (privateSP s) (savedBytes s 1) := by
  change ((s.mem.write64 (privateSP s) (s.readReg64 (.gpr 29))).write64
    (privateSP s+8#64) (s.readReg64 .lr)) = _
  have merged := append_word_pair s.mem (privateSP s) [] (s.readReg64 (.gpr 29)) (s.readReg64 .lr)
  simp only [List.length_nil, List.nil_append, BitVec.add_zero] at merged
  exact merged

theorem assign_fp {s : State} (entry : Entry s enr) :
    Replay s.pc (continuation s) (firstPush s) [marked s 1] (pushed s 1) := by
  have loaded : ImageLoaded s.pc (firstPush s).mem :=
    (first_memory s).symm ▸ (spilled_frame entry 1 (by decide)).loaded entry
  have step : (program s.pc).evalInst instructions[1]! (firstPush s) = pushed s 1 := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false)
      (firstPush s) = _
    rw [add_imm]
    change ((firstPush s).writeReg64 (.gpr 29) (privateSP s+0#64)).setPC
      ((firstPush s).pc+4#64) = _
    rw [BitVec.add_zero]
    have base : ((firstPush s).writeReg64 (.gpr 29) (privateSP s)).setPC
        ((firstPush s).pc+4#64) =
      (pushed s 1).setMem (firstPush s).mem := by
      simp only [pushed,firstPush,State.advancePC,State.setPC,State.writeReg64,State.setMem,BitVec.add_assoc]
      rfl
    rw [base,first_memory]
    rfl
  exact retire_inside entry 1 loaded entry.running rfl step

private theorem pair_decoded (k : Nat) (positive : 0 < k) (fit : k < 6) :
    instructions[k+1]! = .stp .W64 (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16*k))) := by
  have cases : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem unaltered (s : State) (k : Nat) (positive : 0 < k) (fit : k < 6) :
    (pushed s k).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
    (pushed s k).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
  have cases : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem save_next {s : State} (entry : Entry s enr) (k : Nat) (positive : 0 < k) (fit : k < 6) :
    Replay s.pc (continuation s) (pushed s k)
      [.caller ⟨s.pc+BitVec.ofNat 64 (4*(k+1)),none,some (privateSP s+BitVec.ofNat 64 (16*k),16)⟩]
      (pushed s (k+1)) := by
  let i : Site := ⟨k+1,by omega⟩
  let j : Site := ⟨k+2,by omega⟩
  have memory := spilled_frame entry k (by omega)
  have cc : ImageLoaded s.pc (pushed s k).mem := memory.loaded entry
  have edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val) := by
    rw [show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
    congr 1
  obtain ⟨run,_⟩ := save_at (i:=i) (j:=j) entry cc entry.running rfl memory rfl (saveOrder k).1 (saveOrder k).2
    (16*k) (by omega) (pair_decoded k positive fit) edge
  obtain ⟨left,right⟩ := unaltered s k positive fit
  have merged := append_word_pair s.mem (privateSP s) (savedBytes s k)
    (s.readReg64 (saveOrder k).1) (s.readReg64 (saveOrder k).2)
  rw [saved_length] at merged
  have target :
      (savePair (pushed s k) (privateSP s+BitVec.ofNat 64 (16*k)) (saveOrder k).1 (saveOrder k).2).setPC
        (sitePC s.pc j) = pushed s (k+1) := by
    unfold savePair
    rw [left,right]
    change ((pushed s k).setMem (((s.mem.writeBytes (privateSP s) (savedBytes s k)).write64
      (privateSP s+BitVec.ofNat 64 (16*k)) (s.readReg64 (saveOrder k).1)).write64
      (privateSP s+BitVec.ofNat 64 (16*k)+8) (s.readReg64 (saveOrder k).2))).setPC (sitePC s.pc j) = _
    dsimp only at merged
    rw [merged]
    rfl
  rw [target] at run
  exact run

theorem save_all {s : State} (entry : Entry s enr) (n : Nat) (fit : n ≤ 5) :
    Replay s.pc (continuation s) (pushed s 1) (saveEvents s n) (pushed s (n+1)) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    exact (ih (by omega)).append (save_next entry (n+1) (by omega) (by omega))

theorem prologue {s : State} (entry : Entry s enr) :
    Replay s.pc (continuation s) s (setupEvents s) (pushed s 6) :=
  (first_push entry).append ((assign_fp entry).append (save_all entry 5 (by decide)))

end Discv5.NodeAdd.ARM64
