import Proofs.Discv5ActionARM64Reserve
import Proofs.Discv5BucketARM64Saved

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed saved_pair loadPair load_offset load_last sp_aligned saveOrder slot slot_second)

def SavedWords (s : State) (m : Memory) : Prop :=
  ∀ i < 6, m.read64 (slot (frame s).base (2 * i)) = s.readReg64 (saveOrder i).1 ∧
     m.read64 (slot (frame s).base (2 * i + 1)) = s.readReg64 (saveOrder i).2

theorem saved_six (s : State) : SavedWords s (pushed s 6).mem := by
  intro i fit
  exact saved_pair s 6 (by decide) fit

structure ReadyToReturn (s t : State) : Prop where
  atReturn : t.pc = retirePC s.pc
  running : t.status = .Running
  stack : t.sp = (frame s).base
  frame : MemoryFrame s t.mem
  saved : SavedWords s t.mem

theorem reject_ready {actual : Nat} {s : State} (entry : Entry actual s) (short : available s < size s) :
    ReadyToReturn s (afterCapacity s) := by
  refine ⟨?_, entry.running, rfl, pushed_frame entry 6 (by decide), saved_six s⟩
  simp [afterCapacity, short, State.setPC]

def restored (s t : State) : Nat → State
  | 0 => t
  | n + 1 =>
    let current := restored s t n
    let pair := saveOrder (5 - n)
    ((current.writeReg64 pair.1 (s.readReg64 pair.1)).writeReg64 pair.2 (s.readReg64 pair.2)).setPC
      (sitePC s.pc (29 + n))

private theorem restored_pc {s t : State} (ready : ReadyToReturn s t) (n : Nat) :
    (restored s t n).pc = sitePC s.pc (28 + n) := by
  cases n with
  | zero => exact ready.atReturn
  | succ n => rw [show 28 + (n + 1) = 29 + n by omega]; rfl

private theorem restore_pair_opcode (n : Nat) (fit : n < 5) :
    instructions[28 + n]! = .ldp .W64 false (saveOrder (5 - n)).1 (saveOrder (5 - n)).2
      (.Offset .sp (BitVec.ofNat 64 (16 * (5 - n)))) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _ + 5 => omega

theorem saved_pair_regs (n : Nat) : (saveOrder (5 - n)).1 ≠ .sp ∧ (saveOrder (5 - n)).2 ≠ .sp := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | n + 6 =>
    have gone : 5 - (n + 6) = 0 := by omega
    rw [gone]
    decide

theorem restored_properties {s t : State} (ready : ReadyToReturn s t) (n : Nat) :
    (restored s t n).sp = (frame s).base ∧ (restored s t n).mem = t.mem ∧
    (restored s t n).status = .Running := by
  induction n with
  | zero => exact ⟨ready.stack, rfl, ready.running⟩
  | succ n ih =>
    have step := saved_pair_regs n
    cases a : (saveOrder (5 - n)).1 <;> cases b : (saveOrder (5 - n)).2 <;>
      simp [a, b, restored, State.writeReg64, State.setPC] at step ⊢ <;> exact ih

def restoreEvent (s : State) (n : Nat) : Access :=
  ⟨sitePC s.pc (28 + n), some ((frame s).base + BitVec.ofNat 64 (16 * (5 - n)), 16), none⟩

private theorem write_pc (s : State) (r : Reg) (v : Address) : (s.writeReg64 r v).pc = s.pc := by
  cases r <;> simp [State.writeReg64]

set_option maxRecDepth 6500 in
theorem restore_pair {actual : Nat} {s t : State} (entry : Entry actual s) (ready : ReadyToReturn s t)
    (n : Nat) (fit : n < 5) :
    Replay s.pc (continuation s) (restored s t n) [restoreEvent s n] (restored s t (n + 1)) := by
  let u := restored s t n
  let i : Fin 35 := ⟨28 + n, by omega⟩
  let k := 5 - n
  let off := BitVec.ofNat 64 (16 * k)
  let a := (frame s).base + off
  have kFit : k < 6 := by omega
  obtain ⟨sp, mem, run⟩ := restored_properties ready n
  have memory : MemoryFrame s u.mem := by rw [mem]; exact ready.frame
  have align : u.spAligned = true := sp_aligned (by rw [sp]; exact stack_aligned entry)
  have left : u.mem.canRead (u.sp + off) 8 = true := by
    rw [sp]
    exact memory.stack_read entry (16 * k) 8 (by omega)
  have right : u.mem.canRead (u.sp + off + 8#64) 8 = true := by
    rw [sp, BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact memory.stack_read entry (16 * k + 8) 8 (by omega)
  have atSlot : slot (frame s).base (2 * k) = a := by
    unfold slot a off
    rw [show 8 * (2 * k) = 16 * k by omega]
  obtain ⟨fst, snd⟩ := ready.saved k kFit
  rw [← slot_second, atSlot] at snd
  rw [atSlot] at fst
  have pc : u.pc = sitePC s.pc i := restored_pc ready n
  have effect : (program s.pc).evalInst instructions[i.val]! u = restored s t (n + 1) := by
    change (program s.pc).evalInst instructions[28 + n]! u = _
    rw [restore_pair_opcode n fit]
    change (Discv5.Bucket.ARM64.program s.pc).evalInst
      (.ldp .W64 false (saveOrder k).1 (saveOrder k).2 (.Offset .sp off)) u = _
    rw [load_offset _ _ _ _ _ align left right, sp]
    unfold loadPair
    change ((u.writeReg64 (saveOrder k).1 (u.mem.read64 a)).writeReg64 (saveOrder k).2
      (u.mem.read64 (a + 8#64))).advancePC = _
    rw [mem, fst, snd]
    have atNext : u.pc + 4#64 = sitePC s.pc (29 + n) := by
      rw [pc, site_advance]
      change sitePC s.pc (28 + n + 1) = _
      rw [show 28 + n + 1 = 29 + n by omega]
    let updated := (u.writeReg64 (saveOrder k).1 (s.readReg64 (saveOrder k).1)).writeReg64
      (saveOrder k).2 (s.readReg64 (saveOrder k).2)
    have updatedPC : updated.pc = u.pc := (write_pc _ _ _).trans (write_pc _ _ _)
    change updated.setPC (updated.pc + 4#64) = _
    rw [updatedPC, atNext]
    rfl
  apply scalar_site entry memory i run pc (restoreEvent s n) effect
  change observe u instructions[28 + n]! = _
  rw [restore_pair_opcode n fit]
  change (⟨u.pc, some (u.sp + off, 16), none⟩ : Access) = _
  rw [sp, pc]
  rfl

def restoreTrace (s : State) : Nat → List Access
  | 0 => []
  | n + 1 => restoreTrace s n ++ [restoreEvent s n]

theorem restore_loop {actual : Nat} {s t : State} (entry : Entry actual s) (ready : ReadyToReturn s t)
    (n : Nat) (fit : n ≤ 5) :
    Replay s.pc (continuation s) t (restoreTrace s n) (restored s t n) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (by omega)).append (restore_pair entry ready n (by omega))

def returnRegs (s t : State) : State :=
  let u := restored s t 5
  let u := (u.writeReg64 .sp s.sp).writeReg64 (.gpr 29) (s.readReg64 (.gpr 29))
  (u.writeReg64 .lr (continuation s)).setPC (sitePC s.pc 34)

def returned (s t : State) : State := (returnRegs s t).setPC (continuation s)

def returnTrace (s : State) : List Access :=
  restoreTrace s 5 ++ [⟨sitePC s.pc 33, some ((frame s).base, 16), none⟩, plain s 34]

set_option maxRecDepth 6500 in
theorem return_path {actual : Nat} {s t : State} (entry : Entry actual s) (ready : ReadyToReturn s t) :
    Replay s.pc (continuation s) t (returnTrace s) (returned s t) := by
  let u := restored s t 5
  have head := restore_loop entry ready 5 (by decide)
  obtain ⟨sp, mem, run⟩ := restored_properties ready 5
  have memory : MemoryFrame s u.mem := by rw [mem]; exact ready.frame
  have aligned : u.spAligned = true := sp_aligned (by rw [sp]; exact stack_aligned entry)
  have left : u.mem.canRead u.sp 8 = true := by
    rw [sp]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using memory.stack_read entry 0 8 (by decide)
  have right : u.mem.canRead (u.sp + 8#64) 8 = true := by
    rw [sp]
    exact memory.stack_read entry 8 8 (by decide)
  obtain ⟨fst, snd⟩ := ready.saved 0 (by decide)
  have fst' : t.mem.read64 (frame s).base = s.readReg64 (.gpr 29) := by
    simpa only [slot, show BitVec.ofNat 64 (8 * (2 * 0)) = 0#64 from rfl, BitVec.add_zero] using fst
  have snd' : t.mem.read64 ((frame s).base + 8#64) = continuation s := snd
  have before := restored_pc ready 5
  have total : (frame s).base + 96#64 = s.sp := BitVec.sub_add_cancel _ _
  have ep : (program s.pc).evalInst instructions[33]! u = returnRegs s t := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) u = _
    rw [load_last _ _ aligned left right, sp]
    change (loadPair (u.writeReg64 .sp ((frame s).base + 96#64)) (frame s).base (.gpr 29) .lr).advancePC = _
    rw [total]
    unfold loadPair
    change (((u.writeReg64 .sp s.sp).writeReg64 (.gpr 29) (u.mem.read64 (frame s).base)).writeReg64 .lr
      (u.mem.read64 ((frame s).base + 8#64))).advancePC = _
    rw [mem, fst', snd']
    have next : u.pc + 4#64 = sitePC s.pc 34 := by
      rw [before]
      exact site_advance s.pc 33
    change (((u.writeReg64 .sp s.sp).writeReg64 (.gpr 29) (s.readReg64 (.gpr 29))).writeReg64 .lr
      (continuation s)).setPC (u.pc + 4#64) = _
    rw [next]
    rfl
  have pop := scalar_site (u := u) entry memory 33 run before ⟨sitePC s.pc 33, some ((frame s).base, 16), none⟩ ep (by
    change (⟨u.pc, some (u.sp, 16), none⟩ : Access) = _
    rw [sp, before])
  have finalFrame : MemoryFrame s (returnRegs s t).mem := memory
  have finalRunning : (returnRegs s t).status = .Running := run
  have ret := scalar_site (u := returnRegs s t) entry finalFrame 34 finalRunning rfl (plain s 34) (v := returned s t) rfl rfl
  exact (head.append pop).append ret

theorem returned_pc (s t : State) : (returned s t).pc = continuation s := rfl

theorem returned_stack (s t : State) : (returned s t).sp = s.sp := rfl

theorem returned_saved (s t : State) (n : Nat) (fit : n < 6) :
    (returned s t).readReg64 (saveOrder n).1 = s.readReg64 (saveOrder n).1 ∧
      (returned s t).readReg64 (saveOrder n).2 = s.readReg64 (saveOrder n).2 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact ⟨rfl, rfl⟩
  | _ + 6 => omega

end Discv5.Action.ARM64
