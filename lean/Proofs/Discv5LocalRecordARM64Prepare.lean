import Proofs.Discv5LocalRecordARM64Memory

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access pushed add_imm)
open Discv5.Action.ARM64 (move_gpr load_gpr)
open Discv5.Reference.ResultRecord (localLengthOffset localRecordOffset)

set_option Elab.async false
set_option maxRecDepth 6500

def writeNext (s : State) (r : Reg) (v : Address) : State := (s.writeReg64 r v).advancePC

def event (base : Address) (i : Site) (read write : Option (Address × Nat) := none) : Access :=
  ⟨sitePC base i, read, write⟩

structure Cursor (s : State) (i : Site) (u : State) : Prop where
  ready : u.status = .Running
  pc : u.pc = sitePC s.pc i
  frame : Frame s u.mem

theorem Cursor.step {s u v : State} {i : Site} (entry : Entry s) (cursor : Cursor s i u)
    (access : Access) (effect : (program s.pc).evalInst instructions[i.val]! u = v)
    (obs : observe u instructions[i.val]! = access) : Replay s.pc (retPC s) u [access] v := by
  rw [← obs]
  exact retire_body entry i (original_image entry cursor.frame) cursor.ready cursor.pc effect

theorem next_pc (base : Address) {i j : Site} (index : j.val = i.val + 1) : sitePC base i + 4#64 = sitePC base j := by
  unfold sitePC
  rw [index, BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 2 <;> omega

theorem Cursor.register {s u : State} {i j : Site} (entry : Entry s) (cursor : Cursor s i u)
    (next : j.val = i.val + 1) (r : Reg) (value : Address) (data : Option (Address × Nat))
    (effect : (program s.pc).evalInst instructions[i.val]! u = writeNext u r value)
    (obs : observe u instructions[i.val]! = ⟨u.pc, data, none⟩) :
    Replay s.pc (retPC s) u [event s.pc i data] (writeNext u r value) ∧ Cursor s j (writeNext u r value) := by
  refine ⟨cursor.step entry _ effect (by rw [obs, cursor.pc]; rfl), ⟨?_, ?_, ?_⟩⟩
  · cases r <;> exact cursor.ready
  · change u.pc + 4#64 = sitePC s.pc j
    rw [cursor.pc, next_pc _ next]
  · cases r <;> exact cursor.frame

def stateSaved (s : State) : State := writeNext (pushed s 6) (.gpr 19) (stateRoot s)
def bufferSaved (s : State) : State := writeNext (stateSaved s) (.gpr 20) (bufferRoot s)
def failureCode (s : State) : State := writeNext (bufferSaved s) .x0 1
def lengthLoaded (s : State) : State := writeNext (failureCode s) (.gpr 21) (s.mem.read64 (lengthField s))
def sizeLoaded (s : State) : State := writeNext (lengthLoaded s) (.gpr 9) (s.mem.read64 (bufferRoot s))

def initialTrace (s : State) : List Access :=
  [event s.pc 7, event s.pc 8, event s.pc 9, event s.pc 10 (some (lengthField s, 8)), event s.pc 11 (some (bufferRoot s, 8))]

theorem initial_reads {s : State} (entry : Entry s) :
    Replay s.pc (retPC s) (pushed s 6) (initialTrace s) (sizeLoaded s) ∧ Cursor s 12 (sizeLoaded s) := by
  have c7 : Cursor s 7 (pushed s 6) := ⟨entry.running, rfl, pushed_frame entry⟩
  have e7 : (program s.pc).evalInst instructions[7]! (pushed s 6) = stateSaved s :=
    move_gpr s.pc (pushed s 6) (.gpr 19) .x0
  obtain ⟨p7, c8⟩ := c7.register (j := 8) entry rfl (.gpr 19) (stateRoot s) none e7 rfl
  have e8 : (program s.pc).evalInst instructions[8]! (stateSaved s) = bufferSaved s :=
    move_gpr s.pc (stateSaved s) (.gpr 20) .x1
  obtain ⟨p8, c9⟩ := c8.register (j := 9) entry rfl (.gpr 20) (bufferRoot s) none e8 rfl
  have c9' : Cursor s 9 (bufferSaved s) := c9
  obtain ⟨p9, c10⟩ := c9'.register (j := 10) entry rfl .x0 1 none rfl rfl
  have c10' : Cursor s 10 (failureCode s) := c10
  have loc10 : (failureCode s).readReg64 (.gpr 19) + 184#64 = lengthField s := rfl
  have grant10 := c10'.frame.readable _ _ entry.lengthRead
  have still10 := read_pushed_word entry (r := lengthLoan s) (by simp [inputs]) entry.lengthValid rfl
  have e10 : (program s.pc).evalInst instructions[10]! (failureCode s) = lengthLoaded s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 184)) (failureCode s) = _
    rw [load_gpr _ _ _ _ _ (loc10.symm ▸ grant10)]
    change ((failureCode s).writeReg64 (.gpr 21)
      ((failureCode s).mem.read64 ((failureCode s).readReg64 (.gpr 19) + 184#64))).advancePC = _
    rw [loc10]
    change (pushed s 6).mem.read64 (lengthField s) = s.mem.read64 (lengthField s) at still10
    change ((failureCode s).writeReg64 (.gpr 21) ((pushed s 6).mem.read64 (lengthField s))).advancePC = _
    rw [still10]
    rfl
  obtain ⟨p10, c11⟩ := c10'.register (j := 11) entry rfl (.gpr 21) (s.mem.read64 (lengthField s))
    (some (lengthField s, 8)) e10 rfl
  have c11' : Cursor s 11 (lengthLoaded s) := c11
  have loc11 : (lengthLoaded s).readReg64 (.gpr 20) + 0#64 = bufferRoot s := by
    rw [BitVec.add_zero]
    rfl
  have grant11 := c11'.frame.readable _ _ entry.sizeRead
  have still11 := read_pushed_word entry (r := sizeLoan s) (by simp [inputs]) entry.sizeValid rfl
  have e11 : (program s.pc).evalInst instructions[11]! (lengthLoaded s) = sizeLoaded s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (lengthLoaded s) = _
    rw [load_gpr _ _ _ _ _ (loc11.symm ▸ grant11)]
    change ((lengthLoaded s).writeReg64 (.gpr 9)
      ((lengthLoaded s).mem.read64 ((lengthLoaded s).readReg64 (.gpr 20) + 0#64))).advancePC = _
    rw [loc11]
    change (pushed s 6).mem.read64 (bufferRoot s) = s.mem.read64 (bufferRoot s) at still11
    change ((lengthLoaded s).writeReg64 (.gpr 9) ((pushed s 6).mem.read64 (bufferRoot s))).advancePC = _
    rw [still11]
    rfl
  have observe11 : observe (lengthLoaded s) instructions[11]! = ⟨(lengthLoaded s).pc, some (bufferRoot s, 8), none⟩ := by
    change (⟨(lengthLoaded s).pc, some ((lengthLoaded s).readReg64 (.gpr 20) + 0#64, 8), none⟩ : Access) = _
    rw [loc11]
  obtain ⟨p11, c12⟩ := c11'.register (j := 12) entry rfl (.gpr 9) (s.mem.read64 (bufferRoot s))
    (some (bufferRoot s, 8)) e11 observe11
  exact ⟨p7.append (p8.append (p9.append (p10.append p11))), c12⟩

end Discv5.LocalRecord.ARM64
