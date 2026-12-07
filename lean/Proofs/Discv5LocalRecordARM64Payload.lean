import Proofs.Discv5LocalRecordARM64Capacity

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access offset_in add_imm wordBytes write64_bytes)
open Discv5.Action.ARM64 (move_gpr store_gpr group_span)

set_option Elab.async false
set_option maxRecDepth 6500

def setOutputHeader (s u : State) (off : Nat) (value : Address) : State :=
  (u.setMem (u.mem.write64 (bufferRoot s + BitVec.ofNat 64 off) value)).advancePC

theorem Cursor.store {s u : State} {i j : Site} (entry : Entry s) (cursor : Cursor s i u)
    (next : j.val = i.val + 1) (off : Nat) (value : Address) (fit : off + 8 ≤ bufferSize s)
    (effect : (program s.pc).evalInst instructions[i.val]! u = setOutputHeader s u off value)
    (obs : observe u instructions[i.val]! = ⟨u.pc, none, some (bufferRoot s + BitVec.ofNat 64 off, 8)⟩) :
    Replay s.pc (retPC s) u [event s.pc i none (some (bufferRoot s + BitVec.ofNat 64 off, 8))] (setOutputHeader s u off value) ∧
      Cursor s j (setOutputHeader s u off value) := by
  refine ⟨cursor.step entry _ effect (by rw [obs, cursor.pc]; rfl), ⟨cursor.ready, ?_, ?_⟩⟩
  · change u.pc + 4#64 = _
    rw [cursor.pc, next_pc _ next]
  · change Frame s (u.mem.write64 (bufferRoot s + BitVec.ofNat 64 off) value)
    rw [write64_bytes]
    apply cursor.frame.store
    intro k hk
    have bound : k < 8 := hk
    exact .inr (group_span entry.bufferValid (offset := off) (width := 8) fit k bound)

def startsRecord (s : State) : State := (checkedLength s).setPC (sitePC s.pc 16)
def offsetReg (s : State) : State := writeNext (startsRecord s) (.gpr 9) 24
def offsetStored (s : State) : State := setOutputHeader s (offsetReg s) 8 24
def countStored (s : State) : State := setOutputHeader s (offsetStored s) 16 (s.mem.read64 (lengthField s))
def copyDst (s : State) : State := writeNext (countStored s) .x0 (payload s).base
def copySrc (s : State) : State := writeNext (copyDst s) .x1 (bytesField s)
def copyArgs (s : State) : State := writeNext (copySrc s) .x2 (s.mem.read64 (lengthField s))

def payloadTrace (s : State) : List Access :=
  [event s.pc 16, event s.pc 17 none (some (bufferRoot s + 8#64, 8)),
   event s.pc 18 none (some (bufferRoot s + 16#64, 8)), event s.pc 19, event s.pc 20, event s.pc 21]

theorem output_arguments {s : State} (entry : Entry s) (fits : Fits s) (start : Cursor s 16 (startsRecord s)) :
    Replay s.pc (retPC s) (startsRecord s) (payloadTrace s) (copyArgs s) ∧ Cursor s 22 (copyArgs s) := by
  have hfits : 24 + originSize s ≤ bufferSize s := fits
  obtain ⟨p16, c17⟩ := start.register (j := 17) entry rfl (.gpr 9) 24 none rfl rfl
  have c17' : Cursor s 17 (offsetReg s) := c17
  have a17 : (offsetReg s).readReg64 (.gpr 20) + 8#64 = bufferRoot s + 8#64 := rfl
  have grant17 := local_grant entry c17'.frame 8 8 (by omega)
  have e17 : (program s.pc).evalInst instructions[17]! (offsetReg s) = offsetStored s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 20) 8)) (offsetReg s) = _
    rw [store_gpr _ _ _ _ _ (a17.symm ▸ grant17)]
    change ((offsetReg s).setMem ((offsetReg s).mem.write64
      ((offsetReg s).readReg64 (.gpr 20) + 8#64) ((offsetReg s).readReg64 (.gpr 9)))).advancePC = _
    rw [a17]
    rfl
  obtain ⟨p17, c18⟩ := c17'.store (j := 18) entry rfl 8 24 (by omega) e17 rfl
  have c18' : Cursor s 18 (offsetStored s) := c18
  have a18 : (offsetStored s).readReg64 (.gpr 20) + 16#64 = bufferRoot s + 16#64 := rfl
  have grant18 := local_grant entry c18'.frame 16 8 (by omega)
  have e18 : (program s.pc).evalInst instructions[18]! (offsetStored s) = countStored s := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.str .X64 (.gpr 21) (.Offset (.gpr 20) 16)) (offsetStored s) = _
    rw [store_gpr _ _ _ _ _ (a18.symm ▸ grant18)]
    change ((offsetStored s).setMem ((offsetStored s).mem.write64
      ((offsetStored s).readReg64 (.gpr 20) + 16#64) ((offsetStored s).readReg64 (.gpr 21)))).advancePC = _
    rw [a18]
    rfl
  obtain ⟨p18, c19⟩ := c18'.store (j := 19) entry rfl 16 (s.mem.read64 (lengthField s)) (by omega) e18 rfl
  have c19' : Cursor s 19 (countStored s) := c19
  have e19 : (program s.pc).evalInst instructions[19]! (countStored s) = copyDst s :=
    add_imm s.pc (countStored s) .x0 (.gpr 20) 24
  obtain ⟨p19, c20⟩ := c19'.register (j := 20) entry rfl .x0 (payload s).base none e19 rfl
  have e20 : (program s.pc).evalInst instructions[20]! (copyDst s) = copySrc s := add_imm s.pc (copyDst s) .x1 (.gpr 19) 192
  obtain ⟨p20, c21⟩ := c20.register (j := 21) entry rfl .x1 (bytesField s) none e20 rfl
  have e21 : (program s.pc).evalInst instructions[21]! (copySrc s) = copyArgs s := move_gpr s.pc (copySrc s) .x2 (.gpr 21)
  obtain ⟨p21, c22⟩ := c21.register (j := 22) entry rfl .x2 (s.mem.read64 (lengthField s)) none e21 rfl
  exact ⟨p16.append (p17.append (p18.append (p19.append (p20.append p21)))), c22⟩

end Discv5.LocalRecord.ARM64
