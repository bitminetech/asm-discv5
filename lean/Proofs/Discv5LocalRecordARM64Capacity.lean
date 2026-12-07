import Proofs.Discv5LocalRecordARM64Prepare

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)
open Discv5.Model.Closer.ARM64 (compareFlags)
open Discv5.Action.ARM64 (compare_gpr branch_low)

set_option Elab.async false
set_option maxRecDepth 6500

def available (s : State) : Address := s.mem.read64 (bufferRoot s) - 24#64

def checkedHeader (s : State) : State :=
  ((sizeLoaded s).writeReg64 (.gpr 9) (available s)).setPState (compareFlags (s.mem.read64 (bufferRoot s)) 24#64) |>.advancePC

def checkedLength (s : State) : State :=
  ((checkedHeader s).setPC (sitePC s.pc 14)).setPState (compareFlags (available s) (s.mem.read64 (lengthField s))) |>.advancePC

private theorem subtract_value (x y : Address) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~y + x) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~y), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem check_header {s : State} (entry : Entry s) (cursor : Cursor s 12 (sizeLoaded s)) :
    Replay s.pc (retPC s) (sizeLoaded s) [event s.pc 12] (checkedHeader s) ∧ Cursor s 13 (checkedHeader s) := by
  have effect : (program s.pc).evalInst instructions[12]! (sizeLoaded s) = checkedHeader s := by
    let v := s.mem.read64 (bufferRoot s)
    change (((sizeLoaded s).writeReg64 (.gpr 9) (AddWithCarry64 v (~~~24#64) true).1).setPState
      (compareFlags v 24#64)).advancePC = _
    rw [subtract_value]
    rfl
  have pc : (checkedHeader s).pc = sitePC s.pc 13 := by
    change (sizeLoaded s).pc + 4#64 = _
    rw [cursor.pc, next_pc _ (by decide : (13 : Site).val = (12 : Site).val + 1)]
  exact ⟨cursor.step entry _ effect (by change (⟨(sizeLoaded s).pc, none, none⟩ : Access) = _; rw [cursor.pc]; rfl),
    ⟨cursor.ready, pc, cursor.frame⟩⟩

theorem skip_header {s : State} (entry : Entry s) (cursor : Cursor s 13 (checkedHeader s)) :
    let i : Site := if bufferSize s < headerSize then 24 else 14
    Replay s.pc (retPC s) (checkedHeader s) [event s.pc 13] ((checkedHeader s).setPC (sitePC s.pc i)) ∧
      Cursor s i ((checkedHeader s).setPC (sitePC s.pc i)) := by
  have raw := branch_low s.pc (checkedHeader s) 44 (s.mem.read64 (bufferRoot s)) 24 rfl
  have finish : sitePC s.pc 13 + 44#64 = sitePC s.pc 24 := by
    change s.pc + 52#64 + 44#64 = s.pc + 96#64
    rw [BitVec.add_assoc]
    rfl
  have next : sitePC s.pc 13 + 4#64 = sitePC s.pc 14 := next_pc _ rfl
  have effect : (program s.pc).evalInst instructions[13]! (checkedHeader s) =
      (checkedHeader s).setPC (sitePC s.pc (if bufferSize s < headerSize then 24 else 14)) := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.bCond .CC 44) (checkedHeader s) = _
    rw [raw]
    change (if bufferSize s < headerSize then
      (checkedHeader s).setPC ((checkedHeader s).pc + 44#64) else (checkedHeader s).advancePC) = _
    by_cases short : bufferSize s < headerSize
    · rw [if_pos short, if_pos short, cursor.pc, finish]
    · rw [if_neg short, if_neg short]
      change (checkedHeader s).setPC ((checkedHeader s).pc + 4#64) = _
      rw [cursor.pc, next]
  exact ⟨cursor.step entry _ effect (by change (⟨(checkedHeader s).pc, none, none⟩ : Access) = _; rw [cursor.pc]; rfl),
    ⟨cursor.ready, rfl, cursor.frame⟩⟩

theorem check_length {s : State} (entry : Entry s) (cursor : Cursor s 14 ((checkedHeader s).setPC (sitePC s.pc 14))) :
    Replay s.pc (retPC s) ((checkedHeader s).setPC (sitePC s.pc 14)) [event s.pc 14] (checkedLength s) ∧
      Cursor s 15 (checkedLength s) := by
  let u := (checkedHeader s).setPC (sitePC s.pc 14)
  have effect : (program s.pc).evalInst instructions[14]! u = checkedLength s := compare_gpr s.pc u (.gpr 9) (.gpr 21)
  have next : (checkedLength s).pc = sitePC s.pc 15 := by
    change sitePC s.pc 14 + 4#64 = sitePC s.pc 15
    exact next_pc _ rfl
  exact ⟨cursor.step entry _ effect rfl, ⟨cursor.ready, next, cursor.frame⟩⟩

theorem size_after_header {s : State} (header : headerSize ≤ bufferSize s) :
    (available s).toNat = bufferSize s - headerSize := by
  unfold available
  exact BitVec.toNat_sub_of_le header

theorem skip_length {s : State} (entry : Entry s) (cursor : Cursor s 15 (checkedLength s))
    (header : headerSize ≤ bufferSize s) :
    let i : Site := if Fits s then 16 else 24
    Replay s.pc (retPC s) (checkedLength s) [event s.pc 15] ((checkedLength s).setPC (sitePC s.pc i)) ∧
      Cursor s i ((checkedLength s).setPC (sitePC s.pc i)) := by
  classical
  have raw := branch_low s.pc (checkedLength s) 36 (available s) (s.mem.read64 (lengthField s)) rfl
  have finish : sitePC s.pc 15 + 36#64 = sitePC s.pc 24 := by
    change s.pc + 60#64 + 36#64 = s.pc + 96#64
    rw [BitVec.add_assoc]
    rfl
  have next : sitePC s.pc 15 + 4#64 = sitePC s.pc 16 := next_pc _ rfl
  have eq : (available s).toNat < (s.mem.read64 (lengthField s)).toNat ↔ ¬Fits s := by
    rw [size_after_header header]
    change bufferSize s - headerSize < originSize s ↔ ¬headerSize + originSize s ≤ bufferSize s
    omega
  have effect : (program s.pc).evalInst instructions[15]! (checkedLength s) =
      (checkedLength s).setPC (sitePC s.pc (if Fits s then 16 else 24)) := by
    change (Discv5.Action.ARM64.program s.pc).evalInst (.bCond .CC 36) (checkedLength s) = _
    rw [raw]
    by_cases fits : Fits s
    · rw [if_neg (fun short => eq.mp short fits), if_pos fits]
      change (checkedLength s).setPC ((checkedLength s).pc + 4#64) = _
      rw [cursor.pc, next]
    · rw [if_pos (eq.mpr fits), if_neg fits]
      change (checkedLength s).setPC ((checkedLength s).pc + 36#64) = _
      rw [cursor.pc, finish]
  exact ⟨cursor.step entry _ effect (by change (⟨(checkedLength s).pc, none, none⟩ : Access) = _; rw [cursor.pc]; rfl),
    ⟨cursor.ready, rfl, cursor.frame⟩⟩

end Discv5.LocalRecord.ARM64
