import Proofs.Discv5CandidateInsertARM64Stack
import Proofs.Discv5NodeCountARM64Step

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant eval_move eval_add eval_load64 eval_compare)
open Discv5.Model.Closer.ARM64 (compareFlags)

def IOFrame (s t : State) : Prop := t.trace = s.trace ∧ t.oracleIdx = s.oracleIdx

theorem IOFrame.trans {s t u : State} (first : IOFrame s t) (second : IOFrame t u) : IOFrame s u :=
  ⟨second.1.trans first.1, second.2.trans first.2⟩

structure Cursor (initial : State) (i : Site) (s : State) : Prop where
  loaded : ImageLoaded initial.pc s.mem
  here : s.pc = sitePC initial.pc i
  live : s.status = .Running
  io : IOFrame initial s

def event (base : Address) (i : Site) (read : Option (Address × Nat) := none) : Access :=
  ⟨sitePC base i, read, none⟩

theorem site_add (base : Address) (i j : Site) (delta : Address)
    (distance : BitVec.ofNat 64 (4 * i.val) + delta = BitVec.ofNat 64 (4 * j.val)) :
    sitePC base i + delta = sitePC base j := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) distance

theorem Cursor.write {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (register : BitVec 5) (value : Address) (read : Option (Address × Nat))
    (effect : (program initial.pc).evalInst instructions[i.val]! s =
      writeAt s register value (sitePC initial.pc j))
    (seen : observe initial.pc s instructions[i.val]! = event initial.pc i read) :
    let t := writeAt s register value (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i read] t ∧ Cursor initial j t := by
  have step := retire_at entry i cursor.loaded cursor.live cursor.here effect
  rw [seen] at step
  exact ⟨step, ⟨cursor.loaded, rfl, cursor.live, cursor.io⟩⟩

theorem Cursor.move {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (dst src : BitVec 5) (dstOK : dst ≠ 31#5)
    (opcode : instructions[i.val]! = .logicalShift .W64 .ORR (.gpr dst) .xzr (.gpr src) .LSL 0)
    (following : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s dst (s.readReg64 (.gpr src)) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  apply cursor.write entry dst _ none
  · rw [opcode]
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.move dst src) s = _
    rw [eval_move s dst src dstOK, cursor.here, site_add initial.pc i j 4#64 following]
  · rw [opcode]; exact congrArg (fun pc => Discv5.Bucket.ARM64.Access.mk pc none none) cursor.here

theorem Cursor.add {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (dst src : BitVec 5) (value : BitVec 12) (dstOK : dst ≠ 31#5)
    (opcode : instructions[i.val]! = .addSubImm .W64 .ADD (.gpr dst) (.gpr src) value false)
    (following : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s dst (s.readReg64 (.gpr src) + value.zeroExtend 64) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  apply cursor.write entry dst _ none
  · rw [opcode]
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.add dst src value) s = _
    rw [eval_add s dst src value dstOK, cursor.here, site_add initial.pc i j 4#64 following]
  · rw [opcode]; exact congrArg (fun pc => Discv5.Bucket.ARM64.Access.mk pc none none) cursor.here

theorem Cursor.constant {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (dst : BitVec 5) (value : BitVec 16) (dstOK : dst ≠ 31#5)
    (opcode : instructions[i.val]! = .moveWide .W64 .MOVZ (.gpr dst) value 0)
    (following : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s dst (value.zeroExtend 64) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  apply cursor.write entry dst _ none
  · rw [opcode]
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.constant dst value) s = _
    rw [eval_constant s dst value dstOK, cursor.here, site_add initial.pc i j 4#64 following]
  · rw [opcode]; exact congrArg (fun pc => Discv5.Bucket.ARM64.Access.mk pc none none) cursor.here

theorem Cursor.load64 {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (dst src : BitVec 5) (delta : Address) (dstOK : dst ≠ 31#5)
    (opcode : instructions[i.val]! = .ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) delta))
    (following : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val))
    (granted : s.mem.canRead (s.readReg64 (.gpr src) + delta) 8 = true) :
    let a := s.readReg64 (.gpr src) + delta
    let t := writeAt s dst (s.mem.read64 a) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i (some (a, 8))] t ∧ Cursor initial j t := by
  apply cursor.write entry dst _ _
  · rw [opcode]
    change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) delta)) s = _
    rw [eval_load64 s dst src delta dstOK granted, cursor.here, site_add initial.pc i j 4#64 following]
  · rw [opcode]
    change Discv5.Bucket.ARM64.Access.mk s.pc (some (s.readReg64 (.gpr src) + delta, 8)) none = _
    exact congrArg (fun pc => Discv5.Bucket.ARM64.Access.mk pc _ none) cursor.here

theorem Cursor.cbnz {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (delta : Address) (taken : Bool) (opcode : instructions[i.val]! = .cbz .W64 true .x0 delta)
    (test : (!(s.readReg64 .x0 == 0#64)) = taken)
    (following : BitVec.ofNat 64 (4 * i.val) + (if taken then delta else 4#64) = BitVec.ofNat 64 (4 * j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s = s.setPC (sitePC initial.pc j) := by
    rw [opcode]
    change (if (s.readReg64 .x0 == 0#64) != true then s.setPC (s.pc + delta) else s.advancePC) = _
    have boolCompare (value : Bool) : (value != true) = !value := by cases value <;> rfl
    rw [boolCompare, test]
    cases taken with
    | false =>
      change s.setPC (s.pc + 4#64) = _
      rw [cursor.here, site_add initial.pc i j 4#64 (by simpa using following)]
    | true =>
      change s.setPC (s.pc + delta) = _
      rw [cursor.here, site_add initial.pc i j delta (by simpa using following)]
  have stepped := retire_at entry i cursor.loaded cursor.live cursor.here effect
  have observed : observe initial.pc s instructions[i.val]! = event initial.pc i := by
    rw [opcode]
    exact congrArg (fun pc => Discv5.Bucket.ARM64.Access.mk pc none none) cursor.here
  rw [observed] at stepped
  exact ⟨stepped, ⟨cursor.loaded, rfl, cursor.live, cursor.io⟩⟩

theorem Cursor.compare {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (left right : BitVec 5)
    (opcode : instructions[i.val]! = .addSubShift .W64 .SUBS .xzr (.gpr left) (.gpr right) .LSL 0)
    (following : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let flags := compareFlags (s.readReg64 (.gpr left)) (s.readReg64 (.gpr right))
    let t := (s.setPState flags).setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  let flags := compareFlags (s.readReg64 (.gpr left)) (s.readReg64 (.gpr right))
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      (s.setPState flags).setPC (sitePC initial.pc j) := by
    rw [opcode]
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.compare left right) s = _
    rw [eval_compare]
    change (s.setPState flags).setPC (s.pc + 4#64) = _
    rw [cursor.here, site_add initial.pc i j 4#64 following]
  have retire := retire_at entry i cursor.loaded cursor.live cursor.here effect
  have observed : observe initial.pc s instructions[i.val]! = event initial.pc i := by
    rw [opcode]
    exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) cursor.here
  rw [observed] at retire
  exact ⟨retire, ⟨cursor.loaded, rfl, cursor.live, cursor.io⟩⟩

theorem Cursor.conditional {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (condition : CondCode) (delta : Address) (taken : Bool) (opcode : instructions[i.val]! = .bCond condition delta)
    (test : ConditionHolds condition s.pstate = taken)
    (following : BitVec.ofNat 64 (4 * i.val) + (if taken then delta else 4#64) = BitVec.ofNat 64 (4 * j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s = s.setPC (sitePC initial.pc j) := by
    rw [opcode]
    change (if ConditionHolds condition s.pstate then s.setPC (s.pc + delta) else s.advancePC) = _
    rw [test]
    cases taken with
    | false =>
      change s.setPC (s.pc + 4#64) = _
      rw [cursor.here, site_add initial.pc i j 4#64 (by simpa using following)]
    | true =>
      change s.setPC (s.pc + delta) = _
      rw [cursor.here, site_add initial.pc i j delta (by simpa using following)]
  have retire := retire_at entry i cursor.loaded cursor.live cursor.here effect
  have observed : observe initial.pc s instructions[i.val]! = event initial.pc i := by
    rw [opcode]
    exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) cursor.here
  rw [observed] at retire
  exact ⟨retire, ⟨cursor.loaded, rfl, cursor.live, cursor.io⟩⟩

theorem Cursor.carry {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (delta : Address) (taken : Bool) (opcode : instructions[i.val]! = .bCond .CS delta)
    (test : s.pstate.c = taken)
    (following : BitVec.ofNat 64 (4 * i.val) + (if taken then delta else 4#64) = BitVec.ofNat 64 (4 * j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t :=
  cursor.conditional entry .CS delta taken opcode test following

theorem Cursor.compareImmediate {initial s : State} {i j : Site} (entry : Entry initial)
    (cursor : Cursor initial i s) (left : BitVec 5) (right : BitVec 12)
    (opcode : instructions[i.val]! = .addSubImm .W64 .SUBS .xzr (.gpr left) right false)
    (following : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let flags := compareFlags (s.readReg64 (.gpr left)) (right.zeroExtend 64)
    let t := (s.setPState flags).setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  let flags := compareFlags (s.readReg64 (.gpr left)) (right.zeroExtend 64)
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      (s.setPState flags).setPC (sitePC initial.pc j) := by
    rw [opcode]
    change (s.setPState flags).setPC (s.pc + 4#64) = (s.setPState flags).setPC (sitePC initial.pc j)
    rw [cursor.here, site_add initial.pc i j 4#64 following]
  have retire := retire_at entry i cursor.loaded cursor.live cursor.here effect
  have observed : observe initial.pc s instructions[i.val]! = event initial.pc i := by
    rw [opcode]
    exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) cursor.here
  rw [observed] at retire
  exact ⟨retire, ⟨cursor.loaded, rfl, cursor.live, cursor.io⟩⟩

theorem Cursor.jump {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (delta : Address) (opcode : instructions[i.val]! = .b delta)
    (distance : BitVec.ofNat 64 (4 * i.val) + delta = BitVec.ofNat 64 (4 * j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [event initial.pc i] t ∧ Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s = s.setPC (sitePC initial.pc j) := by
    rw [opcode]
    change s.setPC (s.pc + delta) = _
    rw [cursor.here, site_add initial.pc i j delta distance]
  have retire := retire_at entry i cursor.loaded cursor.live cursor.here effect
  have observed : observe initial.pc s instructions[i.val]! = event initial.pc i := by
    rw [opcode]
    exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) cursor.here
  rw [observed] at retire
  exact ⟨retire, ⟨cursor.loaded, rfl, cursor.live, cursor.io⟩⟩

end Discv5.CandidateInsert.ARM64
