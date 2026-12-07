import Requirements.Discv5IPFitsARM64
import Proofs.Discv5IPFitsARM64Stack
import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant eval_move eval_add eval_load8 eval_load64 write_same write_other)
open Discv5.Bucket.ARM64 (savedBytes saved_length)
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 4096

theorem CoreFrame.refl (s : State) : CoreFrame s s :=
  ⟨rfl, fun _ _ => rfl⟩

theorem CoreFrame.trans {s t u : State} (left : CoreFrame s t) (right : CoreFrame t u) :
    CoreFrame s u :=
  ⟨right.ambient.trans left.ambient, fun r preserved =>
    (right.registers r preserved).trans (left.registers r preserved)⟩

theorem CoreFrame.live {s t : State} (frame : CoreFrame s t) : t.status = s.status :=
  show (ARM64.ambient t).status = (ARM64.ambient s).status from congrArg State.status frame.ambient

theorem core_write (s : State) (r : BitVec 5) (v pc : Address) (scratch : clobbered r = true) :
    CoreFrame s (writeAt s r v pc) := by
  refine ⟨rfl, ?_⟩
  intro q protectedReg
  apply write_other
  intro same
  subst q
  rw [scratch] at protectedReg
  contradiction

theorem core_pc (s : State) (p : Address) : CoreFrame s (s.setPC p) :=
  ⟨rfl, fun _ _ => rfl⟩

theorem core_flags (s : State) (p : Address) (flags : PState) :
    CoreFrame s ((s.setPState flags).setPC p) :=
  ⟨rfl, fun _ _ => rfl⟩

def spilled (s : State) : Memory := s.mem.writeBytes (stack s).base (savedBytes s 6)

structure Cursor (initial : State) (i : Site) (s : State) : Prop where
  pc : s.pc = sitePC initial.pc i
  live : s.status = .Running
  mem : s.mem = spilled initial
  sp : s.sp = (stack initial).base
  frame : CoreFrame initial s

theorem site_add (base : Address) (a b : Site) (disp : Address)
    (same : BitVec.ofNat 64 (4 * a.val) + disp = BitVec.ofNat 64 (4 * b.val)) :
    sitePC base a + disp = sitePC base b := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) same

theorem Cursor.instruction {initial s t : State} {i : Site} (entry : Entry initial)
    (cursor : Cursor initial i s) (effect : (program initial.pc).evalInst instructions[i.val]! s = t)
    (event : observe s instructions[i.val]! = e) :
    Replay initial.pc (returnPC initial) s [e] t := by
  have loaded := caller_image_after_pushes entry (bytes := savedBytes initial 6) (by rw [saved_length]; decide)
  have step := retire_at entry i (cursor.mem.symm ▸ loaded) cursor.live cursor.pc effect
  rw [event] at step
  exact step

theorem Cursor.write {initial s : State} {i j : Site} (entry : Entry initial)
    (cursor : Cursor initial i s) (r : BitVec 5) (v : Address) (scratch : clobbered r = true)
    (effect : (program initial.pc).evalInst instructions[i.val]! s = writeAt s r v (sitePC initial.pc j))
    (event : observe s instructions[i.val]! = ⟨sitePC initial.pc i, access, none⟩) :
    let t := writeAt s r v (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, access, none⟩] t ∧ Cursor initial j t :=
  ⟨cursor.instruction entry effect event, rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans (core_write s r v _ scratch)⟩

theorem Cursor.jump {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (effect : (program initial.pc).evalInst instructions[i.val]! s = s.setPC (sitePC initial.pc j))
    (event : observe s instructions[i.val]! = ⟨sitePC initial.pc i, none, none⟩) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, none, none⟩] t ∧ Cursor initial j t :=
  ⟨cursor.instruction entry effect event, rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans (core_pc s _)⟩

theorem Cursor.constantAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (r : BitVec 5) (value : BitVec 16) (scratch : clobbered r = true) (valid : r ≠ 31#5)
    (code : instructions[i.val]! = .moveWide .W64 .MOVZ (.gpr r) value 0)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s r (value.zeroExtend 64) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, none, none⟩] t ∧ Cursor initial j t := by
  apply cursor.write entry r _ scratch
  · rw [code]
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.constant r value) s = _
    rw [eval_constant s r value valid, cursor.pc, site_add _ i j _ next]
  · rw [code]
    exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

theorem Cursor.moveAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (r src : BitVec 5) (scratch : clobbered r = true) (valid : r ≠ 31#5)
    (code : instructions[i.val]! = .logicalShift .W64 .ORR (.gpr r) .xzr (.gpr src) .LSL 0)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s r (s.readReg64 (.gpr src)) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, none, none⟩] t ∧ Cursor initial j t := by
  apply cursor.write entry r _ scratch
  · rw [code]
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.move r src) s = _
    rw [eval_move s r src valid, cursor.pc, site_add _ i j _ next]
  · rw [code]
    exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

theorem Cursor.addAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (r src : BitVec 5) (value : BitVec 12) (scratch : clobbered r = true) (valid : r ≠ 31#5)
    (code : instructions[i.val]! = .addSubImm .W64 .ADD (.gpr r) (.gpr src) value false)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s r (s.readReg64 (.gpr src) + value.zeroExtend 64) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, none, none⟩] t ∧ Cursor initial j t := by
  apply cursor.write entry r _ scratch
  · rw [code]
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.add r src value) s = _
    rw [eval_add s r src value valid, cursor.pc, site_add _ i j _ next]
  · rw [code]
    exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

theorem Cursor.loadByteAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (r src : BitVec 5) (offset p : Address) (scratch : clobbered r = true) (valid : r ≠ 31#5)
    (address : s.readReg64 (.gpr src) + offset = p) (readable : s.mem.canRead p 1 = true)
    (code : instructions[i.val]! = .ldr .W32 .B8 false (.gpr r) (.Offset (.gpr src) offset))
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s r (((s.mem.read8 (p)).zeroExtend 64)) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, some (p, 1), none⟩] t ∧ Cursor initial j t := by
  have permit : s.mem.canRead (s.readReg64 (.gpr src) + offset) 1 = true := address.symm ▸ readable
  apply cursor.write entry r _ scratch
  · rw [code]
    change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr r) (.Offset (.gpr src) offset)) s = _
    rw [eval_load8 s r src offset valid permit, cursor.pc, site_add _ i j _ next, address]
  · rw [code]
    change (⟨s.pc, some (s.readReg64 (.gpr src) + offset, 1), none⟩ : Access) = _
    rw [cursor.pc, address]

theorem Cursor.loadWordAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (r src : BitVec 5) (offset p : Address) (scratch : clobbered r = true) (valid : r ≠ 31#5)
    (address : s.readReg64 (.gpr src) + offset = p) (readable : s.mem.canRead p 8 = true)
    (code : instructions[i.val]! = .ldr .W64 .X64 false (.gpr r) (.Offset (.gpr src) offset))
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s r ((s.mem.read64 (p))) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, some (p, 8), none⟩] t ∧ Cursor initial j t := by
  have permit : s.mem.canRead (s.readReg64 (.gpr src) + offset) 8 = true := address.symm ▸ readable
  apply cursor.write entry r _ scratch
  · rw [code]
    change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr r) (.Offset (.gpr src) offset)) s = _
    rw [eval_load64 s r src offset valid permit, cursor.pc, site_add _ i j _ next, address]
  · rw [code]
    change (⟨s.pc, some (s.readReg64 (.gpr src) + offset, 8), none⟩ : Access) = _
    rw [cursor.pc, address]

theorem Cursor.cbzAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (width : Width) (r : BitVec 5) (offset : Address) (zero : Bool)
    (code : instructions[i.val]! = .cbz width false (.gpr r) offset)
    (test : (s.readReg width (.gpr r) == 0#64) = zero)
    (next : BitVec.ofNat 64 (4 * i.val) + (if zero then offset else 4#64) = BitVec.ofNat 64 (4 * j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, none, none⟩] t ∧ Cursor initial j t := by
  apply cursor.jump entry
  · rw [code]
    change (if s.readReg width (.gpr r) == 0#64 then s.setPC (s.pc + offset) else s.advancePC) = _
    rw [test]
    cases zero with
    | false =>
      change s.setPC (s.pc + 4#64) = _
      rw [cursor.pc, site_add _ i j 4#64 (by simpa using next)]
    | true =>
      change s.setPC (s.pc + offset) = _
      rw [cursor.pc, site_add _ i j offset (by simpa using next)]
  · rw [code]
    exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

theorem Cursor.jumpAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (offset : Address) (code : instructions[i.val]! = .b offset)
    (next : BitVec.ofNat 64 (4 * i.val) + offset = BitVec.ofNat 64 (4 * j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, none, none⟩] t ∧ Cursor initial j t := by
  apply cursor.jump entry
  · rw [code]
    change s.setPC (s.pc + offset) = _
    rw [cursor.pc, site_add _ i j offset next]
  · rw [code]
    exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

theorem Cursor.cbnzAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (width : Width) (r : BitVec 5) (offset : Address) (zero : Bool)
    (code : instructions[i.val]! = .cbz width true (.gpr r) offset)
    (test : ((s.readReg width (.gpr r) == 0#64) != true) = zero)
    (next : BitVec.ofNat 64 (4 * i.val) + (if zero then offset else 4#64) = BitVec.ofNat 64 (4 * j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, none, none⟩] t ∧ Cursor initial j t := by
  apply cursor.jump entry
  · rw [code]
    change (if (s.readReg width (.gpr r) == 0#64) != true then s.setPC (s.pc + offset) else s.advancePC) = _
    rw [test]
    cases zero with
    | false =>
      change s.setPC (s.pc + 4#64) = _
      rw [cursor.pc, site_add _ i j 4#64 (by simpa using next)]
    | true =>
      change s.setPC (s.pc + offset) = _
      rw [cursor.pc, site_add _ i j offset (by simpa using next)]
  · rw [code]
    exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

theorem Cursor.compareAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (left right : Reg)
    (code : instructions[i.val]! = .addSubShift .W64 .SUBS .xzr left right .LSL 0)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := (s.setPState (compareFlags (s.readReg64 left) (s.readReg64 right))).setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, none, none⟩] t ∧ Cursor initial j t := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      (s.setPState (compareFlags (s.readReg64 left) (s.readReg64 right))).setPC (sitePC initial.pc j) := by
    rw [code, eval_shared]
    change (Discv5.Action.ARM64.program initial.pc).evalInst (.addSubShift .W64 .SUBS .xzr left right .LSL 0) s = _
    rw [Discv5.Action.ARM64.compare_gpr]
    change (s.setPState (compareFlags (s.readReg64 left) (s.readReg64 right))).setPC (s.pc + 4#64) = _
    rw [cursor.pc, site_add _ i j _ next]
  have obs : observe s instructions[i.val]! = ⟨sitePC initial.pc i, none, none⟩ := by
    rw [code]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc
  exact ⟨cursor.instruction entry effect obs, rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans (core_flags s _ _)⟩

theorem Cursor.condAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (cond : CondCode) (offset : Address) (taken : Bool) (code : instructions[i.val]! = .bCond cond offset)
    (test : ConditionHolds cond s.pstate = taken)
    (next : BitVec.ofNat 64 (4 * i.val) + (if taken then offset else 4#64) = BitVec.ofNat 64 (4 * j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, none, none⟩] t ∧ Cursor initial j t := by
  apply cursor.jump entry
  · rw [code]
    change (if ConditionHolds cond s.pstate then s.setPC (s.pc + offset) else s.advancePC) = _
    rw [test]
    cases taken <;>
      change s.setPC (s.pc + _) = _ <;>
      rw [cursor.pc, site_add _ i j _ (by simpa using next)]
  · rw [code]
    exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

theorem Cursor.orAt {initial s : State} {i j : Site} (entry : Entry initial)
    (cursor : Cursor initial i s) (dst : BitVec 5) (lhs rhs : Reg)
    (scratch : clobbered dst = true)
    (code : instructions[i.val]! = .logicalShift .W64 .ORR (.gpr dst) lhs rhs .LSL 0)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let t := writeAt s dst (s.readReg64 lhs ||| s.readReg64 rhs) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc i, none, none⟩] t ∧ Cursor initial j t := by
  apply cursor.write entry dst _ scratch
  · rw [code]
    change writeAt s dst (s.readReg64 lhs ||| (s.readReg64 rhs <<< (0 : Nat))) (s.pc + 4#64) = _
    rw [BitVec.shiftLeft_zero, cursor.pc, site_add _ i j _ next]
  · rw [code]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc

end Discv5.IPFits.ARM64
