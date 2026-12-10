import Models.Discv5NodeAddARM64Contract
import Proofs.Discv5NodeAddARM64Prologue
import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5IPLANARM64
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant eval_move eval_load64)
open Discv5.Model.Closer.ARM64 (compareFlags)
open Discv5.Bucket.ARM64 (add_imm)

set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

structure Cursor (initial : State) (i : Site) (s : State) : Prop where
  image : ImageLoaded initial.pc s.mem
  running : s.status = .Running
  pc : s.pc = sitePC initial.pc i

theorem Cursor.retire {g : State} {s t : State} {i j : Site} (entry : Entry g enr)
    (here : Cursor g i s) (step : (program g.pc).evalInst instructions[i.val]! s = t)
    (memory : t.mem = s.mem) (alive : t.status = s.status) (pc : t.pc = sitePC g.pc j) :
    Replay g.pc (continuation g) s [.caller (observe s instructions[i.val]!)] t ∧ Cursor g j t :=
  ⟨retire_inside entry i here.image here.running here.pc step,
    ⟨memory.symm ▸ here.image, alive.trans here.running, pc⟩⟩

theorem Cursor.move {initial s : State} {i j : Site} (entry : Entry initial enr) (here : Cursor initial i s)
    (dst src : BitVec 5) (valid : dst ≠ 31#5)
    (code : instructions[i.val]! = .logicalShift .W64 .ORR (.gpr dst) .xzr (.gpr src) .LSL 0)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let t := writeAt s dst (s.readReg64 (.gpr src)) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [marked initial i] t ∧ Cursor initial j t := by
  let t := writeAt s dst (s.readReg64 (.gpr src)) (sitePC initial.pc j)
  have step : (program initial.pc).evalInst instructions[i.val]! s = t := by
    rw [code]
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.move dst src) s = _
    rw [eval_move s dst src valid,here.pc,site_edge _ _ _ 4#64 edge]
  have result := here.retire entry step rfl rfl rfl
  rw [code] at result
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] t ∧ Cursor initial j t) at result
  rwa [here.pc] at result

theorem Cursor.literal {initial s : State} {i j : Site} (entry : Entry initial enr) (here : Cursor initial i s)
    (dst : BitVec 5) (value : BitVec 16) (valid : dst ≠ 31#5)
    (code : instructions[i.val]! = .moveWide .W64 .MOVZ (.gpr dst) value 0)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let t := writeAt s dst (value.zeroExtend 64) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [marked initial i] t ∧ Cursor initial j t := by
  let t := writeAt s dst (value.zeroExtend 64) (sitePC initial.pc j)
  have step : (program initial.pc).evalInst instructions[i.val]! s = t := by
    rw [code]
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.constant dst value) s = _
    rw [eval_constant s dst value valid,here.pc,site_edge _ _ _ 4#64 edge]
  have result := here.retire entry step rfl rfl rfl
  rw [code] at result
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] t ∧ Cursor initial j t) at result
  rwa [here.pc] at result

theorem Cursor.load {initial s : State} {i j : Site} (entry : Entry initial enr) (here : Cursor initial i s)
    (dst src : BitVec 5) (off : Address) (valid : dst ≠ 31#5)
    (readable : s.mem.canRead (s.readReg64 (.gpr src)+off) 8 = true)
    (code : instructions[i.val]! = .ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let address := s.readReg64 (.gpr src)+off
    let t := writeAt s dst (s.mem.read64 address) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [.caller ⟨sitePC initial.pc i,some (address,8),none⟩] t ∧
      Cursor initial j t := by
  let address := s.readReg64 (.gpr src)+off
  let t := writeAt s dst (s.mem.read64 address) (sitePC initial.pc j)
  have step : (program initial.pc).evalInst instructions[i.val]! s = t := by
    rw [code]
    change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s = _
    rw [eval_load64 s dst src off valid readable,here.pc,site_edge _ _ _ 4#64 edge]
  have result := here.retire entry step rfl rfl rfl
  rw [code] at result
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,some (address,8),none⟩] t ∧ Cursor initial j t) at result
  rwa [here.pc] at result


theorem Cursor.add {initial s : State} {i j : Site} (entry : Entry initial enr) (here : Cursor initial i s)
    (dst : BitVec 5) (src : Reg) (value : BitVec 12)
    (code : instructions[i.val]! = .addSubImm .W64 .ADD (.gpr dst) src value false)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let t := writeAt s dst (s.readReg64 src+value.zeroExtend 64) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [marked initial i] t ∧ Cursor initial j t := by
  let t := writeAt s dst (s.readReg64 src+value.zeroExtend 64) (sitePC initial.pc j)
  have effect : (program initial.pc).evalInst instructions[i.val]! s = t := by
    rw [code]
    change (Discv5.Bucket.ARM64.program initial.pc).evalInst (.addSubImm .W64 .ADD (.gpr dst) src value false) s = _
    rw [add_imm]
    change writeAt s dst (s.readReg64 src+value.zeroExtend 64) (s.pc+4#64) = _
    rw [here.pc,site_edge _ _ _ 4#64 edge]
  have path := here.retire (j:=j) entry effect rfl rfl rfl
  rw [code] at path
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] t ∧ Cursor initial j t) at path
  rwa [here.pc] at path

theorem Cursor.link {initial s : State} {i : Site} (entry : Entry initial enr) (here : Cursor initial i s)
    (delta target : Address) (code : instructions[i.val]! = .bl delta)
    (destination : sitePC initial.pc i+delta = target) :
    Replay initial.pc (continuation initial) s [marked initial i] (linked initial s i target) := by
  have step : (program initial.pc).evalInst instructions[i.val]! s = linked initial s i target := by
    rw [code]
    change (s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+delta) = _
    rw [here.pc,destination]
    rfl
  have path := retire_inside entry i here.image here.running here.pc step
  rw [code] at path
  change Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] _ at path
  rwa [here.pc] at path


theorem Cursor.zeroBranch {initial s : State} {i yes no : Site} (entry : Entry initial enr)
    (here : Cursor initial i s) (r : BitVec 5) (offset : Address)
    (code : instructions[i.val]! = .cbz .W64 false (.gpr r) offset)
    (taken : BitVec.ofNat 64 (4*i.val)+offset = BitVec.ofNat 64 (4*yes.val))
    (fall : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*no.val)) :
    let target := if s.readReg64 (.gpr r) = 0#64 then yes else no
    let t := s.setPC (sitePC initial.pc target)
    Replay initial.pc (continuation initial) s [marked initial i] t ∧ Cursor initial target t := by
  let target := if s.readReg64 (.gpr r) = 0#64 then yes else no
  have effect : (program initial.pc).evalInst instructions[i.val]! s = s.setPC (sitePC initial.pc target) := by
    rw [code]
    change (if s.readReg64 (.gpr r) == 0#64 then s.setPC (s.pc+offset) else s.advancePC) = _
    by_cases zero : s.readReg64 (.gpr r) = 0#64
    · rw [if_pos (beq_iff_eq.mpr zero),here.pc,site_edge _ _ _ offset taken]
      simp only [target,if_pos zero]
    · rw [if_neg (fun same => zero (beq_iff_eq.mp same))]
      change s.setPC (s.pc+4#64) = _
      rw [here.pc,site_edge _ _ _ 4#64 fall]
      simp only [target,if_neg zero]
  have run := here.retire (j:=target) entry effect rfl rfl rfl
  rw [code] at run
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] _ ∧ Cursor initial target _) at run
  rwa [here.pc] at run
theorem Cursor.nonzeroBranch {initial s : State} {i yes no : Site} (entry : Entry initial enr)
    (here : Cursor initial i s) (r : BitVec 5) (offset : Address)
    (code : instructions[i.val]! = .cbz .W64 true (.gpr r) offset)
    (taken : BitVec.ofNat 64 (4*i.val)+offset = BitVec.ofNat 64 (4*yes.val))
    (fall : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*no.val)) :
    let target := if s.readReg64 (.gpr r) = 0#64 then no else yes
    let t := s.setPC (sitePC initial.pc target)
    Replay initial.pc (continuation initial) s [marked initial i] t ∧ Cursor initial target t := by
  let target := if s.readReg64 (.gpr r) = 0#64 then no else yes
  have effect : (program initial.pc).evalInst instructions[i.val]! s = s.setPC (sitePC initial.pc target) := by
    rw [code]
    change (if (s.readReg64 (.gpr r) == 0#64) != true then s.setPC (s.pc+offset) else s.advancePC) = _
    by_cases zero : s.readReg64 (.gpr r) = 0#64
    · rw [beq_iff_eq.mpr zero]
      change s.setPC (s.pc+4#64) = _
      rw [here.pc,site_edge _ _ _ 4#64 fall]
      simp only [target,if_pos zero]
    · rw [beq_eq_false_iff_ne.mpr zero]
      change s.setPC (s.pc+offset) = _
      rw [here.pc,site_edge _ _ _ offset taken]
      simp only [target,if_neg zero]
  have run := here.retire (j:=target) entry effect rfl rfl rfl
  rw [code] at run
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] _ ∧ Cursor initial target _) at run
  rwa [here.pc] at run

end Discv5.NodeAdd.ARM64
