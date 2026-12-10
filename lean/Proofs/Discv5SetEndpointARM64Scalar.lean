import Proofs.Discv5SetEndpointARM64Stack
import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5IPLANARM64
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant eval_move eval_load64)
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

structure Cursor (initial : State) (i : Site) (s : State) : Prop where
  image : ImageLoaded initial.pc s.mem
  running : s.status = .Running
  pc : s.pc = sitePC initial.pc i

def marked (s : State) (i : Site) : Event := .caller ⟨sitePC s.pc i,none,none⟩

theorem site_edge (base : Address) (i j : Site) (delta : Address)
    (edge : BitVec.ofNat 64 (4*i.val)+delta = BitVec.ofNat 64 (4*j.val)) :
    sitePC base i+delta = sitePC base j := by
  simpa only [sitePC,BitVec.add_assoc] using congrArg (base + ·) edge

theorem Cursor.retire {g : State} {s t : State} {i j : Site} (entry : Entry g)
    (here : Cursor g i s) (step : (program g.pc).evalInst instructions[i.val]! s = t)
    (memory : t.mem = s.mem) (alive : t.status = s.status) (pc : t.pc = sitePC g.pc j) :
    Replay g.pc (continuation g) s [.caller (observe s instructions[i.val]!)] t ∧ Cursor g j t :=
  ⟨retire_inside entry i here.image here.running here.pc step,
    ⟨memory.symm ▸ here.image, alive.trans here.running, pc⟩⟩

theorem Cursor.move {initial s : State} {i j : Site} (entry : Entry initial) (here : Cursor initial i s)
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

theorem Cursor.literal {initial s : State} {i j : Site} (entry : Entry initial) (here : Cursor initial i s)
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

theorem Cursor.load {initial s : State} {i j : Site} (entry : Entry initial) (here : Cursor initial i s)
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


def compareAt (s : State) (value expected pc : Address) : State :=
  (s.setPState (compareFlags value expected)).setPC pc

theorem family_case {initial s : State} {i mid eq ne : Site} (entry : Entry initial)
    (here : Cursor initial i s) (value : BitVec 12) (offset : Address)
    (cmp : instructions[i.val]! = .addSubImm .W64 .SUBS .xzr (.gpr 9) value false)
    (branch : instructions[mid.val]! = .bCond .NE offset)
    (cmpEdge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*mid.val))
    (eqEdge : BitVec.ofNat 64 (4*mid.val)+4#64 = BitVec.ofNat 64 (4*eq.val))
    (neEdge : BitVec.ofNat 64 (4*mid.val)+offset = BitVec.ofNat 64 (4*ne.val)) :
    let choice := if s.readReg64 (.gpr 9) = value.zeroExtend 64 then eq else ne
    let t := compareAt s (s.readReg64 (.gpr 9)) (value.zeroExtend 64) (sitePC initial.pc choice)
    Replay initial.pc (continuation initial) s [marked initial i,marked initial mid] t ∧
      Cursor initial choice t := by
  let x := s.readReg64 (.gpr 9)
  let y := value.zeroExtend 64
  let u := compareAt s x y (sitePC initial.pc mid)
  have cmpStep : (program initial.pc).evalInst instructions[i.val]! s = u := by
    rw [cmp]
    change (s.setPState (compareFlags x y)).setPC (s.pc+4#64) = _
    rw [here.pc,site_edge _ _ _ 4#64 cmpEdge]
    rfl
  have uc : Cursor initial mid u := ⟨here.image,here.running,rfl⟩
  let choice := if x=y then eq else ne
  let t := compareAt s x y (sitePC initial.pc choice)
  have step : (program initial.pc).evalInst instructions[mid.val]! u = t := by
    rw [branch]
    change (if !(compareFlags x y).z then u.setPC (u.pc+offset) else u.advancePC) = _
    have flags : (compareFlags x y).z = (x == y) := Discv5.IPLAN.ARM64.cmp64_eq x y
    rw [flags]
    have pc : u.pc = sitePC initial.pc mid := rfl
    by_cases same : x=y
    · have v : (x == y) = true := beq_iff_eq.mpr same
      rw [v]
      change u.setPC (u.pc+4#64) = t
      rw [pc,site_edge _ _ _ 4#64 eqEdge]
      simp only [t,choice,if_pos same,u,compareAt,State.setPC]
    · have v : (x == y) = false := beq_eq_false_iff_ne.mpr same
      rw [v]
      change u.setPC (u.pc+offset) = t
      rw [pc,site_edge _ _ _ offset neEdge]
      simp only [t,choice,if_neg same,u,compareAt,State.setPC]
  obtain ⟨a,_⟩ := Cursor.retire (j:=mid) entry here cmpStep rfl rfl rfl
  obtain ⟨b,done⟩ := Cursor.retire (j:=choice) entry uc step rfl rfl rfl
  rw [cmp] at a
  rw [branch] at b
  change Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] u at a
  change Replay initial.pc (continuation initial) u [.caller ⟨sitePC initial.pc mid,none,none⟩] t at b
  rw [here.pc] at a
  exact ⟨a.append b,done⟩

theorem Cursor.adr {initial s : State} {i j : Site} (entry : Entry initial) (here : Cursor initial i s)
    (dst : BitVec 5) (delta : Address)
    (code : instructions[i.val]! = .adr false (.gpr dst) delta)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let t := writeAt s dst (sitePC initial.pc i+delta) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [marked initial i] t ∧ Cursor initial j t := by
  let t := writeAt s dst (sitePC initial.pc i+delta) (sitePC initial.pc j)
  have step : (program initial.pc).evalInst instructions[i.val]! s = t := by
    rw [code]
    change writeAt s dst (s.pc+delta) (s.pc+4#64) = _
    rw [here.pc,site_edge _ _ _ 4#64 edge]
  have result := Cursor.retire (j:=j) entry here step rfl rfl rfl
  rw [code] at result
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] t ∧ Cursor initial j t) at result
  rwa [here.pc] at result

end Discv5.SetEndpoint.ARM64
