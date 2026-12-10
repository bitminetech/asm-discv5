import Proofs.Discv5SetEndpointARM64Prologue

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (add_imm)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 7500
set_option maxHeartbeats 1500000

theorem Cursor.add {initial s : State} {i j : Site} (entry : Entry initial) (here : Cursor initial i s)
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

def ipInstruction (v6 : Bool) (n : Nat) : Site :=
  ⟨(if v6 then 25 else 13)+min n 5,by cases v6 <;> simp <;> omega⟩

def ipLength (v6 : Bool) : BitVec 16 := if v6 then 16 else 4
def ipKeyLength (v6 : Bool) : BitVec 16 := if v6 then 3 else 2
def ipDelta (v6 : Bool) : Address := if v6 then -3596#64 else -3556#64

def ipCallState (initial s : State) (v6 : Bool) : State :=
  let atSite := fun n => sitePC initial.pc (ipInstruction v6 n)
  let a := writeAt s 0 (s.readReg64 (.gpr 19)) (atSite 1)
  let b := writeAt a 1 (atSite 1+ipDelta v6) (atSite 2)
  let c := writeAt b 2 ((ipKeyLength v6).zeroExtend 64) (atSite 3)
  let d := writeAt c 3 (s.readReg64 (.gpr 20)+16#64) (atSite 4)
  writeAt d 4 ((ipLength v6).zeroExtend 64) (atSite 5)

theorem ip_arguments {initial s : State} (entry : Entry initial) (v6 : Bool)
    (here : Cursor initial (ipInstruction v6 0) s) :
    Replay initial.pc (continuation initial) s
      ((List.range 5).map fun n => marked initial (ipInstruction v6 n))
      (ipCallState initial s v6) ∧ Cursor initial (ipInstruction v6 5) (ipCallState initial s v6) := by
  let atSite := ipInstruction v6
  have edge₀ : BitVec.ofNat 64 (4*(atSite 0).val)+4#64 = BitVec.ofNat 64 (4*(atSite 1).val) :=
    by cases v6 <;> decide
  have edge₁ : BitVec.ofNat 64 (4*(atSite 1).val)+4#64 = BitVec.ofNat 64 (4*(atSite 2).val) :=
    by cases v6 <;> decide
  have edge₂ : BitVec.ofNat 64 (4*(atSite 2).val)+4#64 = BitVec.ofNat 64 (4*(atSite 3).val) :=
    by cases v6 <;> decide
  have edge₃ : BitVec.ofNat 64 (4*(atSite 3).val)+4#64 = BitVec.ofNat 64 (4*(atSite 4).val) :=
    by cases v6 <;> decide
  have edge₄ : BitVec.ofNat 64 (4*(atSite 4).val)+4#64 = BitVec.ofNat 64 (4*(atSite 5).val) :=
    by cases v6 <;> decide
  obtain ⟨a,ca⟩ := here.move (j:=atSite 1) entry 0 19 (by decide) (by cases v6 <;> rfl) edge₀
  obtain ⟨b,cb⟩ := ca.adr (j:=atSite 2) entry 1 (ipDelta v6) (by cases v6 <;> rfl) edge₁
  obtain ⟨c,cc⟩ := cb.literal (j:=atSite 3) entry 2 (ipKeyLength v6) (by decide) (by cases v6 <;> rfl) edge₂
  obtain ⟨d,cd⟩ := cc.add (j:=atSite 4) entry 3 (.gpr 20) 16 (by cases v6 <;> rfl) edge₃
  obtain ⟨e,ce⟩ := cd.literal (j:=atSite 5) entry 4 (ipLength v6) (by decide) (by cases v6 <;> rfl) edge₄
  have address : (writeAt (writeAt (writeAt s 0 (s.readReg64 (.gpr 19)) (sitePC initial.pc (atSite 1))) 1
      (sitePC initial.pc (atSite 1)+ipDelta v6) (sitePC initial.pc (atSite 2))) 2
      ((ipKeyLength v6).zeroExtend 64) (sitePC initial.pc (atSite 3))).readReg64 (.gpr 20) =
        s.readReg64 (.gpr 20) := by
    repeat rw [write_other _ _ _ _ _ (by decide)]
  rw [address] at d cd e ce
  exact ⟨a.append (b.append (c.append (d.append e))),ce⟩

def linked (initial s : State) (i : Site) (target : Address) : State :=
  (s.writeReg64 .lr (sitePC initial.pc i+4#64)).setPC target

theorem Cursor.link {initial s : State} {i : Site} (entry : Entry initial) (here : Cursor initial i s)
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

end Discv5.SetEndpoint.ARM64
