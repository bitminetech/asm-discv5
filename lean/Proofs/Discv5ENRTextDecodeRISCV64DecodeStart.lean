import Proofs.Discv5ENRTextDecodeRISCV64DecodeInput

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

def defaultDecodeStatus (s : Machine) (base : Address) :=
  linear s .x10 5 (base+204#64)

def initialOutput (s : Machine) (base output : Address) :=
  linear (defaultDecodeStatus s base) .x20 (output+24#64) (base+208#64)

def initialAccumulator (s : Machine) (base output : Address) :=
  linear (initialOutput s base output) .x21 0 (base+210#64)

def decodeStarted (s : Machine) (base output : Address) :=
  linear (initialAccumulator s base output) .x22 0 (base+212#64)

structure DecodeStartGrant (p : Placement) (s : Machine) (base output : Address) : Prop where
  start : Cursor p base 66 s
  outputReg : GPR.x18.get s = some output
  pointer : ExecutionBoundary p (defaultDecodeStatus s base) base
  accumulator : ExecutionBoundary p (initialOutput s base output) base
  held : ExecutionBoundary p (initialAccumulator s base output) base

theorem decode_start_observed {p : Placement} {s : Machine} {base output : Address}
    (h : DecodeStartGrant p s base output) :
    ObservedSteps base s (pcEvents base [202,204,208,210]) (decodeStarted s base output) := by
  have p66 : sitePC base 66 + BitVec.ofNat 64 (siteAt 66).encoding.width = base+204#64 := by
    change base + 202#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have first : (retireWithin base).run s = .ok true (defaultDecodeStatus s base) := by
    have step := addi_at 66 .x0 .x10 5 0 h.start rfl rfl
    dsimp only at step
    rw [p66] at step
    exact step
  let a := defaultDecodeStatus s base
  have aPC : a.regs.get? .PC = some (sitePC base 67) := read_put _ _ _
  have dest : GPR.x18.get a = some output := (linear_get_other _ _ _ _ _ (by decide)).trans h.outputReg
  have p67 : sitePC base 67 + BitVec.ofNat 64 (siteAt 67).encoding.width = base+208#64 := by
    change base + 204#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have second : (retireWithin base).run a = .ok true (initialOutput s base output) := by
    have step := addi_at 67 .x18 .x20 24 output ⟨h.pointer,aPC⟩ rfl dest
    dsimp only at step
    rw [p67] at step
    exact step
  let b := initialOutput s base output
  have bPC : b.regs.get? .PC = some (sitePC base 68) := read_put _ _ _
  have p68 : sitePC base 68 + BitVec.ofNat 64 (siteAt 68).encoding.width = base+210#64 := by
    change base + 208#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have third : (retireWithin base).run b = .ok true (initialAccumulator s base output) := by
    have step := addi_at 68 .x0 .x21 0 0 ⟨h.accumulator,bPC⟩ rfl rfl
    dsimp only at step
    rw [p68] at step
    exact step
  let c := initialAccumulator s base output
  have cPC : c.regs.get? .PC = some (sitePC base 69) := read_put _ _ _
  have p69 : sitePC base 69 + BitVec.ofNat 64 (siteAt 69).encoding.width = base+212#64 := by
    change base + 210#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fourth : (retireWithin base).run c = .ok true (decodeStarted s base output) := by
    have step := addi_at 69 .x0 .x22 0 0 ⟨h.held,cPC⟩ rfl rfl
    dsimp only at step
    rw [p69] at step
    exact step
  have aSeen := one_plain 66 h.start.ordinary h.start.pc first rfl
  have bSeen := one_plain 67 h.pointer aPC second rfl
  have cSeen := one_plain 68 h.accumulator bPC third rfl
  have dSeen := one_plain 69 h.held cPC fourth rfl
  exact aSeen.append (bSeen.append (cSeen.append dSeen))

theorem decode_start {p : Placement} {s : Machine} {base output : Address}
    (h : DecodeStartGrant p s base output) : RunsFor base 4 s (decodeStarted s base output) :=
  (decode_start_observed h).monitored

end Discv5.ENRTextDecode.RISCV64
