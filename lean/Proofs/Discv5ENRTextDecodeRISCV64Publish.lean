import Proofs.Discv5ENRTextDecodeRISCV64Store
import Proofs.Discv5ENRTextDecodeRISCV64Arithmetic

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite writeRAM)

def metadataOffset (s : Machine) (base : Address) :=
  linear s .x5 24 (base+308#64)

def metadataOffsetWritten (p : Placement) (s : Machine) (base output : Address) :=
  let stage := put (metadataOffset s base) .nextPC (base+312#64)
  put (writeRAM stage (p.physical (output+8#64)) 8 24) .PC (base+312#64)

def metadataStart (p : Placement) (s : Machine) (base output : Address) :=
  linear (metadataOffsetWritten p s base output) .x5 (output+24#64) (base+316#64)

def metadataCount (p : Placement) (s : Machine) (base output endPointer : Address) :=
  linear (metadataStart p s base output) .x5 (endPointer-(output+24#64)) (base+320#64)

def metadataCountWritten (p : Placement) (s : Machine) (base output endPointer : Address) :=
  let stage := put (metadataCount p s base output endPointer) .nextPC (base+324#64)
  put (writeRAM stage (p.physical (output+16#64)) 8 (endPointer-(output+24#64))) .PC (base+324#64)

def metadataPublished (p : Placement) (s : Machine) (base output endPointer : Address) :=
  linear (metadataCountWritten p s base output endPointer) .x10 0 (base+326#64)

structure PublishGrant (p : Placement) (s : Machine) (base output endPointer : Address) : Prop where
  start : Cursor p base 100 s
  outputReg : GPR.x18.get s = some output
  endReg : GPR.x20.get s = some endPointer
  storeOffset : ExecutionBoundary p (metadataOffset s base) base
  offsetAligned : (output+8#64).toNat % 8 = 0
  offsetWrite : OrdinaryWrite (put (metadataOffset s base) .nextPC (base+312#64))
    (output+8#64) (p.physical (output+8#64)) 8
  startAddress : ExecutionBoundary p (metadataOffsetWritten p s base output) base
  count : ExecutionBoundary p (metadataStart p s base output) base
  storeCount : ExecutionBoundary p (metadataCount p s base output endPointer) base
  countAligned : (output+16#64).toNat % 8 = 0
  countWrite : OrdinaryWrite (put (metadataCount p s base output endPointer) .nextPC (base+324#64))
    (output+16#64) (p.physical (output+16#64)) 8
  status : ExecutionBoundary p (metadataCountWritten p s base output endPointer) base

def metadataTrace (base output : Address) : List PublicAccess :=
  [pcEvent base 306,dataWriteEvent base 308 (output+8#64) 8] ++
  pcEvents base [312,316] ++ [dataWriteEvent base 320 (output+16#64) 8,pcEvent base 324]

theorem metadata_publish_observed {p : Placement} {s : Machine} {base output endPointer : Address}
    (h : PublishGrant p s base output endPointer) :
    ObservedSteps base s (metadataTrace base output) (metadataPublished p s base output endPointer) := by
  have p100 : sitePC base 100 + BitVec.ofNat 64 (siteAt 100).encoding.width = base+308#64 := by
    change base + 306#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have first : (retireWithin base).run s = .ok true (metadataOffset s base) := by
    have step := addi_at 100 .x0 .x5 24 0 h.start rfl rfl
    dsimp only at step
    rw [p100] at step
    exact step
  let a := metadataOffset s base
  have aPC : a.regs.get? .PC = some (sitePC base 101) := read_put _ _ _
  have val : GPR.x5.get a = some (24#64) := linear_get_same _ _ _ _ (by decide)
  have aOut : GPR.x18.get a = some output :=
    (linear_get_other _ _ _ _ _ (by decide)).trans h.outputReg
  have p101 : sitePC base 101 + BitVec.ofNat 64 (siteAt 101).encoding.width = base+312#64 := by
    change base + 308#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have second : (retireWithin base).run a = .ok true (metadataOffsetWritten p s base output) := by
    have step := store_word_at 101 .x5 .x18 8 ⟨h.storeOffset,aPC⟩ rfl val aOut rfl h.offsetAligned (by
      dsimp only
      rw [p101]
      exact h.offsetWrite)
    dsimp only at step
    rw [p101] at step
    exact step
  let b := metadataOffsetWritten p s base output
  have bPC : b.regs.get? .PC = some (sitePC base 102) := read_put _ _ _
  have bOut : GPR.x18.get b = some output := by
    rw [show b = put (writeRAM (put a .nextPC (base+312#64)) (p.physical (output+8#64)) 8 24) .PC (base+312#64) from rfl,
      GPR.get_pc,show GPR.x18.get (writeRAM (put a .nextPC (base+312#64)) (p.physical (output+8#64)) 8 24) =
        GPR.x18.get (put a .nextPC (base+312#64)) from rfl,GPR.get_next]
    exact aOut
  have p102 : sitePC base 102 + BitVec.ofNat 64 (siteAt 102).encoding.width = base+316#64 := by
    change base + 312#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have third : (retireWithin base).run b = .ok true (metadataStart p s base output) := by
    have step := addi_at 102 .x18 .x5 24 output ⟨h.startAddress,bPC⟩ rfl bOut
    dsimp only at step
    rw [p102] at step
    exact step
  let c := metadataStart p s base output
  have cPC : c.regs.get? .PC = some (sitePC base 103) := read_put _ _ _
  have start : GPR.x5.get c = some (output+24#64) := linear_get_same _ _ _ _ (by decide)
  have aEnd : GPR.x20.get a = some endPointer :=
    (linear_get_other _ _ _ _ _ (by decide)).trans h.endReg
  have bEnd : GPR.x20.get b = some endPointer := by
    rw [show b = put (writeRAM (put a .nextPC (base+312#64)) (p.physical (output+8#64)) 8 24) .PC (base+312#64) from rfl,
      GPR.get_pc,show GPR.x20.get (writeRAM (put a .nextPC (base+312#64)) (p.physical (output+8#64)) 8 24) =
        GPR.x20.get (put a .nextPC (base+312#64)) from rfl,GPR.get_next]
    exact aEnd
  have finalPointer : GPR.x20.get c = some endPointer :=
    (linear_get_other _ _ _ _ _ (by decide)).trans bEnd
  have p103 : sitePC base 103 + BitVec.ofNat 64 (siteAt 103).encoding.width = base+320#64 := by
    change base + 316#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fourth : (retireWithin base).run c = .ok true (metadataCount p s base output endPointer) := by
    have step := binary_at 103 .subtract .x20 .x5 .x5 endPointer (output+24#64) ⟨h.count,cPC⟩ rfl finalPointer start
    dsimp only at step
    rw [p103] at step
    exact step
  let d := metadataCount p s base output endPointer
  have dPC : d.regs.get? .PC = some (sitePC base 104) := read_put _ _ _
  have count : GPR.x5.get d = some (endPointer-(output+24#64)) := linear_get_same _ _ _ _ (by decide)
  have dOut : GPR.x18.get d = some output :=
    (linear_get_other _ _ _ _ _ (by decide)).trans ((linear_get_other _ _ _ _ _ (by decide)).trans bOut)
  have p104 : sitePC base 104 + BitVec.ofNat 64 (siteAt 104).encoding.width = base+324#64 := by
    change base + 320#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fifth : (retireWithin base).run d = .ok true (metadataCountWritten p s base output endPointer) := by
    have step := store_word_at 104 .x5 .x18 16 ⟨h.storeCount,dPC⟩ rfl count dOut rfl h.countAligned (by
      dsimp only
      rw [p104]
      exact h.countWrite)
    dsimp only at step
    rw [p104] at step
    exact step
  let e := metadataCountWritten p s base output endPointer
  have ePC : e.regs.get? .PC = some (sitePC base 105) := read_put _ _ _
  have p105 : sitePC base 105 + BitVec.ofNat 64 (siteAt 105).encoding.width = base+326#64 := by
    change base + 324#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have sixth : (retireWithin base).run e = .ok true (metadataPublished p s base output endPointer) := by
    have step := addi_at 105 .x0 .x10 0 0 ⟨h.status,ePC⟩ rfl rfl
    dsimp only at step
    rw [p105] at step
    exact step
  have t1 := one_plain 100 h.start.ordinary h.start.pc first rfl
  have t2 := one_observed 101 h.storeOffset aPC second
  have storedOffset := scalar_write_event (s:=a) (base:=base) (i:=101) (dst:=.x18) (src:=GPR.x5.index)
    (imm:=8#12) (width:=8) rfl aOut
  rw [storedOffset] at t2
  have t3 := one_plain 102 h.startAddress bPC third rfl
  have t4 := one_plain 103 h.count cPC fourth rfl
  have t5 := one_observed 104 h.storeCount dPC fifth
  have storedCount := scalar_write_event (s:=d) (base:=base) (i:=104) (dst:=.x18) (src:=GPR.x5.index)
    (imm:=16#12) (width:=8) rfl dOut
  rw [storedCount] at t5
  have t6 := one_plain 105 h.status ePC sixth rfl
  exact t1.append (t2.append (t3.append (t4.append (t5.append t6))))

theorem metadata_publish {p : Placement} {s : Machine} {base output endPointer : Address}
    (h : PublishGrant p s base output endPointer) :
    RunsFor base 6 s (metadataPublished p s base output endPointer) :=
  (metadata_publish_observed h).monitored

end Discv5.ENRTextDecode.RISCV64
