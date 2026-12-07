import Proofs.Discv5ENRTextDecodeRISCV64Regs
import Proofs.Discv5ENRTextDecodeRISCV64Stack

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (add_immediate)

def sitePC (base : Address) (i : Fin 144) : Address := base + BitVec.ofNat 64 (siteAt i).offset

structure Cursor (p : Placement) (base : Address) (i : Fin 144) (s : Machine) : Prop where
  ordinary : ExecutionBoundary p s base
  pc : s.regs.get? .PC = some (sitePC base i)

theorem move_at {p : Placement} {s : Machine} {base : Address} (i : Fin 144) (src dst : GPR) (value : Address)
    (cursor : Cursor p base i s) (opcode : (siteAt i).scalar = .RTYPE (src.index,.Regidx 0,dst.index,.ADD))
    (read : src.get s = some value) :
    let next := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    (retireWithin base).run s = .ok true (put (dst.set (put s .nextPC next) value) .PC next) := by
  intro next
  let staged := put s .nextPC next
  have reads : src.get staged = some value := by unfold staged; rw [GPR.get_next]; exact read
  have effect : (executeScalar (siteAt i).scalar).run staged =
      .ok (.Retire_Success ()) (dst.set staged value) := by
    rw [opcode]
    exact move src.index dst.index _ (GPR.run_get staged src value reads) (GPR.run_set staged dst value)
  have target : (dst.set staged value).regs.get? .nextPC = some next :=
    (GPR.set_next staged dst value).trans (read_put _ _ _)
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc effect target

theorem addi_at {p : Placement} {s : Machine} {base : Address} (i : Fin 144) (src dst : GPR)
    (imm : BitVec 12) (value : Address) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .ITYPE (imm,src.index,dst.index,.ADDI))
    (read : src.get s = some value) :
    let next := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    (retireWithin base).run s = .ok true (put (dst.set (put s .nextPC next) (value + imm.signExtend 64)) .PC next) := by
  intro next
  let staged := put s .nextPC next
  have reads : src.get staged = some value := by unfold staged; rw [GPR.get_next]; exact read
  have effect : (executeScalar (siteAt i).scalar).run staged =
      .ok (.Retire_Success ()) (dst.set staged (value + imm.signExtend 64)) := by
    rw [opcode]
    exact add_immediate imm src.index dst.index value (GPR.run_get staged src value reads)
      (GPR.run_set staged dst (value + imm.signExtend 64))
  have target : (dst.set staged (value + imm.signExtend 64)).regs.get? .nextPC = some next :=
    (GPR.set_next staged dst _).trans (read_put _ _ _)
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc effect target

theorem word_load_at {p : Placement} {s : Machine} {base : Address} (i : Fin 144) (src dst : GPR)
    (imm : BitVec 12) (value : Address) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .LOAD (imm,src.index,dst.index,false,8))
    (read : let staged := put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)
      (vmem_read src.index (imm.signExtend 64) 8 (.Load .Data) false false false).run staged =
      .ok (.Ok value) staged) :
    let next := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    (retireWithin base).run s = .ok true (put (dst.set (put s .nextPC next) value) .PC next) := by
  intro next
  let staged := put s .nextPC next
  have effect : (executeScalar (siteAt i).scalar).run staged =
      .ok (.Retire_Success ()) (dst.set staged value) := by
    rw [opcode]
    exact execute_word_load imm src.index dst.index value read (GPR.run_set staged dst value)
  have target : (dst.set staged value).regs.get? .nextPC = some next :=
    (GPR.set_next staged dst _).trans (read_put _ _ _)
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc effect target

theorem branch_lower_at {p : Placement} {s : Machine} {base : Address} (i : Fin 144)
    (left right : GPR) (imm : BitVec 13) (a b : Address) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .BTYPE (imm,right.index,left.index,.BLTU))
    (givenLeft : left.get s = some a) (givenRight : right.get s = some b)
    (aligned : Sail.BitVec.access (sitePC base i + imm.signExtend 64) 0 = 0#1)
    (compressed : let staged := put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)
      (currentlyEnabled .Ext_Zca).run staged = .ok true staged) :
    let fall := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    let dest := sitePC base i + imm.signExtend 64
    let staged := put s .nextPC fall
    let next := if a.toNat < b.toNat then dest else fall
    (retireWithin base).run s = .ok true (put (if a.toNat < b.toNat then put staged .nextPC dest else staged) .PC next) := by
  intro fall dest staged next
  have readsLeft : left.get staged = some a := by unfold staged; rw [GPR.get_next]; exact givenLeft
  have readsRight : right.get staged = some b := by unfold staged; rw [GPR.get_next]; exact givenRight
  have pc : staged.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans cursor.pc
  have effect : (executeScalar (siteAt i).scalar).run staged =
      .ok (.Retire_Success ()) (if a.toNat < b.toNat then put staged .nextPC dest else staged) := by
    rw [opcode]
    exact branch_lower imm left.index right.index a b (sitePC base i)
      (GPR.run_get staged left a readsLeft) (GPR.run_get staged right b readsRight) pc aligned compressed
  have nextPC : (if a.toNat < b.toNat then put staged .nextPC dest else staged).regs.get? .nextPC = some next := by
    unfold next
    split <;> exact read_put _ _ _
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc effect nextPC

end Discv5.ENRTextDecode.RISCV64
