import Proofs.Discv5ENRTextDecodeRISCV64Enter

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

set_option linter.unusedSimpArgs false

inductive Guard where
  | equal | different | below | notBelow

def Guard.op : Guard → bop
  | .equal => .BEQ
  | .different => .BNE
  | .below => .BLTU
  | .notBelow => .BGEU

def Guard.test (g : Guard) (a b : Address) : Bool :=
  match g with
  | .equal => a == b
  | .different => a != b
  | .below => decide (a.toNat < b.toNat)
  | .notBelow => decide (b.toNat ≤ a.toNat)

theorem execute_branch {s : Machine} (g : Guard) (imm : BitVec 13) (left right : regidx) (a b pc : Address)
    (readLeft : (rX_bits left).run s = .ok a s) (readRight : (rX_bits right).run s = .ok b s)
    (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm right left g.op).run s =
      .ok (.Retire_Success ()) (if g.test a b then put s .nextPC (pc + imm.signExtend 64) else s) := by
  have branch := permit_jump s (pc + imm.signExtend 64) aligned compressed
  cases g <;>
    simp [Guard.op,Guard.test,execute_BTYPE,run_bind,run_pure,readLeft,readRight,
      run_read s .PC pc atPC,RETIRE_SUCCESS,zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,
      BitVec.ult,BitVec.ule,branch,show sign_extend (m:=64) imm = imm.signExtend 64 from rfl] <;>
    split <;> simp_all [run_bind,run_pure,RETIRE_SUCCESS,branch,run_read s .PC pc atPC]

theorem branch_at {p : Placement} {s : Machine} {base : Address} (i : Fin 121)
    (g : Guard) (left right : GPR) (imm : BitVec 13) (a b : Address) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .BTYPE (imm,right.index,left.index,g.op))
    (givenLeft : left.get s = some a) (givenRight : right.get s = some b)
    (aligned : Sail.BitVec.access (sitePC base i + imm.signExtend 64) 0 = 0#1)
    (compressed : let staged := put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)
      (currentlyEnabled .Ext_Zca).run staged = .ok true staged) :
    let fall := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    let dest := sitePC base i + imm.signExtend 64
    let staged := put s .nextPC fall
    let take := g.test a b
    let next := if take then dest else fall
    (retireWithin base).run s = .ok true (put (if take then put staged .nextPC dest else staged) .PC next) := by
  intro fall dest staged take next
  have readsLeft : left.get staged = some a := by unfold staged; rw [GPR.get_next]; exact givenLeft
  have readsRight : right.get staged = some b := by unfold staged; rw [GPR.get_next]; exact givenRight
  have pc : staged.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans cursor.pc
  have effect : (executeScalar (siteAt i).scalar).run staged =
      .ok (.Retire_Success ()) (if take then put staged .nextPC dest else staged) := by
    rw [opcode]
    exact execute_branch g imm left.index right.index a b (sitePC base i)
      (GPR.run_get staged left a readsLeft) (GPR.run_get staged right b readsRight) pc aligned compressed
  have nextPC : (if take then put staged .nextPC dest else staged).regs.get? .nextPC = some next := by
    unfold next
    split <;> exact read_put _ _ _
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc effect nextPC

theorem jump_at {p : Placement} {s : Machine} {base : Address} (i : Fin 121)
    (imm : BitVec 21) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .JAL (imm,.Regidx 0))
    (aligned : Sail.BitVec.access (sitePC base i + imm.signExtend 64) 0 = 0#1)
    (compressed : let staged := put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)
      (currentlyEnabled .Ext_Zca).run staged = .ok true staged) :
    let fall := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    let dest := sitePC base i + imm.signExtend 64
    let staged := put s .nextPC fall
    (retireWithin base).run s = .ok true (put (put staged .nextPC dest) .PC dest) := by
  intro fall dest staged
  have pc : staged.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans cursor.pc
  have stageNext : staged.regs.get? .nextPC = some fall := read_put _ _ _
  have move := permit_jump staged dest aligned compressed
  have zero : (wX_bits (.Regidx 0) fall).run (put staged .nextPC dest) =
      .ok () (put staged .nextPC dest) := rfl
  have effect : (executeScalar (siteAt i).scalar).run staged =
      .ok (.Retire_Success ()) (put staged .nextPC dest) := by
    rw [opcode]
    change (execute_JAL imm (.Regidx 0)).run staged = _
    simp only [execute_JAL,get_next_pc,run_bind,run_pure,run_read staged .nextPC fall stageNext,
      run_read staged .PC (sitePC base i) pc,
      show sign_extend (m:=64) imm = imm.signExtend 64 from rfl]
    erw [move]
    dsimp only
    rw [run_bind,zero]
    rfl
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc effect (read_put _ _ _)

end Discv5.ENRTextDecode.RISCV64
