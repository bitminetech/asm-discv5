import ImportedProofs.Discv5ChallengeNew.RISCV64.NativeOutput

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Random.RISCV64 (entered entry_registers outputRegion wrapperRegion shaAddress)
open Discv5.MessageDecrypt.RISCV64 (childView restoreRights)

variable {store : Discv5.StoreBE.RISCV64.Placement} {plan : Timeline layout ordinary}
  {start : Nat} {code : List instruction} {out : RegisterMachine} {t : CPU}

open Discv5.NodeFind (slotCount)

structure SamePublic (s t : CPU) : Prop where
  link : s.reg 1 = t.reg 1
  stack : s.reg 2 = t.reg 2
  scratch : s.reg 10 = t.reg 10
  dest : s.reg 11 = t.reg 11
  state : cpuRoot s = cpuRoot t
  occupancy : ∀ i < slotCount, (((cpuInput s).nodes i).marker != 0#8) =
    (((cpuInput t).nodes i).marker != 0#8)
  first : selected s = selected t

theorem SamePublic.cell_eq (same : SamePublic s t) (i : Nat) : cell s i = cell t i := by
  rw [cell, cell, same.dest]

theorem SamePublic.frame (same : SamePublic s t) :
    Discv5.ChallengeNew.RISCV64.frame s = Discv5.ChallengeNew.RISCV64.frame t := by
  unfold Discv5.ChallengeNew.RISCV64.frame
  rw [same.stack]

structure LookupInputs (linked : LinkedImage) (p : Placement) (s : CPU) (m : RegisterMachine) : Prop where
  stack : stackPointer m = frame s
  back : link m = resumePC linked 6
  ctx : Discv5.NodeFind.RISCV64.scratch m = s.reg 10
  needleAt : needle m = s.reg 10 + 176#64
  tableAt : table p m = cpuTable s
  markers : ∀ i < slotCount, (slotData p m i).marker = ((cpuInput s).nodes i).marker
  chosen : Discv5.NodeFind.reference (slotData p m) (request p m) = selected s

theorem lookup_inputs (entry : Entry layout ordinary p linked s initial)
    (state : VirtualState layout m current) (resources : StageResources linked s current)
    (args : FindArgs linked s current) : LookupInputs linked p s m := by
  have reg2 := state.regs.gprs 2
  have reg10 := state.regs.gprs 10
  have reg11 := state.regs.gprs 11
  have reg1 := state.regs.gprs 1
  change (m.regs.get? .x2).map id = some (current.reg 2#5) at reg2
  change (m.regs.get? .x10).map id = some (current.reg 10#5) at reg10
  change (m.regs.get? .x11).map id = some (current.reg 11#5) at reg11
  change (m.regs.get? .x1).map id = some (current.reg 1#5) at reg1
  simp only [Option.map_id, id_eq] at reg2 reg10 reg11 reg1
  rw [show current.reg 2#5 = frame s from args.sp] at reg2
  rw [show current.reg 10#5 = s.reg 10 from args.context] at reg10
  rw [show current.reg 11#5 = s.reg 10 + 176#64 from args.needle] at reg11
  rw [show current.reg 1#5 = resumePC linked 6 from args.returnPC] at reg1
  have sp : stackPointer m = frame s := by simp [stackPointer, reg2]
  have ptr : Discv5.NodeFind.RISCV64.scratch m = s.reg 10 := by simp [Discv5.NodeFind.RISCV64.scratch, reg10]
  have sender : needle m = s.reg 10 + 176#64 := by simp [needle, reg11]
  have back : link m = resumePC linked 6 := by simp [link, reg1]
  obtain ⟨base, bytes, markers, identifiers⟩ := find_search_inputs entry state resources ptr sender
  exact ⟨sp, back, ptr, sender, base, markers, search_congr_borrowed bytes markers identifiers 0 slotCount
    (Nat.le_refl _)⟩

theorem SamePublic.lookup {q : Placement} {n : RegisterMachine} (same : SamePublic s t)
    (left : LookupInputs linked p s m) (right : LookupInputs linked q t n) : PublicEq p q m n := by
  refine ⟨left.stack.trans (same.frame.trans right.stack.symm), left.back.trans right.back.symm,
    ?_, ?_, ?_, ?_, left.chosen.trans (same.first.trans right.chosen.symm)⟩
  · unfold Discv5.NodeFind.RISCV64.context
    rw [left.ctx, right.ctx, same.scratch]
  · rw [left.needleAt, right.needleAt, same.scratch]
  · rw [left.tableAt, right.tableAt, cpuTable, cpuTable, same.state]
  · intro i valid
    rw [left.markers i valid, right.markers i valid]
    exact same.occupancy i valid

theorem SamePublic.lookupReturn {a b : CPU} (same : SamePublic s t)
    (left : a.reg 10 = ((selected s).map (cpuNode s)).getD 0#64)
    (right : b.reg 10 = ((selected t).map (cpuNode t)).getD 0#64) :
    a.reg 10 = b.reg 10 := by
  rw [left, right, same.first]
  have nodes : cpuNode s = cpuNode t := by
    funext i
    unfold cpuNode cpuTable
    rw [same.state]
  rw [nodes]

theorem public_branch {a b : CPU} (pc : a.pc = b.pc) (result : a.reg 10 = b.reg 10) :
    lookupCode a = lookupCode b ∧ lookupAccess a = lookupAccess b := by
  simp only [lookupCode, lookupAccess, pc, result]
  have branch : (branchInstruction.step a).pc = (branchInstruction.step b).pc := by
    simp only [branchInstruction, Instruction.step, reg_zero, result]
    split <;> simp [CPU.advance, pc]
  rw [branch]
  simp

end Discv5.ChallengeNew.RISCV64
