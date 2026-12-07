import Proofs.Discv5ENRTextDecodeRISCV64PublicTrace
import Proofs.Discv5ENRTextDecodeRISCV64TraceSteps

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stack stackPointer slotAddress saveIndex)

def spillEvent (base sp : Address) (i : Nat) : PublicAccess :=
  dataWriteEvent base (2 + 2 * i) (sp-112#64 + BitVec.ofNat 64 (8 * i)) 8

theorem spills_observed {p : Placement} {s : Machine} {base : Address}
    (grant : PrologueGrant p s base) (n : Nat) (fit : n ≤ 13) :
    ObservedSteps base s ([pcEvent base 0] ++ (List.range n).map (spillEvent base (stackPointer s)))
      (spilled p s base n) := by
  induction n with
  | zero =>
    have pc : s.regs.get? .PC = some (sitePC base 0) := by
      change s.regs.get? .PC = some (base+0#64)
      rw [BitVec.add_zero]
      exact grant.atPC
    have step := allocate_stack grant.initial grant.atPC grant.stackReg
    have seen := one_observed 0 grant.initial pc step
    exact seen
  | succ n ih =>
    let before := spilled p s base n
    have small : n < 13 := by omega
    let site : Fin 121 := ⟨n+1,by omega⟩
    obtain ⟨offset,_,opcode⟩ := spill_opcode n small site rfl
    let place : Discv5.Bucket.RISCV64.Placement :=
      ⟨p.physical,p.executable,p.readable,p.writable,p.ordinary⟩
    have pc : before.regs.get? .PC = some (sitePC base site) := by
      have read := Discv5.Bucket.RISCV64.push_pc place s base n
      unfold sitePC
      rw [offset]
      exact read
    have sp : GPR.x2.get before = some (stack s).base :=
      Discv5.Bucket.RISCV64.push_sp place s base n
    have step := (prologue_prefix grant n (by omega)).step_at_end
      (prologue_prefix grant (n+1) fit)
    have event := scalar_write_event (base:=base) (s:=before) (i:=site) (dst:=.x2) opcode sp
    have immediate : (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
      have finite : ∀ i : Fin 13, (BitVec.ofNat 12 (8 * i.val)).signExtend 64 = BitVec.ofNat 64 (8 * i.val) := by
        decide +kernel
      exact finite ⟨n,small⟩
    rw [offset,immediate] at event
    have seen := one_observed site (grant.executableSlots n small) pc step
    rw [event] at seen
    have one : ObservedSteps base before [spillEvent base (stackPointer s) n] (spilled p s base (n+1)) := seen
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,← List.append_assoc]
    exact (ih (by omega)).append one

theorem prologue_observed {p : Placement} {s : Machine} {pub : PublicInputs}
    (grant : PrologueGrant p s pub.base) (sp : pub.sp = stackPointer s) :
    ObservedSteps pub.base s (spillsTrace pub) (spilled p s pub.base 13) := by
  unfold spillsTrace
  rw [sp]
  exact spills_observed grant 13 (by decide)

def restoreEvent (base sp : Address) (i : Nat) : PublicAccess :=
  dataReadEvent base (326 + 2 * i) (sp-112#64 + BitVec.ofNat 64 (8 * i)) 8

theorem restores_observed {p : Placement} {s start : Machine} {base : Address}
    (grant : EpilogueGrant p s start base) (n : Nat) (fit : n ≤ 13) :
    ObservedSteps base start ((List.range n).map (restoreEvent base (stackPointer s))) (restored s start base n) := by
  induction n with
  | zero => exact .done start
  | succ n ih =>
    let before := restored s start base n
    let i : Fin 121 := ⟨106+n,by omega⟩
    have small : n < 13 := by omega
    obtain ⟨off,_,opcode⟩ := restore_opcode n small i rfl
    have pc : before.regs.get? .PC = some (sitePC base i) := by
      unfold sitePC
      rw [off]
      cases n with
      | zero => exact grant.pc
      | succ n => exact read_put _ _ _
    have sp : GPR.x2.get before = some (stack s).base :=
      (restored_keeps n .x2 (.inl rfl)).trans grant.stackReg
    have raw := (epilogue_prefix grant n (by omega)).step_at_end (epilogue_prefix grant (n+1) fit)
    have seen := one_observed i (grant.fetchSlot n small) pc raw
    have read := scalar_read_event (base:=base) (s:=before) (i:=i) (src:=.x2) opcode sp
    have immediate : (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
      have finite : ∀ i : Fin 13, (BitVec.ofNat 12 (8 * i.val)).signExtend 64 = BitVec.ofNat 64 (8 * i.val) := by
        decide +kernel
      exact finite ⟨n,small⟩
    rw [off,immediate] at read
    rw [read] at seen
    have one : ObservedSteps base before [restoreEvent base (stackPointer s) n] (restored s start base (n+1)) := seen
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil]
    exact (ih (by omega)).append one

theorem epilogue_observed {p : Placement} {s start : Machine} {link : Address} {pub : PublicInputs}
    (grant : ReturnGrant p s start pub.base link) (sp : pub.sp = stackPointer s) :
    ObservedSteps pub.base start (epilogueTrace pub) (returned s start pub.base link) := by
  let base := pub.base
  let restoredAll := restored s start base 13
  let ready := released s start base
  have init := restores_observed grant.restore 13 (by decide)
  have ao : restoredAll.regs.get? .PC = some (base+352#64) := restored_pc_last
  have spReg : restoredAll.regs.get? .x2 = some (stackPointer s-112#64) :=
    (restored_keeps 13 .x2 (.inl rfl)).trans grant.restore.stackReg
  have release : (retireWithin base).run restoredAll = .ok true ready :=
    release_stack grant.restore.release ao spReg
  have releaseSeen : ObservedSteps base restoredAll [pcEvent base 352] ready :=
    one_observed 119 grant.restore.release ao release
  have preReturn := RunsFor.snoc (epilogue_restore grant.restore) release
  have ret := (call_epilogue grant).1
  have last := preReturn.step_at_end ret
  have readyPC : ready.regs.get? .PC = some (base+354#64) := read_put _ _ _
  have retSeen : ObservedSteps base ready [pcEvent base 354] (returned s start base link) :=
    one_observed 120 grant.fetchReturn readyPC last
  unfold epilogueTrace
  rw [sp]
  exact init.append (releaseSeen.append retSeen)

end Discv5.ENRTextDecode.RISCV64
