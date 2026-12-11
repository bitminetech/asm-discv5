import Proofs.Discv5NodeAddRISCV64Search
import Proofs.Discv5NodeAddRISCV64PublicReference
import Equal.Discv5NodeFindRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

private theorem find_marker {p : Placement} {s u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (loan : FindLoans p s u) (stackOnly : StackFrame p s u) {i : Nat} (inside : i < 442) :
    (Discv5.NodeFind.RISCV64.slotData p u i).marker = ((tableView p s).slots i).marker := by
  have table : Discv5.NodeFind.RISCV64.table p u = tableBase p s := congrArg Region.base loan.table
  change (view p u).byteAt
    (Discv5.NodeFind.RISCV64.slotAddress (Discv5.NodeFind.RISCV64.table p u) i + 104#64) =
    (view p s).byteAt (slotAddress (tableView p s) i + 104#64)
  rw [table,find_slot_address]
  exact stackOnly.slotByte entry inside (j := 104) (by decide)

theorem find_public {p q : Placement} {a b u v : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right)
    (same : PublicEq p q a b left right) (loanA : FindLoans p a u) (loanB : FindLoans q b v)
    (frameA : StackFrame p a u) (frameB : StackFrame q b v)
    (spA : u.regs.get? .x2 = some (localStack a).base)
    (spB : v.regs.get? .x2 = some (localStack b).base)
    (linkA : u.regs.get? .x1 = some (resumePC base 76))
    (linkB : v.regs.get? .x1 = some (resumePC base 76))
    (childA : Discv5.NodeFind.RISCV64.Entry p u (childPC base .find))
    (childB : Discv5.NodeFind.RISCV64.Entry q v (childPC base .find))
    {ta tb : Machine} {ea eb : List Discv5.NodeFind.RISCV64.Access}
    (runA : Discv5.NodeFind.RISCV64.Completed (childPC base .find) u ta ea)
    (runB : Discv5.NodeFind.RISCV64.Completed (childPC base .find) v tb eb) : ea = eb := by
  have pub : Discv5.NodeFind.RISCV64.PublicEq p q u v := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (u.regs.get? .x2).getD 0 = (v.regs.get? .x2).getD 0
      rw [spA,spB]
      change stackPointer a - 144#64 = stackPointer b - 144#64
      rw [same.sp]
    · change (u.regs.get? .x1).getD 0 = (v.regs.get? .x1).getD 0
      rw [linkA,linkB]
    · rw [loanA.context,loanB.context,same.scratch]
    · rw [loanA.needle,loanB.needle,same.enrAddress]
    · change (Discv5.NodeFind.RISCV64.tableLoan p u).base =
        (Discv5.NodeFind.RISCV64.tableLoan q v).base
      rw [loanA.table,loanB.table]
      exact same.tableAddress
    · intro i inside
      rw [find_marker entryA loanA frameA inside,find_marker entryB loanB frameB inside,(same.slots i inside).marker]
    · rw [find_index entryA frameA loanA,find_index entryB frameB loanB]
      exact public_find_agrees same
  exact (RISCV64.discv5_node_find.equal.publicTrace p q u v ta tb (childPC base .find)
    ea eb childA childB pub runA runB).1

theorem search_phase_public {p q : Placement} {a b u v ta tb : Machine} {base : Address}
    {left right : EthLib.Networking.Enr.Enr} {ea eb : List Discv5.NodeFind.RISCV64.Access}
    (entryA : Entry p a base left) (entryB : Entry q b base right)
    (same : PublicEq p q a b left right) (readyA : PreparedState p a u) (readyB : PreparedState q b v)
    (pcA : u.regs.get? .PC = some (base + 72#64)) (pcB : v.regs.get? .PC = some (base + 72#64))
    (loanA : FindLoans p a (findEntered a u base)) (loanB : FindLoans q b (findEntered b v base))
    (frameA : StackFrame p a (findEntered a u base)) (frameB : StackFrame q b (findEntered b v base))
    (childA : Discv5.NodeFind.RISCV64.Entry p (findEntered a u base) (childPC base .find))
    (childB : Discv5.NodeFind.RISCV64.Entry q (findEntered b v base) (childPC base .find))
    (runA : Discv5.NodeFind.RISCV64.Completed (childPC base .find) (findEntered a u base) ta ea)
    (runB : Discv5.NodeFind.RISCV64.Completed (childPC base .find) (findEntered b v base) tb eb) :
    findPrepareTrace base ++ ea.map findAccess = findPrepareTrace base ++ eb.map findAccess := by
  obtain ⟨_, _, _, linkA, _⟩ := find_prepared entryA readyA.frame pcA readyA.context readyA.enr readyA.stack
  obtain ⟨_, _, _, linkB, _⟩ := find_prepared entryB readyB.frame pcB readyB.context readyB.enr readyB.stack
  rw [find_public entryA entryB same loanA loanB frameA frameB
    (find_registers (base := base) readyA.stack).1 (find_registers (base := base) readyB.stack).1
    linkA linkB childA childB runA runB]

end Discv5.NodeAdd.RISCV64
