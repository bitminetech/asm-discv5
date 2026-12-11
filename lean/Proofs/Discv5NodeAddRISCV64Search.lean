import Proofs.Discv5NodeAddRISCV64Prelude

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (mappedBytes_congr_at)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem endpoint_after_nested_stack {p : Placement} {s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (stackBase : (Discv5.NodeFind.RISCV64.stack t).base = (stack s).base)
    (outside : ∀ physical, ¬Discv5.NodeFind.RISCV64.OwnedPhysical p t physical →
      u.mem[physical.toNat]? = t.mem[physical.toNat]?) :
    readEndpoint (view p u) (endpointBuffer s).base = readEndpoint (view p t) (endpointBuffer s).base := by
  have preserve (a : Address) (within : (endpointBuffer s).Contains a) :
      (view p u).byteAt a = (view p t).byteAt a := by
    apply congrArg (fun v : Option (BitVec 8) => v.getD 0)
    apply outside
    rintro ⟨v,inside,alias⟩
    have distinct : v ≠ a := by
      intro same
      subst v
      have hi := inside.2
      change a.toNat < (Discv5.NodeFind.RISCV64.stack t).base.toNat + 112 at hi
      rw [stackBase,stack_nat entry] at hi
      have lo := within.1
      change ((localStack s).base + 112#64).toNat ≤ a.toNat at lo
      have valid := local_stack_valid entry
      change (localStack s).base.toNat + 144 ≤ 2^64 at valid
      have exactAddr : ((localStack s).base + 112#64).toNat = (localStack s).base.toNat + 112 := by
        rw [BitVec.toNat_add]
        change ((localStack s).base.toNat + 112) % 2^64 = _
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [exactAddr,local_stack_nat entry] at lo
      have bound := entry.stackBelow
      omega
    have root : (stack s).Contains v := by
      change (Discv5.NodeFind.RISCV64.stack t).base.toNat ≤ v.toNat ∧
        v.toNat < (Discv5.NodeFind.RISCV64.stack t).base.toNat + 112 at inside
      change (stack s).base.toNat ≤ v.toNat ∧ v.toNat < (stack s).base.toNat + 256
      rw [stackBase] at inside
      omega
    exact entry.platform.backingSeparate v a distinct
      ⟨stack s,by simp [writeRegions],root⟩
      (.inl ⟨stack s,by simp [readRegions],(endpoint_buffer_geometry entry).2.2 a within⟩) alias.symm
  have words (i : Nat) (fit : i + 8 ≤ 32) :
      mappedBytes (view p u) ((endpointBuffer s).base + BitVec.ofNat 64 i) 8 =
        mappedBytes (view p t) ((endpointBuffer s).base + BitVec.ofNat 64 i) 8 := by
    apply mappedBytes_congr_at
    intro j width
    apply preserve
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in_region (endpoint_buffer_geometry entry).1 (show i + j < 32 by omega)
  unfold readEndpoint
  rw [show mappedBytes (view p u) (endpointBuffer s).base 8 = mappedBytes (view p t) (endpointBuffer s).base 8 from by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] using words 0 (by decide),
    words 8 (by decide), words 16 (by decide), words 24 (by decide)]

theorem search_checked_exact {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (pc : t.regs.get? .PC = some (base + 72#64)) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 133524 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (resumePC base 76) ∧
      u.regs.get? .x10 = some (((selectedSlot p s enr).map (slotAddress (tableView p s))).getD 0) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ events, Discv5.NodeFind.RISCV64.Entry p (findEntered s t base) (childPC base .find) ∧
        Discv5.NodeFind.RISCV64.Completed (childPC base .find) (findEntered s t base) u events ∧
        FindLoans p s (findEntered s t base) ∧ StackFrame p s (findEntered s t base) ∧
        trace = findPrepareTrace base ++ events.map findAccess := by
  let child := findEntered s t base
  have present : SavedPresence child := ready.present.beforeFind base
  obtain ⟨u,trace,ran,length,frame,ret,sp,regs,found,outside,_,cert,events,childEntry,done,exactTrace⟩ :=
    find_run entry ready.frame pc ready.context ready.enr ready.stack present
  have loans := find_loans entry ready.frame ready.stack
  have mem : child.mem = t.mem := by
    obtain ⟨_,_,_,_,same⟩ := find_prepared entry ready.frame pc ready.context ready.enr ready.stack
    exact same
  have beforeChild : StackFrame p s child := fun a denied => by rw [mem]; exact ready.stackOnly a denied
  rw [find_reference entry beforeChild loans] at found
  have outside' (a : Address) (denied : ¬Discv5.NodeFind.RISCV64.OwnedPhysical p child a) :
      u.mem[a.toNat]? = child.mem[a.toNat]? := (outside a denied).trans (by rw [mem])
  have childSaved : SavedImage p s child := by
    intro i fit
    have maps : view p child = view p t := by unfold view; rw [mem]
    rw [maps]
    exact ready.saved i fit
  have initialized : SavedPresence u := fun i fit => by rw [regs i fit]; exact present i fit
  have rootOutside : StackFrame p s u := by
    intro physical denied
    apply (outside physical ?_).trans (ready.stackOnly physical denied)
    rintro ⟨addr, childStack, same⟩
    exact denied ⟨addr,find_stack_in loans childStack,same.symm⟩
  refine ⟨u,trace,ran,length,?_,ret,found,cert,events,childEntry,done,loans,beforeChild,exactTrace⟩
  refine ⟨frame,rootOutside,saved_after_nested_stack entry loans.stack childSaved outside',initialized,sp,?_,?_,?_,?_⟩
  · exact (regs 2 (by decide)).trans ((find_keeps .x9 (by simp)).trans ready.enr)
  · exact (regs 3 (by decide)).trans ((find_keeps .x18 (by simp)).trans ready.record)
  · exact (regs 11 (by decide)).trans ((find_keeps .x26 (by simp)).trans ready.context)
  · rw [endpoint_after_nested_stack entry loans.stack outside']
    have maps : view p child = view p t := by unfold view; rw [mem]
    rw [maps]
    exact ready.endpoint

theorem search_checked {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (pc : t.regs.get? .PC = some (base + 72#64)) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 133524 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (resumePC base 76) ∧
      u.regs.get? .x10 = some (((selectedSlot p s enr).map (slotAddress (tableView p s))).getD 0) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) := by
  obtain ⟨u, trace, run, length, post, next, result, cert, _⟩ := search_checked_exact entry ready pc
  exact ⟨u, trace, run, length, post, next, result, cert⟩

end Discv5.NodeAdd.RISCV64
