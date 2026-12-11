import Proofs.Discv5NodeAddRISCV64FindCheckedReplay
import Proofs.Discv5NodeAddRISCV64FindEntry
import Equal.Discv5NodeFindRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement savedGpr)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private theorem replay_grant {p : Placement} {s t u : Machine} {base : Address}
    {trace : List Discv5.Bucket.RISCV64.Access} (run : SafeReplay p s base t trace u)
    {event : Discv5.Bucket.RISCV64.Access} (listed : event ∈ trace) :
    EventGranted p s base event := by
  induction run with
  | done => simp at listed
  | next _ granted _ _ _ ih =>
    rcases List.mem_cons.mp listed with rfl | later
    · exact granted
    · exact ih later

theorem find_grant {p : Placement} {s u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : FindLoans p s u)
    {event : Discv5.NodeFind.RISCV64.Access}
    (granted : Discv5.NodeFind.RISCV64.Granted p u (childPC base .find) event) :
    EventGranted p s base (findAccess event) := by
  refine ⟨?_,?_,?_⟩
  · intro a w fetched i inside
    have inside := (granted.1 (a,w) fetched).2 i inside
    exact ⟨find_code_in inside.1, inside.2⟩
  · intro a w read i inside
    obtain ⟨own,permitted⟩ := granted.2.1 a w read i inside
    exact ⟨own.elim (find_data_read entry loans)
      (fun stackOwn => ⟨stack s, by simp [readRegions], find_stack_in loans stackOwn⟩),permitted⟩
  · intro a w write i inside
    obtain ⟨own,permitted,_⟩ := granted.2.2 a w write i inside
    exact ⟨⟨stack s, by simp [writeRegions], find_stack_in loans own⟩,permitted⟩

theorem find_run {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (base + 72#64))
    (scratch : t.regs.get? .x26 = some (scratchBase s)) (record : t.regs.get? .x9 = some (enrBase s))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (saved : ∀ i < 13, ∃ v, savedGpr (findEntered s t base) i = some v) :
    let u := findEntered s t base
    ∃ (finish : Machine) (trace : List Discv5.Bucket.RISCV64.Access),
      Replay base (continuation s) t trace finish ∧ trace.length ≤ 133524 ∧ Frame p s finish ∧
      finish.regs.get? .PC = some (resumePC base 76) ∧ finish.regs.get? .x2 = some (localStack s).base ∧
      (∀ i < 13, savedGpr finish i = savedGpr u i) ∧
      finish.regs.get? .x10 = some (Discv5.NodeFind.RISCV64.resultAddress p u) ∧
      (∀ physical, ¬Discv5.NodeFind.RISCV64.OwnedPhysical p u physical →
        finish.mem[physical.toNat]? = t.mem[physical.toNat]?) ∧
      (∀ event ∈ trace, EventGranted p s base event) ∧
      (SafeReplay p s base t trace finish ∧ PeerReplay p s base t trace finish) ∧
      ∃ events, Discv5.NodeFind.RISCV64.Entry p u (childPC base .find) ∧
        Discv5.NodeFind.RISCV64.Completed (childPC base .find) u finish events ∧
        trace = findPrepareTrace base ++ events.map findAccess := by
  let u := findEntered s t base
  obtain ⟨⟨_, prep,preLength,prepTrace⟩, stable, callee, ra, memory⟩ := find_prepared entry frame pc scratch record sp
  obtain ⟨stackReg, argument, needle⟩ := find_registers (base := base) sp
  have loans := find_loans entry frame sp
  have ready := find_entry entry stable loans callee ra stackReg argument needle saved
  have verified := RISCV64.discv5_node_find.equal
  obtain ⟨finish, trace, done, bound, _, _⟩ := verified.termination p u (childPC base .find) ready
  have abi := verified.abi p u finish (childPC base .find) trace ready done
  have result := verified.reference p u finish (childPC base .find) trace ready done
  obtain ⟨granted,outside⟩ := verified.memorySafety p u finish (childPC base .find) trace ready done
  have eqRA : Discv5.LogDistance.RISCV64.link u = resumePC base 76 := by
    change ((findEntered s t base).regs.get? .x1).getD 0 = _
    rw [ra]; rfl
  have child := done.1
  rw [eqRA] at child
  have ret := done.2
  rw [eqRA] at ret
  have outsideParent (physical : Address) (denied : ¬OwnsPhysical p s physical) :
      ¬Discv5.NodeFind.RISCV64.OwnedPhysical p u physical := by
    rintro ⟨address, own, aliases⟩
    exact denied ⟨address, ⟨stack s, by simp [writeRegions], find_stack_in loans own⟩, aliases.symm⟩
  have metadata : RAMFrame p.ordinary u finish := by
    intro address blocked
    apply outside
    rintro ⟨v, own, eq⟩
    have ordinary := (ready.platform.normal v own)
    exact blocked (eq.symm ▸ ordinary)
  have ambient : Frame p s finish :=
    ⟨⟨stable.1.1.trans (find_kept abi.2.2.2), stable.1.2.trans metadata⟩,
      fun address denied => (outside address (outsideParent address denied)).trans (stable.2 address denied)⟩
  have sameTrace := (Discv5.NodeFind.RISCV64.verified_completed
    RISCV64.discv5_equal.equal ready done).2
  obtain ⟨depth,aligned⟩ := find_trace_bounds ready
  rw [← sameTrace] at depth
  have each := fun e found => find_grant entry loans (granted e found)
  obtain ⟨safeBody,peerBody⟩ := find_checked_replay entry stable stackReg child depth each
    (fun e found => aligned e (sameTrace ▸ found))
  have whole := prep.1.append safeBody
  refine ⟨finish, _, whole.replay,?_, ambient, ret,
    abi.2.1.trans stackReg, abi.2.2.1, result, fun address apart => (outside address apart).trans (congrArg (·[address.toNat]?) memory),
    fun event listed => replay_grant whole listed,⟨whole,prep.2.append peerBody⟩,trace,ready,done,by rw [prepTrace]⟩
  rw [List.length_append,preLength,List.length_map]
  omega

end Discv5.NodeAdd.RISCV64
