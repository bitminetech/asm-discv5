import Proofs.Discv5NodeAddRISCV64EndpointPeerReplay
import Proofs.Discv5NodeAddRISCV64FindReference
import Proofs.Discv5NodeAddRISCV64SavedPresence

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def EndpointResult (p : Placement) (s : Machine) : Address × Discv5.ENREndpoint.Endpoint :=
  Discv5.ENREndpoint.reference (Discv5.ENREndpoint.RISCV64.fields (view p s) (enrBase s))

structure PreparedState (p : Placement) (s u : Machine) : Prop where
  frame : Frame p s u
  stackOnly : StackFrame p s u
  saved : SavedImage p s u
  present : SavedPresence u
  stack : u.regs.get? .x2 = some (localStack s).base
  enr : u.regs.get? .x9 = some (enrBase s)
  record : u.regs.get? .x18 = some (recordBase s)
  context : u.regs.get? .x26 = some (scratchBase s)
  endpoint : readEndpoint (view p u) (endpointBuffer s).base = (EndpointResult p s).2

theorem PreparedState.preserve {p : Placement} {s t u : Machine}
    (before : PreparedState p s t) (frame : Frame p s u) (mem : u.mem = t.mem)
    (present : SavedPresence u)
    (regs : ∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x26 → u.regs.get? r = t.regs.get? r) :
    PreparedState p s u := by
  have same : view p u = view p t := by unfold view; rw [mem]
  exact ⟨frame,fun a denied => by rw [mem]; exact before.stackOnly a denied,
    fun i fit => by rw [same]; exact before.saved i fit,present,
    (regs .x2 (by simp)).trans before.stack,(regs .x9 (by simp)).trans before.enr,
    (regs .x18 (by simp)).trans before.record,(regs .x26 (by simp)).trans before.context,
    by rw [same]; exact before.endpoint⟩

theorem endpoint_checked_exact {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    ∃ u trace, Replay base (continuation s) s trace u ∧ trace.length ≤ 53 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (if (EndpointResult p s).1 = 0 then base + 324#64 else base + 46#64) ∧
      u.regs.get? .x10 = some (EndpointResult p s).1 ∧
      (SafeReplay p s base s trace u ∧ PeerReplay p s base s trace u) ∧
      ∃ child events, Discv5.ENREndpoint.RISCV64.Completed (endpointEntered p s base) child events ∧
        trace = endpointPrologueTrace p s base ++ (events.map endpointAccess ++ [quietEvent base endpointStatus]) := by
  obtain ⟨⟨_, prep,prepLength,prepTrace⟩, ready, _, _⟩ := endpoint_prepared_exact entry
  obtain ⟨t, _, ran,childLength, pc, frame, abi, outside, ⟨result, ep⟩, childCompleted⟩ := endpoint_run entry
  change t.regs.get? .x10 = some (Discv5.ENREndpoint.reference
    (Discv5.ENREndpoint.RISCV64.fields (view p (endpointEntered p s base)) (enrBase s))).1 at result
  rw [endpoint_fields_unchanged entry ready] at result
  change t.regs.get? .x10 = some (EndpointResult p s).1 at result
  obtain ⟨step, branched, next, value, mem⟩ := post_endpoint_branch entry frame pc (EndpointResult p s).1 result
  let target := if (EndpointResult p s).1 = 0 then base + 324#64 else base + 46#64
  let u := branchState t target
  have running : t.regs.get? .PC ≠ some (continuation s) :=
    fun halt => entry.linkOutside (Option.some.inj (pc.symm.trans halt) ▸ native_resume_text entry (by decide))
  have keep (r : Register) (hf : r ≠ .PC) (hn : r ≠ .nextPC) :
      u.regs.get? r = t.regs.get? r := by
    unfold u branchState
    rw [read_put_other _ _ _ _ hf,read_put_other _ _ _ _ hn]
  obtain ⟨stack, id, _, _, _, record, context⟩ := endpoint_registers entry
  have stackOnly : StackFrame p s u := by
    intro physical denied
    have childFrame := outside physical (fun ⟨a, own, same⟩ =>
      denied ⟨a, (endpoint_buffer_geometry entry).2.2 a own, same⟩)
    have entryMem := (endpoint_entered_memory p s base).trans (push_mem p s base 13)
    rw [show u.mem = t.mem from mem,childFrame,entryMem]
    exact spill_outside_stack entry 13 (by decide) physical denied
  have epSame : readEndpoint (view p u) (endpointBuffer s).base = (EndpointResult p s).2 := by
    change readEndpoint (view p t) (endpointBuffer s).base = _
    change readEndpoint (view p t) (endpointBuffer s).base =
      (Discv5.ENREndpoint.reference
        (Discv5.ENREndpoint.RISCV64.fields (view p (endpointEntered p s base)) (enrBase s))).2 at ep
    rw [endpoint_fields_unchanged entry ready] at ep
    exact ep
  have after : PreparedState p s u :=
    ⟨branched,stackOnly,endpoint_saved entry outside,((SavedPresence.endpoint entry).afterEndpoint abi).branch _,
      (keep .x2 (by decide) (by decide)).trans ((abi.registers .x2 rfl).trans stack),
      (keep .x9 (by decide) (by decide)).trans ((abi.registers .x9 rfl).trans id),
      (keep .x18 (by decide) (by decide)).trans ((abi.registers .x18 rfl).trans record),
      (keep .x26 (by decide) (by decide)).trans ((abi.registers .x26 rfl).trans context),
      epSame⟩
  have beforeSP := (abi.registers .x2 rfl).trans stack
  have grant := granted_caller (t := t) entry endpointStatus
    (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
  have safe := prep.1.append ((endpoint_safe entry childCompleted).append
    (.next ⟨stack_at_depth entry (n := 144) (by decide) beforeSP, frame⟩ grant running step
      (.done ⟨stack_at_depth entry (n := 144) (by decide) after.stack, branched⟩)))
  have peers := prep.2.append ((endpoint_peer_replay entry childCompleted).append
    (PeerReplay.callerLocal entry endpointStatus frame pc rfl rfl step (.done _)))
  refine ⟨u,_,safe.replay,?_,after,next,value,⟨safe,peers⟩,t,_,childCompleted,?_⟩
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,prepLength]
    omega
  · rw [← prepTrace]
    rfl

theorem endpoint_checked {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    ∃ u trace, Replay base (continuation s) s trace u ∧ trace.length ≤ 53 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (if (EndpointResult p s).1 = 0 then base + 324#64 else base + 46#64) ∧
      u.regs.get? .x10 = some (EndpointResult p s).1 ∧
      (SafeReplay p s base s trace u ∧ PeerReplay p s base s trace u) := by
  obtain ⟨u,trace,run,length,ready,pc,value,cert,_⟩ := endpoint_checked_exact entry
  exact ⟨u,trace,run,length,ready,pc,value,cert⟩

theorem identity_checked_exact {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (pc : t.regs.get? .PC = some (base + 46#64)) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 300 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (if (tableView p s).localId = (decodedRecord p s enr).id then base + 324#64 else base + 72#64) ∧
      u.regs.get? .x10 = some 0#64 ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ f events, Discv5.Requirements.ByteEqual.RISCV64.Entry (view p (equalEntered p s t base)) (equalEntered p s t base) ∧
        Discv5.Requirements.ByteEqual.RISCV64.Completed (equalEntered p s t base) f events ∧
        trace = (identityPrepareTrace s base ++ events.map identityAccess) ++ identityBranchTrace base := by
  obtain ⟨f, _, ran,length, frame, out, kept, value, certified, events, leaf, completed, equalTrace⟩ :=
    equal_run entry ready.frame pc ready.context ready.enr ready.stack
  let compare : Address := if (tableView p s).localId = (decodedRecord p s enr).id then 1 else 0
  rw [comparison_value entry ready.frame ready.stack] at value
  have sp := (kept.registers .x2 rfl).trans (equal_registers (p := p) (base := base) ready.stack).1
  obtain ⟨⟨_, branch,branchLength,branchTrace⟩, after, next, zero, memory, preserved⟩ := after_comparison entry frame out compare value sp
  let u := afterComparison f base compare
  have regs (r : Register) (fixed : r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x26) :
      u.regs.get? r = t.regs.get? r := by
    have h : Discv5.Model.ByteEqual.RISCV64.writable r = false := by
      rcases fixed with rfl | rfl | rfl | rfl <;> rfl
    exact (preserved r fixed).trans ((kept.registers r h).trans (equal_entered_keep p s t base r fixed))
  have mem : u.mem = t.mem := memory.trans (kept.memory.trans (equal_entered_memory p s t base))
  have sameView : view p u = view p t := by unfold view; rw [mem]
  have present : SavedPresence f := (ready.present.beforeEqual p base).afterEqual kept
  have afterPresent : SavedPresence u := ((present.step _ _ _ _).step _ _ _ _).branch _
  have next' : u.regs.get? .PC = some (if (tableView p s).localId = (decodedRecord p s enr).id
      then base + 324#64 else base + 72#64) := by
    by_cases equal : (tableView p s).localId = (decodedRecord p s enr).id <;>
      simpa [u,compare,equal] using next
  have safe := certified.1.append branch.1
  refine ⟨u,_,safe.replay,?_,?_,next',zero,⟨safe,certified.2.append branch.2⟩,f,events,leaf,completed,by rw [equalTrace,branchTrace]⟩
  · rw [List.length_append,branchLength]
    omega
  ·
    exact ⟨after,fun a denied => by rw [mem]; exact ready.stackOnly a denied,
    fun i fit => by rw [sameView]; exact ready.saved i fit,afterPresent,
    (regs .x2 (by simp)).trans ready.stack,(regs .x9 (by simp)).trans ready.enr,
    (regs .x18 (by simp)).trans ready.record,(regs .x26 (by simp)).trans ready.context,
    by rw [sameView]; exact ready.endpoint⟩

theorem identity_checked {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (pc : t.regs.get? .PC = some (base + 46#64)) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 300 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (if (tableView p s).localId = (decodedRecord p s enr).id then base + 324#64 else base + 72#64) ∧
      u.regs.get? .x10 = some 0#64 ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) := by
  obtain ⟨u, trace, run, length, post, next, zero, cert, _⟩ := identity_checked_exact entry ready pc
  exact ⟨u, trace, run, length, post, next, zero, cert⟩

end Discv5.NodeAdd.RISCV64
