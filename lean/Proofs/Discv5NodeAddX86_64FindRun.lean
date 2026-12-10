import Proofs.Discv5NodeAddX86_64FindEntry
import Equal.Discv5NodeFindX86_64

set_option maxRecDepth 4096

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline

theorem find_completed {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    ∃ found events,
      Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events ∧
      events.length ≤ 135273 ∧
      found.regs.rax = Discv5.NodeFind.X86_64.resultAddress (findCallState initial final) ∧
      Discv5.NodeFind.X86_64.ABI (findCallState initial final) found ∧
      (∀ event ∈ events, Discv5.NodeFind.X86_64.Granted (findAuthority g) (findCallState initial final) event) ∧
      (∀ p, ¬(Discv5.NodeFind.X86_64.stack (findCallState initial final)).Contains p →
        found.mem.read p = (findCallState initial final).mem.read p) := by
  have childEntry := find_entry entry run equalDone
  obtain ⟨found,events,complete,bound,_,_⟩ := X86_64.discv5_node_find.equal.termination (findAuthority g) _ childEntry
  have result := X86_64.discv5_node_find.equal.reference (findAuthority g) _ _ _ childEntry complete
  have abi := X86_64.discv5_node_find.equal.abi (findAuthority g) _ _ _ childEntry complete
  have safety := X86_64.discv5_node_find.equal.memorySafety (findAuthority g) _ _ _ childEntry complete
  exact ⟨found, events, complete, bound, result, abi, safety⟩

theorem find_result_frame {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)} {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (findDone : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    found.rip = sitePC initial.rip ⟨27, by decide⟩ ∧
    found.regs.rsp = initial.regs.rsp - 88#64 ∧
    ∀ p, ¬(stack initial).Contains p → found.mem.read p = initial.mem.read p := by
  have childEntry := find_entry entry run equalDone
  have abi := X86_64.discv5_node_find.equal.abi (findAuthority g) _ _ _ childEntry findDone
  have frame := (X86_64.discv5_node_find.equal.memorySafety (findAuthority g) _ _ _ childEntry findDone).2
  refine ⟨abi.1.trans (find_call_return initial final), ?_, ?_⟩
  · rw [abi.2.1, (find_call_registers entry run equalDone).2.2.1]
    have eq : 96#64 = 88#64 + 8#64 := by decide
    rw [eq, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  · intro p outside
    rw [frame p (by
      rw [(find_regions entry run equalDone).2.2.2.2.2.1]
      intro hit
      exact outside ((stack_slice_nat entry (offset := 160) (width := 64) (by omega) (by omega)).2 p hit))]
    exact find_mem_outside entry run equalDone outside

end Discv5.NodeAdd.X86_64
