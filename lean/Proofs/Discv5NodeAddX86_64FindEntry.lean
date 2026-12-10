import Proofs.Discv5NodeAddX86_64FindPrepare
import Requirements.Discv5NodeFindX86_64

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline

def findAuthority (g : Grants) : Discv5.NodeFind.X86_64.Authority := ⟨⟨g.read, g.exec⟩, g.write⟩

private theorem find_frame_separate {g : Grants} {initial : Cpu}
    (entry : Entry g initial enr) (p : Val) (hp : (stackSlice initial 160 64).Contains p) :
    ¬(childCode initial .find).Contains p ∧ ¬(childCode initial .equal).Contains p ∧
    ¬(Region.mk (scratchBase initial + 8#64) 8).Contains p ∧
    ¬(Region.mk (enrBase initial) 32).Contains p ∧ ¬(tableLoan initial).Contains p ∧
    ¬(stackSlice initial 96 8).Contains p := by
  have findMember : childCode initial .find ∈ codeRegions initial := by simp [codeRegions]
  have equalMember : childCode initial .equal ∈ codeRegions initial := by simp [codeRegions]
  have scratchMember : scratch initial ∈ readRegions initial := by simp [readRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have tableMember : tableLoan initial ∈ readRegions initial := by simp [readRegions]
  have contextSlice := forward_slice (scratch initial) (entry.readValid _ scratchMember) 8 8 (by omega) (by change 8 + 8 ≤ 32; omega)
  have needleSlice := forward_slice (enrInput initial) (entry.readValid _ enrMember) 0 32 (by omega) (by change 0 + 32 ≤ 128; omega)
  have stackPart := stack_slice_nat entry (offset := 160) (width := 64) (by omega) (by omega)
  have stackHit := stackPart.2 p hp
  have findNe : childCode initial .find ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change Discv5.NodeFind.Image.x86_64.length = 192 at h
    exact (show Discv5.NodeFind.Image.x86_64.length ≠ 192 by decide +kernel) h
  have equalNe : childCode initial .equal ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change Discv5.Model.ByteEqual.Image.x86_64Bytes.length = 192 at h
    exact (show Discv5.Model.ByteEqual.Image.x86_64Bytes.length ≠ 192 by decide +kernel) h
  have scratchNe : scratch initial ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change 32 = 192 at h
    omega
  have enrNe : enrInput initial ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change 128 = 192 at h
    omega
  have tableNe : tableLoan initial ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change 442*448 = 192 at h
    omega
  refine ⟨entry.stackSeparate _ (List.mem_append_right _ findMember) findNe p stackHit,
    entry.stackSeparate _ (List.mem_append_right _ equalMember) equalNe p stackHit, ?_, ?_,
    entry.stackSeparate _ (List.mem_append_left _ tableMember) tableNe p stackHit,
    find_stack_return_separate entry p hp⟩
  · intro inside
    apply entry.stackSeparate _ (List.mem_append_left _ scratchMember) scratchNe p stackHit
    apply contextSlice.2
    simpa [scratch] using inside
  · intro inside
    apply entry.stackSeparate _ (List.mem_append_left _ enrMember) enrNe p stackHit
    apply needleSlice.2
    simpa [enrInput] using inside

private theorem find_table_extent {g : Grants} {initial invoked : Cpu}
    (entry : Entry g initial enr)
    (loaded : invoked.mem.readSize .q (Discv5.NodeFind.X86_64.context invoked) = stateBase initial) :
    (invoked.mem.readSize .q (Discv5.NodeFind.X86_64.context invoked)).toNat +
      Discv5.NodeFind.nodesOffset + Discv5.NodeFind.slotCount * Discv5.NodeFind.slotSize ≤ 2^64 := by
  rw [loaded]
  exact entry.stateExtent

theorem find_entry {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    Discv5.NodeFind.X86_64.Entry (findAuthority g) (findCallState initial final) := by
  have regs := find_call_registers entry run complete
  have reg := find_regions entry run complete
  have findMember : childCode initial .find ∈ codeRegions initial := by simp [codeRegions]
  have equalMember : childCode initial .equal ∈ codeRegions initial := by simp [codeRegions]
  have callerMember : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have scratchMember : scratch initial ∈ readRegions initial := by simp [readRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have tableMember : tableLoan initial ∈ readRegions initial := by simp [readRegions]
  have stackRead : stack initial ∈ readRegions initial := by simp [readRegions]
  have stackWrite : stack initial ∈ writeRegions initial := by simp [writeRegions]
  have contextSlice := forward_slice (scratch initial) (entry.readValid _ scratchMember) 8 8 (by omega) (by change 8 + 8 ≤ 32; omega)
  have needleSlice := forward_slice (enrInput initial) (entry.readValid _ enrMember) 0 32 (by omega) (by change 0 + 32 ≤ 128; omega)
  have stackPart := stack_slice_nat entry (offset := 160) (width := 64) (by omega) (by omega)
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have retInside : (callerCode initial).Contains (sitePC initial.rip ⟨27, by decide⟩) := by
    have h := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ callerMember) (show 89 < 449 by decide)
    exact h
  have retPermit := entry.codeGrant _ callerMember _ retInside
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change final.ms = none
    exact ((X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _ (equal_entry entry run)).1 final sites complete.1).2
  · rw [regs.2.2.2]
    exact find_loaded entry run complete
  · rw [regs.2.2.2, find_target_equal]
    exact find_equal_loaded entry run complete
  · rw [reg.1]
    exact entry.codeValid _ findMember
  · rw [reg.2.1]
    exact entry.codeValid _ equalMember
  · rw [regs.2.2.2]
    change 7696 ≤ (initial.rip - 816#64).toNat
    rw [BitVec.toNat_sub_of_le (by change 816 ≤ initial.rip.toNat; have := entry.codeBelow; omega)]
    change 7696 ≤ initial.rip.toNat - 816
    have := entry.codeBelow
    omega
  · rw [reg.2.1, reg.1]
    exact find_code_separate entry
  · exact find_stack_lower entry run complete
  · exact find_stack_aligned entry run complete
  · exact find_call_direction entry run complete
  · rw [reg.2.2.2.2.2.2]
    exact returnPart.1
  · rw [regs.1]
    have valid := entry.readValid _ scratchMember
    change (scratchBase initial).toNat + 32 ≤ 2^64 at valid
    omega
  · rw [reg.2.2.2.1]
    simpa [enrInput] using needleSlice.1
  · apply find_table_extent entry
    exact (congrArg (fun ptr => (findCallState initial final).mem.readSize .q (ptr + 8#64)) regs.1).trans
      (find_context_value entry run complete)
  · rw [reg.1]
    exact entry.codeGrant _ findMember
  · rw [reg.2.1]
    exact entry.codeGrant _ equalMember
  · rw [reg.2.2.1]
    intro p hp
    apply entry.readGrant _ scratchMember p
    apply contextSlice.2
    simpa [scratch] using hp
  · rw [reg.2.2.2.1]
    intro p hp
    apply entry.readGrant _ enrMember p
    apply needleSlice.2
    simpa [enrInput] using hp
  · rw [reg.2.2.2.2.1]
    exact entry.readGrant _ tableMember
  · rw [reg.2.2.2.2.2.1]
    intro p hp
    exact entry.readGrant _ stackRead p (stackPart.2 p hp)
  · rw [reg.2.2.2.2.2.1]
    intro p hp
    exact (entry.writeGrant _ stackWrite p (stackPart.2 p hp)).1
  · rw [reg.2.2.2.2.2.2]
    intro p hp
    exact entry.readGrant _ stackRead p (returnPart.2 p hp)
  · rw [reg.2.2.2.2.2.1, reg.1, reg.2.1, reg.2.2.1, reg.2.2.2.1, reg.2.2.2.2.1, reg.2.2.2.2.2.2]
    intro p hp
    exact find_frame_separate entry p hp
  · rw [find_call_return]
    exact retPermit.2
  · rw [find_call_return]
    exact retPermit.1
  · rw [find_call_return, reg.1, reg.2.1]
    exact find_return_separate entry

end Discv5.NodeAdd.X86_64
