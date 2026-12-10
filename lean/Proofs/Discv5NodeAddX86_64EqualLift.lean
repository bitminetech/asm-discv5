import Proofs.Discv5NodeAddX86_64EqualEntry
import Equal.Discv5ByteEqualX86_64

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

theorem relative_difference (base off a b : Address) :
    base - a + off - (base - b) = off + (b - a) := by
  rw [BitVec.sub_eq_add_neg (base - a + off), BitVec.neg_sub, ← BitVec.add_assoc,
    ← BitVec.sub_eq_add_neg, relative_cancel, BitVec.sub_eq_add_neg off a,
    BitVec.add_assoc, BitVec.add_comm (-a) b, ← BitVec.sub_eq_add_neg]

theorem equal_outer_fetch (base : Address) (s : Cpu) (site : Fin 14)
    (pc : s.rip = Discv5.Model.ByteEqual.X86_64.sitePC (childPC base .equal) site) :
    fetch base s = none ∧ Discv5.ENREndpoint.X86_64.fetch (childPC base .endpoint) s = none := by
  let off := Discv5.Model.ByteEqual.X86_64.offsets[site.val]!
  have atPC : s.rip = childPC base .equal + BitVec.ofNat 64 off := pc
  have callerDelta : childPC base .equal + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off - 8512#64 := by
    simpa [childPC, childOffset] using relative_cancel base 8512#64 (BitVec.ofNat 64 off)
  have endpointDelta : childPC base .equal + BitVec.ofNat 64 off - childPC base .endpoint = BitVec.ofNat 64 off + (1840#64 - 8512#64) := by
    simpa [childPC, childOffset] using relative_difference base (BitVec.ofNat 64 off) 8512#64 1840#64
  have callerAbsent : ∀ j : Fin 14, (BitVec.ofNat 64 Discv5.Model.ByteEqual.X86_64.offsets[j.val]! - 8512#64).toNat ∉ offsets := by decide +kernel
  have endpointAbsent : ∀ j : Fin 14, (BitVec.ofNat 64 Discv5.Model.ByteEqual.X86_64.offsets[j.val]! + (1840#64 - 8512#64)).toNat ∉ Discv5.ENREndpoint.X86_64.offsets := by decide +kernel
  constructor
  · unfold fetch
    rw [atPC, callerDelta, if_neg (callerAbsent site)]
  · unfold Discv5.ENREndpoint.X86_64.fetch
    rw [atPC, endpointDelta, if_neg (endpointAbsent site)]

theorem inline_equal {g : Grants} {initial u v : Cpu} (entry : Entry g initial enr)
    {sites : List (Fin 14)}
    (run : Discv5.Model.ByteEqual.X86_64.Replay (childPC initial.rip .equal) u sites v) :
    ∃ events, Replay initial.rip (continuation initial) u events v ∧ events.length = sites.length := by
  induction run with
  | done => exact ⟨[], .done _, rfl⟩
  | @next current final rest site here live fetched tail ih =>
    obtain ⟨events, path, length⟩ := ih
    have region : childCode initial .equal ∈ codeRegions initial := by simp [codeRegions]
    have bound : ∀ i : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[i.val]! < Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
    have within : (childCode initial .equal).Contains current.rip := by
      rw [here]
      exact offset_in (entry.codeValid _ region) (bound site)
    have away : current.rip ≠ continuation initial := fun hit => entry.returnOutside _ region (hit ▸ within)
    obtain ⟨caller, endpoint⟩ := equal_outer_fetch initial.rip current site here
    have native : linkedFetch initial.rip current = some (Discv5.Model.ByteEqual.X86_64.instructionAt site) := by
      simp [linkedFetch, caller, endpoint, fetched]
    refine ⟨observe current (Discv5.Model.ByteEqual.X86_64.instructionAt site) :: events,
      Replay.next live away native path, ?_⟩
    simpa using congrArg Nat.succ length

theorem equal_completed {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child) :
    ∃ final sites events,
      Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites ∧
      Replay initial.rip (continuation initial) (equalCallState initial child) events final ∧
      events.length = 295 ∧
      final.regs.rax = Discv5.Requirements.ByteEqual.X86_64.referenceResult (equalCallState initial child) ∧
      final.mem = (equalCallState initial child).mem ∧ final.ms = none := by
  have childEntry := equal_entry entry run
  obtain ⟨final, sites, complete, length⟩ := (X86_64.discv5_equal.equal.termination (equalAuthority g) _ childEntry).1
  have base := (equal_call_registers entry run).2.2.2.2
  have path : Discv5.Model.ByteEqual.X86_64.Replay (childPC initial.rip .equal) (equalCallState initial child) sites final := by
    simpa only [← base] using complete.1
  obtain ⟨events, lifted, size⟩ := inline_equal entry path
  have count : Discv5.Requirements.ByteEqual.X86_64.count (equalCallState initial child) = 32 := by
    unfold Discv5.Requirements.ByteEqual.X86_64.count
    rw [(equal_call_registers entry run).2.2.1]
    decide
  have fixed : events.length = 295 := by
    rw [size, length]
    simp [Discv5.Requirements.ByteEqual.X86_64.retirementBudget, count]
  have semantic := X86_64.discv5_equal.equal.reference (equalAuthority g) _ _ _ childEntry complete
  have stable := X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _ childEntry
  have ⟨memory, live⟩ := stable.1 final sites complete.1
  exact ⟨final, sites, events, complete, lifted, fixed, semantic, memory, live⟩

def equalTrace (s : Cpu) : List (Fin 14) → List Access
  | [] => []
  | site :: rest => observe s (Discv5.Model.ByteEqual.X86_64.instructionAt site) ::
      equalTrace (Discv5.Model.ByteEqual.X86_64.retire site s) rest

theorem inline_equal_exact {g : Grants} {initial u v : Cpu} (entry : Entry g initial enr)
    {sites : List (Fin 14)}
    (run : Discv5.Model.ByteEqual.X86_64.Replay (childPC initial.rip .equal) u sites v) :
    Replay initial.rip (continuation initial) u (equalTrace u sites) v := by
  induction run with
  | done => exact .done _
  | @next current final rest site here live fetched tail ih =>
    have region : childCode initial .equal ∈ codeRegions initial := by simp [codeRegions]
    have bound : ∀ i : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[i.val]! < Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
    have within : (childCode initial .equal).Contains current.rip := by
      rw [here]
      exact offset_in (entry.codeValid _ region) (bound site)
    have away : current.rip ≠ continuation initial := fun hit => entry.returnOutside _ region (hit ▸ within)
    obtain ⟨caller, endpoint⟩ := equal_outer_fetch initial.rip current site here
    have native : linkedFetch initial.rip current = some (Discv5.Model.ByteEqual.X86_64.instructionAt site) := by
      simp [linkedFetch, caller, endpoint, fetched]
    exact Replay.next live away native ih

theorem equalTrace_length (s : Cpu) (sites : List (Fin 14)) : (equalTrace s sites).length = sites.length := by
  induction sites generalizing s with
  | nil => rfl
  | cons site sites ih => simp [equalTrace, ih]

theorem equal_return_cursor {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    Cursor initial ⟨20, by decide⟩ final := by
  have ce := equal_entry entry run
  have memory := ((X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _ ce).1 final sites complete.1).1
  have live := ((X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _ ce).1 final sites complete.1).2
  constructor
  · exact complete.2.trans (equal_call_return initial child)
  · exact live
  · change memoryImage initial.rip final.mem = Image.x86_64
    have loaded := entry.ownImage
    change memoryImage initial.rip initial.mem = Image.x86_64 at loaded
    rw [memory, ← loaded]
    unfold memoryImage
    apply List.map_congr_left
    intro i inRange
    rw [equal_mem_outside entry run]
    intro inStack
    have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
    have ne : callerCode initial ≠ stack initial := by
      intro eq
      have h := congrArg Region.size eq
      change 449 = 192 at h
      omega
    exact entry.stackSeparate (callerCode initial) (List.mem_append_right _ member) ne _ inStack
      (offset_in (entry.codeValid _ member) (List.mem_range.mp inRange))

end Discv5.NodeAdd.X86_64
