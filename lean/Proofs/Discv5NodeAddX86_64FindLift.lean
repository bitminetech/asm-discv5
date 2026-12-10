import Proofs.Discv5NodeAddX86_64FindTrace
import Proofs.Discv5NodeAddX86_64EqualLift
import Proofs.Discv5NodeAddReference

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private theorem equal_site_found {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Model.ByteEqual.X86_64.fetch base s = some i) :
    ∃ site : Fin 14, s.rip = Discv5.Model.ByteEqual.X86_64.sitePC base site := by
  change (Discv5.Model.ByteEqual.X86_64.siteAt (s.rip - base).toNat).bind
    (fun site => Discv5.Model.ByteEqual.X86_64.decode
      (Discv5.Model.ByteEqual.X86_64.codeBytes s.mem s.rip
        Discv5.Model.ByteEqual.X86_64.instructions[site.val]!.len)) = some i at fetched
  cases h : Discv5.Model.ByteEqual.X86_64.siteAt (s.rip - base).toNat with
  | none => rw [h] at fetched; contradiction
  | some site =>
    refine ⟨site, ?_⟩
    unfold Discv5.Model.ByteEqual.X86_64.siteAt at h
    have selected := List.find?_some h
    simp only [beq_iff_eq] at selected
    unfold Discv5.Model.ByteEqual.X86_64.sitePC
    rw [selected, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem find_fetch_sites {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.NodeFind.X86_64.fetch (childPC base .find) s = some i) :
    (∃ off ∈ Discv5.NodeFind.X86_64.offsets, s.rip = childPC base .find + BitVec.ofNat 64 off) ∨
    (∃ site : Fin 14, s.rip = Discv5.Model.ByteEqual.X86_64.sitePC (childPC base .equal) site ∧
      Discv5.Model.ByteEqual.X86_64.fetch (childPC base .equal) s = some i) := by
  unfold Discv5.NodeFind.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  · split at fetched
    · left
      refine ⟨(s.rip - childPC base .find).toNat, ?_, ?_⟩
      · assumption
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    · contradiction
  · right
    have target : Discv5.NodeFind.X86_64.target (childPC base .find) = childPC base .equal := by
      simp [Discv5.NodeFind.X86_64.target, childPC, childOffset, BitVec.sub_sub]
    rw [target] at fetched
    obtain ⟨site, pc⟩ := equal_site_found fetched
    exact ⟨site, pc, fetched⟩


private theorem find_outer_fetch {base : Address} {s : Cpu} {off : Nat}
    (member : off ∈ Discv5.NodeFind.X86_64.offsets)
    (pc : s.rip = childPC base .find + BitVec.ofNat 64 off) :
    fetch base s = none ∧ Discv5.ENREndpoint.X86_64.fetch (childPC base .endpoint) s = none ∧
      Discv5.Model.ByteEqual.X86_64.fetch (childPC base .equal) s = none := by
  have ownDelta : childPC base .find + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off - 816#64 := by
    simpa [childPC, childOffset] using relative_cancel base 816#64 (BitVec.ofNat 64 off)
  have endpointDelta : childPC base .find + BitVec.ofNat 64 off - childPC base .endpoint =
      BitVec.ofNat 64 off + (1840#64 - 816#64) := by
    simpa [childPC, childOffset] using relative_difference base (BitVec.ofNat 64 off) 816#64 1840#64
  have equalDelta : childPC base .find + BitVec.ofNat 64 off - childPC base .equal =
      BitVec.ofNat 64 off + (8512#64 - 816#64) := by
    simpa [childPC, childOffset] using relative_difference base (BitVec.ofNat 64 off) 816#64 8512#64
  have ownAbsent : ∀ j ∈ Discv5.NodeFind.X86_64.offsets,
      (BitVec.ofNat 64 j - 816#64).toNat ∉ offsets := by decide +kernel
  have endpointAbsent : ∀ j ∈ Discv5.NodeFind.X86_64.offsets,
      (BitVec.ofNat 64 j + (1840#64 - 816#64)).toNat ∉ Discv5.ENREndpoint.X86_64.offsets := by decide +kernel
  have equalAbsent : ∀ j ∈ Discv5.NodeFind.X86_64.offsets,
      Discv5.Model.ByteEqual.X86_64.siteAt (BitVec.ofNat 64 j + (8512#64 - 816#64)).toNat = none := by decide +kernel
  constructor
  · unfold fetch
    rw [pc, ownDelta, if_neg (ownAbsent off member)]
  constructor
  · unfold Discv5.ENREndpoint.X86_64.fetch
    rw [pc, endpointDelta, if_neg (endpointAbsent off member)]
  · unfold Discv5.Model.ByteEqual.X86_64.fetch
    rw [pc, equalDelta, equalAbsent off member]
    rfl

theorem find_linked_fetch {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.NodeFind.X86_64.fetch (childPC base .find) s = some i) :
    linkedFetch base s = some i := by
  rcases find_fetch_sites fetched with ⟨off, member, pc⟩ | ⟨site, pc, equalFetch⟩
  · obtain ⟨caller, endpoint, equal⟩ := find_outer_fetch member pc
    simp [linkedFetch, caller, endpoint, equal, fetched]
  · obtain ⟨caller, endpoint⟩ := equal_outer_fetch base s site pc
    simp [linkedFetch, caller, endpoint, equalFetch]


theorem find_fetch_away {g : Grants} {initial current : Cpu} {i : Instr}
    (entry : Entry g initial enr)
    (fetched : Discv5.NodeFind.X86_64.fetch (childPC initial.rip .find) current = some i) :
    current.rip ≠ continuation initial := by
  rcases find_fetch_sites fetched with ⟨off, member, pc⟩ | ⟨site, pc, _⟩
  · have region : childCode initial .find ∈ codeRegions initial := by simp [codeRegions]
    have bound : ∀ j ∈ Discv5.NodeFind.X86_64.offsets, j < Discv5.NodeFind.Image.x86_64.length := by decide +kernel
    have within : (childCode initial .find).Contains current.rip := by
      rw [pc]
      exact offset_in (entry.codeValid _ region) (bound off member)
    exact fun hit => entry.returnOutside _ region (hit ▸ within)
  · have region : childCode initial .equal ∈ codeRegions initial := by simp [codeRegions]
    have bound : ∀ i : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[i.val]! < Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
    have within : (childCode initial .equal).Contains current.rip := by
      rw [pc]
      exact offset_in (entry.codeValid _ region) (bound site)
    exact fun hit => entry.returnOutside _ region (hit ▸ within)

theorem inline_find {g : Grants} {initial u v : Cpu} (entry : Entry g initial enr)
    {trace : List Discv5.NodeFind.X86_64.Access}
    (run : Discv5.NodeFind.X86_64.Replay (childPC initial.rip .find) stop u trace v) :
    ∃ events, Replay initial.rip (continuation initial) u events v ∧ events.length = trace.length := by
  induction run with
  | done => exact ⟨[], .done _, rfl⟩
  | @next current final instruction tail live inside fetched rest ih =>
    obtain ⟨events, path, length⟩ := ih
    refine ⟨observe current instruction :: events,
      Replay.next live (find_fetch_away entry fetched) (find_linked_fetch fetched) path, ?_⟩
    simpa using congrArg Nat.succ length


theorem native_find_completed {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    ∃ found childEvents events,
      Discv5.NodeFind.X86_64.Completed (findCallState initial final) found childEvents ∧
      Replay initial.rip (continuation initial) (findCallState initial final) events found ∧
      events.length = childEvents.length ∧ events.length ≤ 135273 ∧
      found.regs.rax =
        ((Discv5.NodeFind.reference (fun i => ((view initial).slots i).findView)
          (idBytes (decodedRecord initial enr).id)).map (slotAddress (view initial))).getD 0 ∧
      found.rip = sitePC initial.rip ⟨27, by decide⟩ ∧
      found.regs.rsp = initial.regs.rsp - 88#64 ∧
      (∀ p, ¬(stack initial).Contains p → found.mem.read p = initial.mem.read p) := by
  obtain ⟨found, childEvents, complete, bound, value, _, _, _⟩ := find_completed entry run equalDone
  have base := (find_call_registers entry run equalDone).2.2.2
  have path : Discv5.NodeFind.X86_64.Replay (childPC initial.rip .find)
      (Discv5.NodeFind.X86_64.continuation (findCallState initial final))
      (findCallState initial final) childEvents found := by
    simpa only [← base] using complete.1
  obtain ⟨events, lifted, length⟩ := inline_find entry path
  have frame := find_result_frame entry run equalDone complete
  rw [find_result_original entry run equalDone] at value
  exact ⟨found, childEvents, events, complete, lifted, length, length ▸ bound, value, frame⟩


theorem find_return_cursor {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Cursor initial ⟨27, by decide⟩ found := by
  have childEntry := find_entry entry run equalDone
  have abi := X86_64.discv5_node_find.equal.abi (findAuthority g) _ _ _ childEntry done
  have frame := find_result_frame entry run equalDone done
  constructor
  · exact frame.1
  · exact abi.2.2.2.2.2.2.2.2.1.trans childEntry.running
  · change memoryImage initial.rip found.mem = Image.x86_64
    have loaded := entry.ownImage
    change memoryImage initial.rip initial.mem = Image.x86_64 at loaded
    rw [← loaded]
    unfold memoryImage
    apply List.map_congr_left
    intro i inRange
    apply congrArg UInt8.ofBitVec
    apply frame.2.2
    intro inStack
    have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
    have ne : callerCode initial ≠ stack initial := by
      intro eq
      have h := congrArg Region.size eq
      change 449 = 192 at h
      omega
    exact entry.stackSeparate (callerCode initial) (List.mem_append_right _ member) ne _ inStack
      (offset_in (entry.codeValid _ member) (List.mem_range.mp inRange))


def findResultMove (initial found : Cpu) :=
  movePC found .r12 found.regs.rax (sitePC initial.rip ⟨28, by decide⟩)
def findResultTest (initial found : Cpu) :=
  testRegister (findResultMove initial found) .r12 (sitePC initial.rip ⟨29, by decide⟩)

theorem find_result_test {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Replay initial.rip (continuation initial) found
      [event initial.rip ⟨27, by decide⟩, event initial.rip ⟨28, by decide⟩] (findResultTest initial found) ∧
      Cursor initial ⟨29, by decide⟩ (findResultTest initial found) ∧
      (findResultTest initial found).flags.zf = (found.regs.rax == 0#64) := by
  have ⟨first, cursor⟩ := (find_return_cursor entry run equalDone done).moveAt
    (j := ⟨28, by decide⟩) entry .r12 .rax 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨28, by decide⟩ (findResultMove initial found) at cursor
  have ⟨second, next, flag⟩ := cursor.testRegisterAt (j := ⟨29, by decide⟩)
    entry .r12 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨29, by decide⟩ (findResultTest initial found) at next
  refine ⟨first.append second, next, ?_⟩
  simpa [findResultTest, findResultMove, testRegister, movePC, Regs.get, Regs.set] using flag

theorem find_decision {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    if found.regs.rax = 0#64 then
      Replay initial.rip (continuation initial) (findResultTest initial found) [event initial.rip ⟨29, by decide⟩]
        ((findResultTest initial found).setRip (sitePC initial.rip ⟨43, by decide⟩)) ∧
      Cursor initial ⟨43, by decide⟩ ((findResultTest initial found).setRip (sitePC initial.rip ⟨43, by decide⟩))
    else
      Replay initial.rip (continuation initial) (findResultTest initial found) [event initial.rip ⟨29, by decide⟩]
        ((findResultTest initial found).setRip (sitePC initial.rip ⟨30, by decide⟩)) ∧
      Cursor initial ⟨30, by decide⟩ ((findResultTest initial found).setRip (sitePC initial.rip ⟨30, by decide⟩)) := by
  obtain ⟨_, cursor, flag⟩ := find_result_test entry run equalDone done
  by_cases zero : found.regs.rax = 0#64
  · simp only [zero, if_pos]
    apply cursor.branchAt entry .e 55 true 2 (by decide +kernel)
    · change (findResultTest initial found).flags.zf = true
      rw [flag]; simp [zero]
    · decide +kernel
  · simp only [zero]
    apply cursor.branchAt entry .e 55 false 2 (by decide +kernel)
    · change (findResultTest initial found).flags.zf = false
      rw [flag]; simp [zero]
    · decide +kernel


def findIndex (initial : Cpu) (enr : EthLib.Networking.Enr.Enr) : Option Nat :=
  Discv5.NodeFind.reference (fun i => ((view initial).slots i).findView) (idBytes (decodedRecord initial enr).id)

theorem table_base_positive {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    0 < (tableBase initial).toNat := by
  unfold tableBase
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 2096 < 2^64), Nat.mod_eq_of_lt (by have := entry.stateExtent; omega : (stateBase initial).toNat + 2096 < 2^64)]
  omega

theorem find_slot_nonzero {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    {i : Nat} (fit : i < 442) : slotAddress (view initial) i ≠ 0#64 := by
  have valid := entry.readValid _ (show tableLoan initial ∈ readRegions initial by simp [readRegions])
  have atByte := offset_in valid (show i * Discv5.NodeFind.slotSize < 442 * 448 by
    simp only [Discv5.NodeFind.slotSize]; omega)
  have position : (tableLoan initial).Contains (slotAddress (view initial) i) := by
    rw [← find_slot_address]
    exact atByte
  intro zero
  rw [zero] at position
  have low := position.1
  change (tableBase initial).toNat ≤ 0 at low
  have positive := table_base_positive entry
  omega

theorem find_none_iff {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ((findIndex initial enr).map (slotAddress (view initial))).getD 0 = 0#64 ↔
      findIndex initial enr = none := by
  cases found : findIndex initial enr with
  | none => simp
  | some i =>
    have fit : i < 442 := find_in_range (table := view initial) (record := decodedRecord initial enr) found
    simp [find_slot_nonzero entry fit]


theorem find_return_registers {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    found.regs.r15 = scratchBase initial ∧ found.regs.rbx = enrBase initial ∧ found.regs.rbp = recordBase initial := by
  have nodeABI := X86_64.discv5_node_find.equal.abi (findAuthority g) _ _ _ (find_entry entry run equalDone) done
  have equalABI := X86_64.discv5_equal.equal.abi (equalAuthority g) _ _ _ (equal_entry entry run) equalDone
  have endpointRegs := endpoint_return_registers initial child run
  have r15 : final.regs.r15 = scratchBase initial := by
    exact equalABI.2.2.1.2.2.2.2.2.trans endpointRegs.1
  have rbx : final.regs.rbx = enrBase initial := by
    exact equalABI.2.2.1.1.trans endpointRegs.2.1
  have rbp : final.regs.rbp = recordBase initial := by
    exact equalABI.2.2.1.2.1.trans endpointRegs.2.2
  refine ⟨?_, ?_, ?_⟩
  · have h := nodeABI.2.2.2.2.2.2.2.1
    change found.regs.r15 = final.regs.r15 at h
    exact h.trans r15
  · have h := nodeABI.2.2.1
    change found.regs.rbx = final.regs.rbx at h
    exact h.trans rbx
  · have h := nodeABI.2.2.2.1
    change found.regs.rbp = final.regs.rbp at h
    exact h.trans rbp

end Discv5.NodeAdd.X86_64
