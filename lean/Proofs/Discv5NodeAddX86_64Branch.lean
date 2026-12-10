import Proofs.Discv5NodeAddX86_64EndpointLift

set_option maxRecDepth 4096

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

theorem Cursor.instruction {g : Grants} {initial s t : Cpu} {i : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (effect : step (instructionAt i) s = t)
    (observation : observe s (instructionAt i) = e) :
    Replay initial.rip (continuation initial) s [e] t := by
  have inside : s.rip ≠ continuation initial := by
    intro eq
    have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
    have pos : (callerCode initial).Contains (sitePC initial.rip i) := by
      have within : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
      unfold sitePC
      rw [getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt)]
      exact offset_in (entry.codeValid _ member) (within _ (List.getElem_mem i.isLt))
    exact entry.returnOutside _ member ((start.pc.symm.trans eq) ▸ pos)
  have fetched := linked_fetch_site initial.rip s i start.image start.pc
  have replay := Replay.next start.live inside fetched (.done (step (instructionAt i) s))
  rwa [effect, observation] at replay

def testRax (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.rax (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.testAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (op : instructionAt i = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := testRax s (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.regs.rax == 0#64) := by
  have effect : step (instructionAt i) s = testRax s (sitePC initial.rip j) := by
    rw [op, step_test_reg_reg .q .rax .rax start.live, start.pc, site_add _ i j 3#64 next]
    simp [testRax, Cpu.getReg, Regs.get]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩,
    by simp [testRax, Flags.logic, Flags.fromResult, Value.isZero]⟩

theorem endpoint_result_test {g : Grants} {s t : Cpu} (entry : Entry g s enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t) :
    let u := testRax t (sitePC s.rip ⟨14, by decide⟩)
    Replay s.rip (continuation s) t [event s.rip ⟨13, by decide⟩] u ∧
    Cursor s ⟨14, by decide⟩ u ∧ u.flags.zf = (t.regs.rax == 0#64) := by
  exact (endpoint_return_cursor entry run).testAt entry (by decide +kernel) (by decide +kernel)

theorem site_canonical {g : Grants} {initial : Cpu} (entry : Entry g initial enr) (i : Site) :
    canonical (sitePC initial.rip i) = true := by
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have within : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
  have inside : (callerCode initial).Contains (sitePC initial.rip i) := by
    unfold sitePC
    rw [getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt)]
    exact offset_in (entry.codeValid _ member) (within _ (List.getElem_mem i.isLt))
  exact (entry.codeGrant _ member _ inside).2

theorem Cursor.branchAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (cc : Cc) (disp : Address) (taken : Bool)
    (len : Nat) (op : instructionAt i = ⟨.jcc cc disp, len⟩) (test : cc.eval s.flags = taken)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len + (if taken then disp else 0#64) =
      BitVec.ofNat 64 offsets[j.val]!) :
    let t := s.setRip (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = s.setRip (sitePC initial.rip j) := by
    have allowed (h : cc.eval s.flags = true) :
        canonical (s.rip + BitVec.ofNat 64 len + disp) = true := by
      have yes := test.symm.trans h
      have edge := site_add initial.rip i j (BitVec.ofNat 64 len + disp) (by simpa [yes, BitVec.add_assoc] using next)
      rw [start.pc, BitVec.add_assoc, edge]
      exact site_canonical entry j
    rw [op, step_jcc cc disp start.live allowed, test]
    cases taken
    · change s.setRip (s.rip + BitVec.ofNat 64 len) = _
      rw [start.pc, site_add _ i j (BitVec.ofNat 64 len) (by simpa using next)]
    · change s.setRip (s.rip + BitVec.ofNat 64 len + disp) = _
      rw [start.pc, BitVec.add_assoc, site_add _ i j (BitVec.ofNat 64 len + disp) (by simpa [BitVec.add_assoc] using next)]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩

theorem endpoint_decision {g : Grants} {s t : Cpu} (entry : Entry g s enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t) :
    let tested := testRax t (sitePC s.rip ⟨14, by decide⟩)
    if t.regs.rax = 0#64 then
      Replay s.rip (continuation s) tested [event s.rip ⟨14, by decide⟩]
        (tested.setRip (sitePC s.rip ⟨109, by decide⟩)) ∧
      Cursor s ⟨109, by decide⟩ (tested.setRip (sitePC s.rip ⟨109, by decide⟩))
    else
      Replay s.rip (continuation s) tested [event s.rip ⟨14, by decide⟩]
        (tested.setRip (sitePC s.rip ⟨15, by decide⟩)) ∧
      Cursor s ⟨15, by decide⟩ (tested.setRip (sitePC s.rip ⟨15, by decide⟩)) := by
  have tested := endpoint_result_test entry run
  dsimp only at tested ⊢
  by_cases zero : t.regs.rax = 0#64
  · simp only [zero, if_pos]
    apply tested.2.1.branchAt entry .e 391 true 6 (by decide +kernel)
    · change (testRax t (sitePC s.rip ⟨14, by decide⟩)).flags.zf = _
      rw [tested.2.2]
      simp [zero]
    · decide +kernel
  · simp only [zero]
    apply tested.2.1.branchAt entry .e 391 false 6 (by decide +kernel)
    · change (testRax t (sitePC s.rip ⟨14, by decide⟩)).flags.zf = _
      rw [tested.2.2]
      simp [zero]
    · decide +kernel

end Discv5.NodeAdd.X86_64
