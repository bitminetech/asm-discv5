import Proofs.Discv5SessionPutX86_64SelectionBounds
import Requirements.Discv5SessionPutX86_64View
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem selection_to_copies {stop : Address} {s u selectedState : Cpu}
    {selected : Address} {firstGrants secondGrants : Discv5.Copy.X86_64.Grants}
    (code : LoopCode s.rip stop) (cursor : Cursor s.rip (29 : Site) selectedState)
    (frame : Discv5.SessionFind.X86_64.Frame (findInput s) u.mem)
    (abi : Discv5.SessionFind.X86_64.ABI (findInput s) u)
    (memory : selectedState.mem = u.mem) (kept : LoopKept u selectedState)
    (chosen : selectedState.regs.r14 = selected)
    (direction : selectedState.flags.df = (findInput s).flags.df)
    (copyCanonical : canonical (copyTarget s.rip) = true)
    (firstEntry : Discv5.Copy.X86_64.Entry firstGrants
      (firstCopyInput s.rip (selectionProxy s.rip s selected)))
    (secondEntry : Discv5.Copy.X86_64.Entry secondGrants
      (secondCopyInput s.rip (selectionProxy s.rip s selected)))
    (outside : ¬(Discv5.Copy.X86_64.code
      (firstCopyInput s.rip (selectionProxy s.rip s selected))).Contains stop)
    (parentFirstOutside : ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip (selectionProxy s.rip s selected))).Contains
        (s.rip + BitVec.ofNat 64 i))
    (parentSecondOutside : ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip (selectionProxy s.rip s selected))).Contains
        (s.rip + BitVec.ofNat 64 i))
    (parentCallApart : ∀ i < Image.x86_64.length, ∀ j < 8,
      s.rip + BitVec.ofNat 64 i ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j)
    (copyFirstOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip (selectionProxy s.rip s selected))).Contains
        (copyTarget s.rip + BitVec.ofNat 64 i))
    (copyStackOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
      ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains (copyTarget s.rip + BitVec.ofNat 64 i))
    (copyCallApart : ∀ i < Discv5.Copy.Image.x86_64.length, ∀ j < 8,
      copyTarget s.rip + BitVec.ofNat 64 i ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j) :
    ∃ a t events firstTrace secondTrace, Replay s.rip stop selectedState events t ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput s.rip selectedState) a firstTrace ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput s.rip a) t secondTrace ∧
      Cursor s.rip (37 : Site) t ∧ a.regs.rsp = selectedState.regs.rsp ∧ a.regs.r14 = selected ∧ a.regs.rbp = selectedState.regs.rbp ∧ t.regs.rsp = selectedState.regs.rsp ∧
      t.regs.r14 = selected ∧ t.regs.r12 = selectedState.regs.r12 ∧
      t.regs.r13 = selectedState.regs.r13 ∧ t.regs.r15 = selectedState.regs.r15 ∧
      Discv5.Copy.X86_64.readBytes a.mem (firstCopyInput s.rip selectedState).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (firstCopyInput s.rip selectedState).mem
          (firstCopyInput s.rip selectedState).regs.rsi 32) ∧
      Discv5.Copy.X86_64.readBytes t.mem (secondCopyInput s.rip a).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (secondCopyInput s.rip a).mem
          (secondCopyInput s.rip a).regs.rsi 32) ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip selectedState)).Contains q →
        a.mem.read q = (firstCopyInput s.rip selectedState).mem.read q) ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
        t.mem.read q = (secondCopyInput s.rip a).mem.read q) := by
  let p := selectionProxy s.rip s selected
  have rsp : selectedState.regs.rsp = p.regs.rsp := by
    simpa [p, selectionProxy, Regs.set] using kept.2.2.2.2.2.trans abi.2.1
  have dest1 : Discv5.Copy.X86_64.destination (firstCopyInput s.rip selectedState) =
      Discv5.Copy.X86_64.destination (firstCopyInput s.rip p) := by
    simp [Discv5.Copy.X86_64.destination, firstCopyInput, firstCopyReady, p, selectionProxy, Regs.set, chosen]
  have dest2 : Discv5.Copy.X86_64.destination (secondCopyInput s.rip selectedState) =
      Discv5.Copy.X86_64.destination (secondCopyInput s.rip p) := by
    simp [Discv5.Copy.X86_64.destination, secondCopyInput, secondCopyReady, p, selectionProxy, Regs.set, chosen]
  have entry1 := first_entry_from_original firstEntry frame abi memory kept chosen direction cursor.live copyStackOutside copyCallApart
  have entry2 := second_entry_from_selection_original secondEntry frame abi memory kept chosen direction cursor.live copyStackOutside copyCallApart
  have stack : selectedState.regs.rsp - 8#64 = (findInput s).regs.rsp := by
    rw [rsp]; simp [p, selectionProxy, Regs.set, BitVec.add_sub_cancel]
  obtain ⟨a, t, events, firstTrace, secondTrace, run, done1, done2, ct, sp, r14, r12, r13, r15,
      copied1, copied2, frame1, frame2⟩ :=
    both_copies_from_original code cursor copyCanonical entry1 entry2
      (by simpa [Discv5.Copy.X86_64.code, firstCopyInput] using outside)
      (by simpa [dest1] using parentFirstOutside)
      (by simpa [dest2] using parentSecondOutside)
      (by simpa [stack] using parentCallApart)
      (by simpa [dest1] using copyFirstOutside)
      (by simpa [stack] using copyCallApart)
  have firstAbi := X86_64.discv5_copy.equal.abi firstGrants _ a firstTrace entry1 done1
  have spA : a.regs.rsp = selectedState.regs.rsp := by
    simpa [firstCopyInput, firstCopyReady, Regs.set, BitVec.sub_add_cancel] using firstAbi.2.1
  have firstKept := first_copy_final_kept s.rip selectedState a firstAbi.1
  have a14 : a.regs.r14 = selected := firstKept.1.trans chosen
  exact ⟨a, t, events, firstTrace, secondTrace, run, done1, done2, ct, spA, a14, firstKept.2.2.1, sp, r14.trans chosen,
    r12, r13, r15, copied1, copied2, frame1, frame2⟩


structure StagePolicy (authority : Discv5.SessionFind.X86_64.Authority)
    (firstGrants secondGrants : Discv5.Copy.X86_64.Grants) (stop : Address) (s : Cpu) : Prop where
  live : s.ms = none
  loaded : ImageLoaded s.rip s.mem
  pushApart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
    s.rip + BitVec.ofNat 64 i ≠ Discv5.Bucket.X86_64.spillAddress s (k + 1) + BitVec.ofNat 64 j
  code : LoopCode s.rip stop
  findCanonical : canonical (findTarget s.rip) = true
  findEntry : Discv5.SessionFind.X86_64.Entry authority (findInput s)
  findStop : ¬Discv5.SessionFind.X86_64.CodeRegion (findInput s) stop
  codeApart : ∀ i < Image.x86_64.length, FindUntouched s (s.rip + BitVec.ofNat 64 i)
  ctx : ∀ i < 8, FindUntouched s (Discv5.SessionFind.X86_64.context s + BitVec.ofNat 64 i)
  id : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.needle s + BitVec.ofNat 64 i)
  endpoint : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.endpoint s + BitVec.ofNat 64 i)
  slots : ∀ j < 256, ∀ i < 72, FindUntouched s
    (Discv5.SessionFind.X86_64.slotAddress (Discv5.SessionFind.X86_64.table s) j + BitVec.ofNat 64 i)
  tableNonzero : 0 < (Discv5.SessionFind.X86_64.table s).toNat
  tableValid : (Discv5.SessionFind.X86_64.table s).toNat + 256 * 112 ≤ 2^64
  copyCanonical : canonical (copyTarget s.rip) = true
  firstEntry : Discv5.Copy.X86_64.Entry firstGrants
    (firstCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))
  secondEntry : Discv5.Copy.X86_64.Entry secondGrants
    (secondCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))
  copyOutside : ¬(Discv5.Copy.X86_64.code
    (firstCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))).Contains stop
  parentFirstOutside : ∀ i < Image.x86_64.length,
    ¬(Discv5.Copy.X86_64.destination
      (firstCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))).Contains
      (s.rip + BitVec.ofNat 64 i)
  parentSecondOutside : ∀ i < Image.x86_64.length,
    ¬(Discv5.Copy.X86_64.destination
      (secondCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))).Contains
      (s.rip + BitVec.ofNat 64 i)
  parentCallApart : ∀ i < Image.x86_64.length, ∀ j < 8,
    s.rip + BitVec.ofNat 64 i ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j
  copyFirstOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
    ¬(Discv5.Copy.X86_64.destination
      (firstCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))).Contains
      (copyTarget s.rip + BitVec.ofNat 64 i)
  copyStackOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
    ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains (copyTarget s.rip + BitVec.ofNat 64 i)
  copyCallApart : ∀ i < Discv5.Copy.Image.x86_64.length, ∀ j < 8,
    copyTarget s.rip + BitVec.ofNat 64 i ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j

theorem selection_to_copies_from_entry {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : StagePolicy authority g1 g2 stop s) :
    ∃ u v a t events child firstTrace secondTrace,
      Replay s.rip stop s events t ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) u child ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) u.mem ∧ v.mem = u.mem ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput s.rip v) a firstTrace ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput s.rip a) t secondTrace ∧
      Cursor s.rip (37 : Site) t ∧ t.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      t.regs.rsp = (findInput s).regs.rsp + 8#64 ∧
      t.regs.r12 = s.regs.rcx ∧ t.regs.r13 = s.regs.r8 ∧ t.regs.r15 = s.regs.rdi ∧
      v.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      a.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      v.regs.rbx = s.regs.rsi ∧ v.regs.rbp = s.regs.rdx ∧ a.regs.rbp = s.regs.rdx ∧
      v.regs.rsp = ((findInput s).regs.rsp + 8#64) ∧ a.regs.rsp = ((findInput s).regs.rsp + 8#64) ∧
      Discv5.Copy.X86_64.readBytes a.mem (firstCopyInput s.rip v).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (firstCopyInput s.rip v).mem
          (firstCopyInput s.rip v).regs.rsi 32) ∧
      Discv5.Copy.X86_64.readBytes t.mem (secondCopyInput s.rip a).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (secondCopyInput s.rip a).mem
          (secondCopyInput s.rip a).regs.rsi 32) ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q →
        a.mem.read q = (firstCopyInput s.rip v).mem.read q) ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
        t.mem.read q = (secondCopyInput s.rip a).mem.read q) ∧
      (∀ q, ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q →
        (∀ j < 8, q ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j) →
        ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q →
        ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
        t.mem.read q = (findInput s).mem.read q) := by
  let selected := Discv5.SessionPut.ExpectedX86_64.selectedAddress s
  have selection : ∃ u v events child, Replay s.rip stop s events v ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) u child ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) u.mem ∧
      Discv5.SessionFind.X86_64.ABI (findInput s) u ∧ Cursor s.rip (29 : Site) v ∧
      v.regs.r14 = selected ∧ v.mem = u.mem ∧ LoopKept u v ∧ v.flags.df = s.flags.df := by
    cases hit : Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData s)
        (Discv5.SessionFind.X86_64.request s) (Discv5.SessionFind.X86_64.endpointBytes s) with
    | none =>
      obtain ⟨u, v, events, child, run, complete, frame, abi, cv, chosen, mem, kept, df⟩ :=
        entry_to_miss p.live p.loaded p.pushApart p.code p.findCanonical p.findEntry p.findStop
          p.codeApart p.ctx p.id p.endpoint p.slots hit
      refine ⟨u, v, events, child, run, complete, frame, abi, cv, ?_, mem, kept, df⟩
      simpa [selected, Discv5.SessionPut.ExpectedX86_64.selectedAddress,
        Discv5.SessionPut.selected, Discv5.SessionFind.slotCount, hit] using chosen
    | some index =>
      have nonzero : slotAddress (Discv5.SessionFind.X86_64.table s) index ≠ 0#64 := by
        simpa [selected, Discv5.SessionPut.ExpectedX86_64.selectedAddress,
          Discv5.SessionPut.selected, hit] using (selected_address_bounds s p.tableNonzero p.tableValid).1
      obtain ⟨u, v, events, child, run, complete, frame, abi, cv, chosen, mem, kept, df⟩ :=
        entry_to_hit p.live p.loaded p.pushApart p.code p.findCanonical p.findEntry p.findStop
          p.codeApart (fun i hi => (p.ctx i hi).1) p.id p.endpoint
          (fun j hj i hi => (p.slots j hj i hi).1) index hit nonzero
      refine ⟨u, v, events, child, run, complete, frame, abi, cv, ?_, mem, kept, df⟩
      simpa [selected, Discv5.SessionPut.ExpectedX86_64.selectedAddress,
        Discv5.SessionPut.selected, hit] using chosen
  obtain ⟨u, v, before, child, run, complete, frame, abi, cv, chosen, mem, kept, df⟩ := selection
  have df' : v.flags.df = (findInput s).flags.df :=
    df.trans (find_input_registers s).2.2.2.2.2.2.2.2.2.symm
  obtain ⟨a, t, later, firstTrace, secondTrace, laterRun, done1, done2, ct, spA, a14, abp, sp, r14, r12, r13, r15,
      copied1, copied2, frame1, frame2⟩ :=
    selection_to_copies p.code cv frame abi mem kept chosen df' p.copyCanonical p.firstEntry p.secondEntry
      p.copyOutside p.parentFirstOutside p.parentSecondOutside p.parentCallApart
      p.copyFirstOutside p.copyStackOutside p.copyCallApart
  have saved := find_input_registers s
  have vbx : v.regs.rbx = s.regs.rsi := kept.1.trans (abi.2.2.1.trans saved.2.2.2.2.2.1)
  have vbp : v.regs.rbp = s.regs.rdx := kept.2.1.trans (abi.2.2.2.1.trans saved.2.2.2.2.2.2.1)
  have vsp : v.regs.rsp = (findInput s).regs.rsp + 8#64 := kept.2.2.2.2.2.trans abi.2.1
  have stackV : v.regs.rsp - 8#64 = (findInput s).regs.rsp := by rw [vsp]; exact BitVec.add_sub_cancel _ _
  have stackA : a.regs.rsp - 8#64 = (findInput s).regs.rsp := by rw [spA]; exact stackV
  have allFrame : ∀ q, ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q →
      (∀ j < 8, q ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j) →
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q →
      ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
      t.mem.read q = (findInput s).mem.read q := by
    intro q stack away dest1 dest2
    rw [second_copy_final_read s.rip a t q frame2 dest2 (by simpa [stackA] using away)]
    rw [first_copy_final_read s.rip v a q frame1 dest1 (by simpa [stackV] using away)]
    rw [mem, frame q stack]
  refine ⟨u, v, a, t, before ++ later, child, firstTrace, secondTrace, run.append laterRun,
    complete, frame, mem, done1, done2, ct, r14, ?_, ?_, ?_, ?_, chosen, a14, vbx, vbp, abp.trans vbp, vsp, spA.trans vsp, copied1, copied2, frame1, frame2, allFrame⟩
  · exact sp.trans (kept.2.2.2.2.2.trans abi.2.1)
  · exact r12.trans (kept.2.2.1.trans (abi.2.2.2.2.1.trans saved.2.2.2.2.2.2.2.1))
  · exact r13.trans (kept.2.2.2.1.trans (abi.2.2.2.2.2.1.trans saved.2.2.2.2.2.2.2.2.1))
  · exact r15.trans (kept.2.2.2.2.1.trans (abi.2.2.2.2.2.2.2.1.trans saved.2.2.2.2.1))


def tailSP (s : Cpu) : Address := (findInput s).regs.rsp + 8#64
def firstSlot (s : Cpu) : Region := ⟨Discv5.SessionPut.ExpectedX86_64.selectedAddress s, 32⟩
def secondSlot (s : Cpu) : Region := ⟨Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 32#64, 32⟩

structure TerminationPolicy (authority : Discv5.SessionFind.X86_64.Authority)
    (g1 g2 : Discv5.Copy.X86_64.Grants) (stop : Address) (s : Cpu) : Prop where
  stage : StagePolicy authority g1 g2 stop s
  tailCode : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
    ∀ n < Image.x86_64.length, ∀ m < 8,
    s.rip + BitVec.ofNat 64 n ≠
      Discv5.SessionPut.ExpectedX86_64.selectedAddress s + off + BitVec.ofNat 64 m
  tailStack : ∀ k < 64, ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
    tailSP s + BitVec.ofNat 64 k ≠
      Discv5.SessionPut.ExpectedX86_64.selectedAddress s + off + BitVec.ofNat 64 j
  stackLoan : ∀ k < 64,
    ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains (tailSP s + BitVec.ofNat 64 k)
  stackCall : ∀ k < 64, ∀ j < 8,
    tailSP s + BitVec.ofNat 64 k ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j
  stackFirst : ∀ k < 64, ¬(firstSlot s).Contains (tailSP s + BitVec.ofNat 64 k)
  stackSecond : ∀ k < 64, ¬(secondSlot s).Contains (tailSP s + BitVec.ofNat 64 k)
  returnCanonical : canonical ((findInput s).mem.readSize .q (tailSP s + 56#64)) = true
  returnStop : (findInput s).mem.readSize .q (tailSP s + 56#64) = stop

theorem entry_to_return {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : TerminationPolicy authority g1 g2 stop s) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧
      t.regs.rsp = tailSP s + 64#64 ∧
      t.regs.rax = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      t.regs.r15 = (findInput s).mem.readSize .q (tailSP s + 8#64) ∧
      t.regs.r14 = (findInput s).mem.readSize .q (tailSP s + 16#64) ∧
      t.regs.r13 = (findInput s).mem.readSize .q (tailSP s + 24#64) ∧
      t.regs.r12 = (findInput s).mem.readSize .q (tailSP s + 32#64) ∧
      t.regs.rbp = (findInput s).mem.readSize .q (tailSP s + 40#64) ∧
      t.regs.rbx = (findInput s).mem.readSize .q (tailSP s + 48#64) ∧ t.ms = none := by
  obtain ⟨u, v, a, w, before, child, firstTrace, secondTrace, start, findDone, findFrame, findMemory, done1, done2,
    cw, selected, sp, r12, r13, r15, v14, a14, vbx, vbp, abp, vsp, asp, copied1, copied2, frame1, frame2, frame⟩ :=
      selection_to_copies_from_entry p.stage
  have dest1 : Discv5.Copy.X86_64.destination (firstCopyInput s.rip v) = firstSlot s := by
    simp [Discv5.Copy.X86_64.destination, firstCopyInput, firstCopyReady, firstSlot, Regs.set, v14]
  have dest2 : Discv5.Copy.X86_64.destination (secondCopyInput s.rip a) = secondSlot s := by
    simp [Discv5.Copy.X86_64.destination, secondCopyInput, secondCopyReady, secondSlot, Regs.set, a14]
  have reads (k : Nat) (bound : k + 8 ≤ 64) :
      w.mem.readSize .q (tailSP s + BitVec.ofNat 64 k) =
        (findInput s).mem.readSize .q (tailSP s + BitVec.ofNat 64 k) := by
    unfold Mem.readSize
    apply Discv5.IPLAN.X86_64.readN_eq
    intro i hi
    have hi' : i < 8 := by simpa using hi
    have inside : k + i < 64 := by omega
    have stack := p.stackLoan (k + i) inside
    have call := p.stackCall (k + i) inside
    have first := p.stackFirst (k + i) inside
    have second := p.stackSecond (k + i) inside
    apply frame
    · simpa [BitVec.ofNat_add, BitVec.add_assoc] using stack
    · simpa [BitVec.ofNat_add, BitVec.add_assoc] using call
    · simpa [dest1, BitVec.ofNat_add, BitVec.add_assoc] using first
    · simpa [dest2, BitVec.ofNat_add, BitVec.add_assoc] using second
  have stackEq : w.regs.rsp = tailSP s := by simpa [tailSP] using sp
  have tailCode : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ n < Image.x86_64.length, ∀ m < 8,
      s.rip + BitVec.ofNat 64 n ≠ w.regs.r14 + off + BitVec.ofNat 64 m := by
    simpa [selected] using p.tailCode
  have tailStack : ∀ k < 64, ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      w.regs.rsp + BitVec.ofNat 64 k ≠ w.regs.r14 + off + BitVec.ofNat 64 j := by
    simpa [stackEq, selected] using p.tailStack
  have retCan : canonical (w.mem.readSize .q (w.regs.rsp + 56#64)) = true := by
    rw [stackEq, reads 56 (by omega)]
    exact p.returnCanonical
  obtain ⟨t, after, finish, pc, finalSP, result, r15', r14', r13', r12', rbp', rbx', live, tailFrame⟩ :=
    tail_exit cw p.stage.code.away tailCode tailStack retCan
  refine ⟨t, before ++ after, start.append finish, ?_, ?_, result.trans selected, ?_⟩
  · simpa [stackEq, reads 56 (by omega), p.returnStop] using pc
  · simpa [stackEq] using finalSP
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, live⟩
    · simpa [stackEq, reads 8 (by omega)] using r15'
    · simpa [stackEq, reads 16 (by omega)] using r14'
    · simpa [stackEq, reads 24 (by omega)] using r13'
    · simpa [stackEq, reads 32 (by omega)] using r12'
    · simpa [stackEq, reads 40 (by omega)] using rbp'
    · simpa [stackEq, reads 48 (by omega)] using rbx'


def OriginalTailSources (s : Cpu) : List Address :=
  [s.regs.rcx, s.regs.rcx + 8#64, s.regs.r8, s.regs.r8 + 8#64, s.regs.rdi + 24#64]

structure PayloadPolicy (authority : Discv5.SessionFind.X86_64.Authority)
    (g1 g2 : Discv5.Copy.X86_64.Grants) (stop : Address) (s : Cpu) : Prop where
  termination : TerminationPolicy authority g1 g2 stop s
  sourceApart : ∀ src ∈ OriginalTailSources s,
    ∀ i < 8, ∀ off ∈ [72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      src + BitVec.ofNat 64 i ≠
        Discv5.SessionPut.ExpectedX86_64.selectedAddress s + off + BitVec.ofNat 64 j

theorem entry_to_normalized_return {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) :
    ∃ u v a w t events child firstTrace secondTrace,
      Replay s.rip stop s events t ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) u child ∧
      Discv5.SessionFind.X86_64.Frame (findInput s) u.mem ∧ v.mem = u.mem ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput s.rip v) a firstTrace ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput s.rip a) w secondTrace ∧
      t.rip = stop ∧ t.regs.rsp = tailSP s + 64#64 ∧
      t.regs.rax = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧ t.mem = tailMemory w ∧
      w.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      w.regs.r12 = s.regs.rcx ∧ w.regs.r13 = s.regs.r8 ∧ w.regs.r15 = s.regs.rdi ∧
      v.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      a.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      v.regs.rbx = s.regs.rsi ∧ v.regs.rbp = s.regs.rdx ∧ a.regs.rbp = s.regs.rdx ∧
      v.regs.rsp = ((findInput s).regs.rsp + 8#64) ∧ a.regs.rsp = ((findInput s).regs.rsp + 8#64) ∧
      Discv5.Copy.X86_64.readBytes a.mem (firstCopyInput s.rip v).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (firstCopyInput s.rip v).mem
          (firstCopyInput s.rip v).regs.rsi 32) ∧
      Discv5.Copy.X86_64.readBytes w.mem (secondCopyInput s.rip a).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (secondCopyInput s.rip a).mem
          (secondCopyInput s.rip a).regs.rsi 32) ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q →
        a.mem.read q = (firstCopyInput s.rip v).mem.read q) ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
        w.mem.read q = (secondCopyInput s.rip a).mem.read q) ∧
      (∀ q, ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q →
        (∀ j < 8, q ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j) →
        ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q →
        ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
        w.mem.read q = (findInput s).mem.read q) := by
  obtain ⟨u, v, a, w, before, child, firstTrace, secondTrace, run, findDone, findFrame, findMemory, done1, done2,
    cw, selected, sp, r12, r13, r15, v14, a14, vbx, vbp, abp, vsp, asp, copied1, copied2, frame1, frame2, frame⟩ :=
      selection_to_copies_from_entry p.termination.stage
  have dest1 : Discv5.Copy.X86_64.destination (firstCopyInput s.rip v) = firstSlot s := by
    simp [Discv5.Copy.X86_64.destination, firstCopyInput, firstCopyReady, firstSlot, Regs.set, v14]
  have dest2 : Discv5.Copy.X86_64.destination (secondCopyInput s.rip a) = secondSlot s := by
    simp [Discv5.Copy.X86_64.destination, secondCopyInput, secondCopyReady, secondSlot, Regs.set, a14]
  have retRead :
      w.mem.readSize .q (tailSP s + 56#64) =
        (findInput s).mem.readSize .q (tailSP s + 56#64) := by
    unfold Mem.readSize
    apply Discv5.IPLAN.X86_64.readN_eq
    intro i hi
    have hi' : i < 8 := by simpa using hi
    have inside : 56 + i < 64 := by omega
    have stack := p.termination.stackLoan (56 + i) inside
    have call := p.termination.stackCall (56 + i) inside
    have first := p.termination.stackFirst (56 + i) inside
    have second := p.termination.stackSecond (56 + i) inside
    apply frame
    · simpa [BitVec.ofNat_add, BitVec.add_assoc] using stack
    · simpa [BitVec.ofNat_add, BitVec.add_assoc] using call
    · simpa [dest1, BitVec.ofNat_add, BitVec.add_assoc] using first
    · simpa [dest2, BitVec.ofNat_add, BitVec.add_assoc] using second
  have stackEq : w.regs.rsp = tailSP s := by simpa [tailSP] using sp
  have codeApart : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ n < Image.x86_64.length, ∀ m < 8,
      s.rip + BitVec.ofNat 64 n ≠ w.regs.r14 + off + BitVec.ofNat 64 m := by
    simpa [selected] using p.termination.tailCode
  have stackApart : ∀ k < 64, ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      w.regs.rsp + BitVec.ofNat 64 k ≠ w.regs.r14 + off + BitVec.ofNat 64 j := by
    simpa [stackEq, selected] using p.termination.tailStack
  have sourceApart : ∀ src ∈ TailSources w,
      ∀ i < 8, ∀ off ∈ [72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
        src + BitVec.ofNat 64 i ≠ w.regs.r14 + off + BitVec.ofNat 64 j := by
    simpa [TailSources, OriginalTailSources, r12, r13, r15, selected] using p.sourceApart
  have can : canonical (w.mem.readSize .q (w.regs.rsp + 56#64)) = true := by
    rw [stackEq, retRead]
    exact p.termination.returnCanonical
  obtain ⟨t, after, finish, pc, finalSP, result, memory⟩ :=
    normalized_tail_exit cw p.termination.stage.code.away codeApart stackApart sourceApart can
  refine ⟨u, v, a, w, t, before ++ after, child, firstTrace, secondTrace, run.append finish,
    findDone, findFrame, findMemory, done1, done2, ?_, ?_, result.trans selected, memory, selected, r12, r13, r15,
    v14, a14, vbx, vbp, abp, vsp, asp, copied1, copied2, frame1, frame2, frame⟩
  · simpa [stackEq, retRead, p.termination.returnStop] using pc
  · simpa [stackEq] using finalSP

end Discv5.SessionPut.X86_64
