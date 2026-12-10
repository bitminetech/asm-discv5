import Proofs.Discv5SessionPutARM64Image
import Proofs.Discv5SessionFindARM64Run
import Proofs.Discv5CopyARM64Replay
import Equal.Discv5SessionFindARM64
import Equal.Discv5CopyARM64
import Proofs.Discv5SessionPutARM64Selection
import Proofs.Discv5SessionPutReference

namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- The three native call instructions in the candidate linked body. -/
theorem call_decodings :
    decode Image.arm64Words[15]! = some (.bl (-236)) ∧
    decode Image.arm64Words[38]! = some (.bl (-7112)) ∧
    decode Image.arm64Words[42]! = some (.bl (-7128)) := by
  decide +kernel

/-- Both copy sites resolve to the same target; find has its own target. -/
theorem call_displacements (base : BitVec 64) :
    (base + 60#64) + (-236#64) = base - 176#64 ∧
    (base + 152#64) + (-7112#64) = base - 6960#64 ∧
    (base + 168#64) + (-7128#64) = base - 6960#64 := by
  constructor <;> simp only [BitVec.sub_eq_add_neg] <;> bv_omega

/-- The loaded image fetches the three calls at their corresponding sites. -/
theorem call_fetches {base : Address} {mem : Memory} (loaded : ImageLoaded base mem) :
    (program base).fetchMem mem (sitePC base (15 : Site)) = some (.bl (-236)) ∧
    (program base).fetchMem mem (sitePC base (38 : Site)) = some (.bl (-7112)) ∧
    (program base).fetchMem mem (sitePC base (42 : Site)) = some (.bl (-7128)) := by
  have a := fetch_image loaded (15 : Site)
  have b := fetch_image loaded (38 : Site)
  have c := fetch_image loaded (42 : Site)
  have da : instructions[15]! = .bl (-236) := by decide +kernel
  have db : instructions[38]! = .bl (-7112) := by decide +kernel
  have dc : instructions[42]! = .bl (-7128) := by decide +kernel
  exact ⟨da ▸ a, db ▸ b, dc ▸ c⟩

/-- A fetched BL really transfers control and records its return address. -/
theorem replay_branch_link {base stop : Address} {s : State} (offset : BitVec 64)
    (running : s.status = .Running) (outside : s.pc ≠ stop)
    (fetched : (program base).fetchMem s.mem s.pc = some (.bl offset)) :
    Replay base stop s [observe s (.bl offset)]
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + offset)) := by
  apply Replay.next running outside fetched
  exact Replay.done _

/-- Conditional composition at the real find call: the actual fetched BL
enters the separately checked session-find execution. Establishing the entry
contract and reaching this call from the put entry remain caller obligations. -/
theorem find_call_checked {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (15 : Site)) (outside : s.pc ≠ stop)
    (callee : Discv5.SessionFind.ARM64.CheckedCompare)
    (entry : Discv5.SessionFind.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64)))) :
    ∃ t, Replay base stop s [observe s (.bl (-236))]
        ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))) ∧
      Discv5.SessionFind.ARM64.Verified
        ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))) t := by
  have fetched : (program base).fetchMem s.mem s.pc = some (.bl (-236)) := by
    rw [pc]
    exact (call_fetches loaded).1
  obtain ⟨t, result⟩ := Discv5.SessionFind.ARM64.verified callee entry
  exact ⟨t, replay_branch_link (-236#64) running outside fetched, result⟩

/-- The real branch enters `discv5_session_find.equal`; the returned result
is the checked callee's reference result. Reaching the branch and constructing
the callee entry contract remain caller obligations. -/
theorem find_call_equal {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (15 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.SessionFind.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64)))) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
    ∃ t trace, Replay base stop s [observe s (.bl (-236))] linked ∧
      Discv5.SessionFind.ARM64.Completed linked t trace ∧
      t.readReg64 .x0 = Discv5.SessionFind.ARM64.resultAddress linked := by
  dsimp only
  have fetched : (program base).fetchMem s.mem s.pc = some (.bl (-236)) := by
    rw [pc]
    exact (call_fetches loaded).1
  obtain ⟨t, trace, done, _⟩ := ARM64.discv5_session_find.equal.termination _ entry
  exact ⟨t, trace, replay_branch_link (-236#64) running outside fetched, done,
    ARM64.discv5_session_find.equal.reference _ _ _ entry done⟩

/-- The checked find frame preserves caller code outside its stack loan. -/
theorem find_preserves_caller_image {base : Address} {s t : State} {trace : List Discv5.SessionFind.ARM64.Access}
    (loaded : ImageLoaded base s.mem) (entry : Discv5.SessionFind.ARM64.Entry s)
    (done : Discv5.SessionFind.ARM64.Completed s t trace)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬(Discv5.SessionFind.ARM64.stack s).Contains (sitePC base i + BitVec.ofNat 64 j)) :
    ImageLoaded base t.mem := by
  obtain ⟨_, outside, perms⟩ := ARM64.discv5_session_find.equal.memorySafety s t trace entry done
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  refine ⟨aligned, ?_, ?_⟩
  · have same : t.mem.perm = s.mem.perm := funext perms
    simpa [Memory.canExec, Memory.allPerm, same] using executable
  · apply (Discv5.Bucket.ARM64.read32_agrees (before := s.mem) ?_).trans word
    intro j hj
    exact outside _ (separate i j hj)

/-- Checked find preserves the scratch state pointer and all table markers,
including the read permissions used by the subsequent local scan. -/
theorem find_preserves_scan_loans {s t : State} {trace : List Discv5.SessionFind.ARM64.Access}
    (entry : Discv5.SessionFind.ARM64.Entry s) (done : Discv5.SessionFind.ARM64.Completed s t trace)
    (savedContext : s.readReg64 (.gpr 28) + 8#64 = Discv5.SessionFind.ARM64.context s) :
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.mem.canRead (t.readReg64 (.gpr 28) + 8#64) 8 = true ∧
    t.mem.read64 (t.readReg64 (.gpr 28) + 8#64) = s.mem.read64 (Discv5.SessionFind.ARM64.context s) ∧
    (∀ j < 256, t.mem.canRead (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) j + 64#64) 8 = true) ∧
    ∀ j < 256, t.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) j + 64#64) =
      (Discv5.SessionFind.ARM64.slotData s j).marker := by
  have abi := ARM64.discv5_session_find.equal.abi s t trace entry done
  have reg : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := abi.2.2.2 28 (by decide)
  obtain ⟨_, outside, _⟩ := ARM64.discv5_session_find.equal.memorySafety s t trace entry done
  have sameContext (i : Nat) (hi : i < 8) :
      t.mem.cells (Discv5.SessionFind.ARM64.context s + BitVec.ofNat 64 i) =
        s.mem.cells (Discv5.SessionFind.ARM64.context s + BitVec.ofNat 64 i) := by
    apply outside
    exact entry.stackContext _ (Discv5.Bucket.ARM64.offset_in
      (Discv5.SessionFind.ARM64.context_valid entry) hi)
  have contextWord : t.mem.read64 (Discv5.SessionFind.ARM64.context s) =
      s.mem.read64 (Discv5.SessionFind.ARM64.context s) := Discv5.ENREndpoint.ARM64.read64_same _ sameContext
  have sameMarker (j : Nat) (hj : j < 256) (i : Nat) (hi : i < 8) :
      t.mem.cells (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) j + 64#64 + BitVec.ofNat 64 i) =
        s.mem.cells (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) j + 64#64 + BitVec.ofNat 64 i) := by
    apply outside
    exact entry.stackTable _ (Discv5.SessionFind.ARM64.table_span entry hj (off := 64) (w := 8) (by decide) i hi)
  refine ⟨reg, ?_, ?_, ?_, ?_⟩
  · rw [reg,savedContext]
    exact (Discv5.ENREndpoint.ARM64.canRead_same _ _ sameContext).trans entry.contextRead
  · rw [reg,savedContext]; exact contextWord
  · intro j hj
    exact (Discv5.ENREndpoint.ARM64.canRead_same _ _ (sameMarker j hj)).trans (entry.markerRead j hj)
  · intro j hj
    change t.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) j + 64#64) =
      s.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) j + 64#64)
    exact Discv5.ENREndpoint.ARM64.read64_same _ (sameMarker j hj)

/-- A completed checked find can resume the actual caller selection, with
all scan loans derived from the callee's checked ABI and memory frame. -/
theorem find_completed_selection {base stop : Address} {s t : State} {trace : List Discv5.SessionFind.ARM64.Access}
    (loaded : ImageLoaded base s.mem) (entry : Discv5.SessionFind.ARM64.Entry s)
    (done : Discv5.SessionFind.ARM64.Completed s t trace)
    (returnPC : Discv5.SessionFind.ARM64.returnPC s = sitePC base (16 : Site))
    (savedContext : s.readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context s)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬(Discv5.SessionFind.ARM64.stack s).Contains (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop) :
    ∃ events u, Replay base stop t events u ∧ u.pc = sitePC base (35 : Site) ∧
      u.readReg64 (.gpr 23) = (if Discv5.SessionFind.ARM64.resultAddress s = 0#64 then
        scanSlot (Discv5.SessionFind.ARM64.table s)
          (chooseFreeOrOldest (Discv5.SessionFind.ARM64.slotData s) 256 0 0)
        else Discv5.SessionFind.ARM64.resultAddress s) ∧
      u.mem = t.mem ∧ u.status = t.status ∧ u.sp = t.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        u.readReg64 (.gpr r) = t.readReg64 (.gpr r) := by
  have image := find_preserves_caller_image loaded entry done separate
  have loans := find_preserves_scan_loans entry done savedContext
  have result := ARM64.discv5_session_find.equal.reference s t trace entry done
  have tpc : t.pc = sitePC base (16 : Site) := done.2.1.trans returnPC
  have table : t.mem.read64 (t.readReg64 (.gpr 28)+8#64) + 0x30db0#64 = Discv5.SessionFind.ARM64.table s := by
    rw [loans.2.2.1]
    rfl
  have point (j : Nat) : scanSlot (Discv5.SessionFind.ARM64.table s) j =
      Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) j := by
    simp [scanSlot, Discv5.SessionFind.ARM64.slotAddress, Discv5.SessionFind.slotSize, Nat.mul_comm]
  have rd : t.readReg64 .x0 = 0#64 → ∀ j < 256,
      t.mem.canRead (scanSlot (t.mem.read64 (t.readReg64 (.gpr 28)+8#64)+0x30db0#64) j+64#64) 8 = true := by
    intro _ j hj
    rw [table,point]
    exact loans.2.2.2.1 j hj
  have vs : t.readReg64 .x0 = 0#64 → ∀ j < 256,
      t.mem.read64 (scanSlot (t.mem.read64 (t.readReg64 (.gpr 28)+8#64)+0x30db0#64) j+64#64) =
        (Discv5.SessionFind.ARM64.slotData s j).marker := by
    intro _ j hj
    rw [table,point]
    exact loans.2.2.2.2 j hj
  obtain ⟨events,u,run,upc,u23,um,us,usp,kept⟩ := select_after_find
    (Discv5.SessionFind.ARM64.slotData s) image done.2.2 tpc stops (fun _ => loans.2.1) rd vs
  refine ⟨events,u,run,upc,?_,um,us,usp,kept⟩
  simpa only [result, table] using u23

theorem slot_nonzero {s : State} (entry : Discv5.SessionFind.ARM64.Entry s)
    {i : Nat} (hi : i < Discv5.SessionFind.slotCount) :
    Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) i ≠ 0#64 := by
  have c := Discv5.SessionFind.ARM64.table_byte entry (index := i) (off := 0) hi (by decide)
  simp only [BitVec.add_zero] at c
  have nz : (Discv5.SessionFind.ARM64.table s).toNat ≠ 0 := by
    intro h
    apply entry.tableNonzero
    apply BitVec.eq_of_toNat_eq
    simpa using h
  intro h
  unfold Region.Contains Discv5.SessionFind.ARM64.tableLoan at c
  rw [h] at c
  simp only [BitVec.toNat_zero] at c
  omega

theorem exact_selected {s : State} (entry : Discv5.SessionFind.ARM64.Entry s) :
    (if Discv5.SessionFind.ARM64.resultAddress s = 0#64 then
      scanSlot (Discv5.SessionFind.ARM64.table s)
        (chooseFreeOrOldest (Discv5.SessionFind.ARM64.slotData s) 256 0 0)
     else Discv5.SessionFind.ARM64.resultAddress s) =
    scanSlot (Discv5.SessionFind.ARM64.table s)
      (selected (Discv5.SessionFind.ARM64.slotData s)
        (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s)) := by
  have point (i : Nat) : scanSlot (Discv5.SessionFind.ARM64.table s) i =
      Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) i := by
    simp [scanSlot, Discv5.SessionFind.ARM64.slotAddress, Discv5.SessionFind.slotSize, Nat.mul_comm]
  cases h : Discv5.SessionFind.reference (Discv5.SessionFind.ARM64.slotData s)
      (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s) with
  | none => simp [Discv5.SessionFind.ARM64.resultAddress, h, selected, Discv5.SessionFind.slotCount]
  | some i =>
    have bound := search_bound (Discv5.SessionFind.ARM64.slotData s)
      (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s)
      Discv5.SessionFind.slotCount 0 i h
    have nz := slot_nonzero entry (i := i) (by omega)
    simp [Discv5.SessionFind.ARM64.resultAddress, h, selected, nz, point]
/-- The checked lookup and native selection implement the exact local slot reference. -/
theorem find_completed_exact_selection {base stop : Address} {s t : State} {trace : List Discv5.SessionFind.ARM64.Access}
    (loaded : ImageLoaded base s.mem) (entry : Discv5.SessionFind.ARM64.Entry s)
    (done : Discv5.SessionFind.ARM64.Completed s t trace)
    (returnPC : Discv5.SessionFind.ARM64.returnPC s = sitePC base (16 : Site))
    (savedContext : s.readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context s)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬(Discv5.SessionFind.ARM64.stack s).Contains (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop) :
    ∃ events u, Replay base stop t events u ∧ u.pc = sitePC base (35 : Site) ∧
      u.readReg64 (.gpr 23) = scanSlot (Discv5.SessionFind.ARM64.table s)
        (selected (Discv5.SessionFind.ARM64.slotData s)
          (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s)) ∧
      u.mem = t.mem ∧ u.status = t.status ∧ u.sp = t.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        u.readReg64 (.gpr r) = t.readReg64 (.gpr r) := by
  obtain ⟨events,u,run,pc,chosen,mem,status,sp,kept⟩ :=
    find_completed_selection loaded entry done returnPC savedContext separate stops
  exact ⟨events,u,run,pc,chosen.trans (exact_selected entry),mem,status,sp,kept⟩

/-- Checked find execution followed by the actual caller branch. The caller
code must be separate from the callee's stack loan. -/
theorem find_call_and_branch {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (15 : Site)) (outside : s.pc ≠ stop)
    (stop16 : sitePC base (16 : Site) ≠ stop) (stop17 : sitePC base (17 : Site) ≠ stop)
    (entry : Discv5.SessionFind.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬(Discv5.SessionFind.ARM64.stack
        ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64)))).Contains
          (sitePC base i + BitVec.ofNat 64 j)) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
    ∃ t trace u, Replay base stop s [observe s (.bl (-236))] linked ∧
      Discv5.SessionFind.ARM64.Completed linked t trace ∧
      t.readReg64 .x0 = Discv5.SessionFind.ARM64.resultAddress linked ∧
      Replay base stop t [⟨sitePC base (16 : Site),none,none⟩,
        ⟨sitePC base (17 : Site),none,none⟩] u ∧
      u.pc = (if Discv5.SessionFind.ARM64.resultAddress linked = 0#64
        then sitePC base (18 : Site) else sitePC base (35 : Site)) ∧
      u.readReg64 (.gpr 23) = Discv5.SessionFind.ARM64.resultAddress linked := by
  dsimp only
  let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
  obtain ⟨t, trace, branch, done, result⟩ := find_call_equal loaded running pc outside entry
  have ret : Discv5.SessionFind.ARM64.returnPC linked = sitePC base (16 : Site) := by
    simp [linked, Discv5.SessionFind.ARM64.returnPC, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, pc, sitePC]
    bv_omega
  have tpc : t.pc = sitePC base (16 : Site) := done.2.1.trans ret
  have linkedLoaded : ImageLoaded base linked.mem := loaded
  have image := find_preserves_caller_image (s := linked) linkedLoaded entry done separate
  have next := find_result_branch image done.2.2 tpc stop16 stop17
  refine ⟨t, trace, _, branch, done, result, next.1, ?_, ?_⟩
  · exact congrArg (fun v => if v = 0#64 then sitePC base (18 : Site) else sitePC base (35 : Site)) result
  · exact next.2.1.trans result

theorem find_call_and_exact_selection {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (15 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.SessionFind.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (savedContext :
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))).readReg64 (.gpr 28)+8#64 =
      Discv5.SessionFind.ARM64.context ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬(Discv5.SessionFind.ARM64.stack
        ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64)))).Contains
          (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
    ∃ t trace events u, Replay base stop s [observe s (.bl (-236))] linked ∧
      Discv5.SessionFind.ARM64.Completed linked t trace ∧
      Replay base stop t events u ∧ u.pc = sitePC base (35 : Site) ∧
      u.readReg64 (.gpr 23) = scanSlot (Discv5.SessionFind.ARM64.table linked)
        (selected (Discv5.SessionFind.ARM64.slotData linked)
          (Discv5.SessionFind.ARM64.request linked) (Discv5.SessionFind.ARM64.endpointBytes linked)) ∧
      u.mem = t.mem ∧ u.status = t.status ∧ u.sp = t.sp ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        u.readReg64 (.gpr r) = t.readReg64 (.gpr r) := by
  dsimp only
  let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
  obtain ⟨t,trace,branch,done,_⟩ := find_call_equal loaded running pc outside entry
  have ret : Discv5.SessionFind.ARM64.returnPC linked = sitePC base (16 : Site) := by
    simp [linked, Discv5.SessionFind.ARM64.returnPC, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, pc, sitePC]
    bv_omega
  have linkedLoaded : ImageLoaded base linked.mem := loaded
  obtain ⟨events,u,run,upc,chosen,mem,status,sp,kept⟩ :=
    find_completed_exact_selection linkedLoaded entry done ret savedContext separate stops
  exact ⟨t,trace,events,u,branch,done,run,upc,chosen,mem,status,sp,kept⟩

/-- Conditional composition of the first real copy call with the checked
32-byte copy execution and its exact write effect. -/
theorem first_copy_checked {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Cursor (copyTarget base) (sitePC base (39 : Site))
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))) 32) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))
    ∃ t, Replay base stop s [observe s (.bl (-7112))] linked ∧
      Discv5.Copy.ARM64.Replay (copyTarget base) (sitePC base (39 : Site)) linked
        (Discv5.Copy.ARM64.callTrace (copyTarget base) (linked.readReg64 .x0) (linked.readReg64 .x1) 32) t ∧
      t.pc = linked.readReg64 .lr ∧ Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept linked ∧
      t.mem = linked.mem.writeBytes (linked.readReg64 .x0)
        (Discv5.Copy.ARM64.readBytes linked.mem (linked.readReg64 .x1) 32) ∧
      t.readReg64 .x0 = linked.readReg64 .x0 + BitVec.ofNat 64 32 := by
  dsimp only
  have fetched : (program base).fetchMem s.mem s.pc = some (.bl (-7112)) := by
    rw [pc]
    exact (call_fetches loaded).2.1
  have target : ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))).pc = copyTarget base := by
    simp only [State.setPC, pc, sitePC, copyTarget]
    bv_omega
  obtain ⟨t, run, ret, kept, mem, dst⟩ := Discv5.Copy.ARM64.wholeCall entry target
  exact ⟨t, replay_branch_link (-7112#64) running outside fetched, run, ret, kept, mem, dst⟩

/-- First copy BL composed with the actual `discv5_copy.equal` contract. -/
theorem first_copy_equal {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64)))) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))
    ∃ t trace, Replay base stop s [observe s (.bl (-7112))] linked ∧
      Discv5.Copy.ARM64.Completed linked t trace ∧
      Discv5.Copy.ARM64.destination t = Discv5.Copy.ARM64.destination linked + BitVec.ofNat 64 (Discv5.Copy.ARM64.size linked) ∧
      Discv5.Copy.ARM64.readBytes t.mem (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes linked.mem (Discv5.Copy.ARM64.source linked) (Discv5.Copy.ARM64.size linked)) := by
  dsimp only
  have fetched : (program base).fetchMem s.mem s.pc = some (.bl (-7112)) := by
    rw [pc]
    exact (call_fetches loaded).2.1
  obtain ⟨t, trace, done, _⟩ := ARM64.discv5_copy.equal.termination _ entry
  obtain ⟨dest, bytes⟩ := ARM64.discv5_copy.equal.reference _ _ _ entry done
  exact ⟨t, trace, replay_branch_link (-7112#64) running outside fetched, done, dest, bytes⟩

/-- Second copy BL composed with the actual `discv5_copy.equal` contract. -/
theorem second_copy_equal {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (42 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64)))) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))
    ∃ t trace, Replay base stop s [observe s (.bl (-7128))] linked ∧
      Discv5.Copy.ARM64.Completed linked t trace ∧
      Discv5.Copy.ARM64.destination t = Discv5.Copy.ARM64.destination linked + BitVec.ofNat 64 (Discv5.Copy.ARM64.size linked) ∧
      Discv5.Copy.ARM64.readBytes t.mem (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes linked.mem (Discv5.Copy.ARM64.source linked) (Discv5.Copy.ARM64.size linked)) := by
  dsimp only
  have fetched : (program base).fetchMem s.mem s.pc = some (.bl (-7128)) := by
    rw [pc]
    exact (call_fetches loaded).2.2
  obtain ⟨t, trace, done, _⟩ := ARM64.discv5_copy.equal.termination _ entry
  obtain ⟨dest, bytes⟩ := ARM64.discv5_copy.equal.reference _ _ _ entry done
  exact ⟨t, trace, replay_branch_link (-7128#64) running outside fetched, done, dest, bytes⟩


/-- Conditional composition of the second real copy call with the checked
32-byte copy execution and its exact write effect. -/
theorem second_copy_checked {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (42 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Cursor (copyTarget base) (sitePC base (43 : Site))
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))) 32) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))
    ∃ t, Replay base stop s [observe s (.bl (-7128))] linked ∧
      Discv5.Copy.ARM64.Replay (copyTarget base) (sitePC base (43 : Site)) linked
        (Discv5.Copy.ARM64.callTrace (copyTarget base) (linked.readReg64 .x0) (linked.readReg64 .x1) 32) t ∧
      t.pc = linked.readReg64 .lr ∧ Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept linked ∧
      t.mem = linked.mem.writeBytes (linked.readReg64 .x0)
        (Discv5.Copy.ARM64.readBytes linked.mem (linked.readReg64 .x1) 32) ∧
      t.readReg64 .x0 = linked.readReg64 .x0 + BitVec.ofNat 64 32 := by
  dsimp only
  have fetched : (program base).fetchMem s.mem s.pc = some (.bl (-7128)) := by
    rw [pc]
    exact (call_fetches loaded).2.2
  have target : ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))).pc = copyTarget base := by
    simp only [State.setPC, pc, sitePC, copyTarget]
    bv_omega
  obtain ⟨t, run, ret, kept, mem, dst⟩ := Discv5.Copy.ARM64.wholeCall entry target
  exact ⟨t, replay_branch_link (-7128#64) running outside fetched, run, ret, kept, mem, dst⟩

theorem find_observe_pc (s : State) (i : Instr) : (Discv5.SessionFind.ARM64.observe s i).pc = s.pc := by
  cases i <;> simp [Discv5.SessionFind.ARM64.observe, Discv5.Bucket.ARM64.observe] <;> repeat split <;> simp_all

theorem lift_find {base stop fb fs : Address} {s t : State} {trace : List Access}
    (run : Discv5.SessionFind.ARM64.Replay fb fs s trace t)
    (outside : ∀ e ∈ trace, e.pc ≠ stop) :
    ∃ events, Replay base stop s events t := by
  induction run with
  | done => exact ⟨[], .done _⟩
  | @next s t i trace running inside fetched rest ih =>
    have ne : s.pc ≠ stop := by
      have h := outside (Discv5.SessionFind.ARM64.observe s i) (by simp)
      simpa only [find_observe_pc] using h
    have tail : ∀ e ∈ trace, e.pc ≠ stop := by
      intro e he
      exact outside e (by simp [he])
    obtain ⟨events, replay⟩ := ih tail
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.SessionFind.ARM64.program, Program.fetchMem, Program.externAt?, Program.ofWords] using fetched
    have eval : (program base).evalInst i s = (Discv5.SessionFind.ARM64.program fb).evalInst i s := by
      rfl
    exact ⟨observe s i :: events, .next running ne fetch (by simpa only [eval] using replay)⟩

theorem find_trace_outside {s t : State} {trace : List Access}
    (entry : Discv5.SessionFind.ARM64.Entry s)
    (done : Discv5.SessionFind.ARM64.Completed s t trace)
    (outside : ¬ Discv5.SessionFind.ARM64.CodeRegion s stop) :
    ∀ e ∈ trace, e.pc ≠ stop := by
  intro e mem eq
  have granted := (ARM64.discv5_session_find.equal.memorySafety s t trace entry done).1 e mem
  have code := granted.1 0 (by decide)
  simp only [BitVec.add_zero] at code
  rw [eq] at code
  exact outside code

theorem find_call_replay_exact_selection {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (15 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.SessionFind.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (savedContext :
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))).readReg64 (.gpr 28)+8#64 =
      Discv5.SessionFind.ARM64.context ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬(Discv5.SessionFind.ARM64.stack
        ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64)))).Contains
          (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (calleeStop : ¬ Discv5.SessionFind.ARM64.CodeRegion
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))) stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
    ∃ events u, Replay base stop s events u ∧ u.pc = sitePC base (35 : Site) ∧
      u.readReg64 (.gpr 23) = scanSlot (Discv5.SessionFind.ARM64.table linked)
        (selected (Discv5.SessionFind.ARM64.slotData linked)
          (Discv5.SessionFind.ARM64.request linked) (Discv5.SessionFind.ARM64.endpointBytes linked)) := by
  dsimp only
  obtain ⟨t,trace,events,u,branch,done,run,upc,chosen,_⟩ :=
    find_call_and_exact_selection loaded running pc outside entry savedContext separate stops
  obtain ⟨inner, lifted⟩ := lift_find done.1 (find_trace_outside entry done calleeStop)
  exact ⟨_ ,u, Replay.append (Replay.append branch lifted) run, upc, chosen⟩

open Discv5.Model.NodeCount.ARM64 (writeAt eval_move eval_constant write_same write_other)

theorem prepare_first_copy {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (35 : Site))
    (stops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (38 : Site) ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) ∧
      t.readReg64 .x1 = s.readReg64 (.gpr 19) ∧ t.readReg64 .x2 = 32#64 ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let a : Instr := .logicalShift .W64 .ORR .x0 .xzr (.gpr 23) .LSL 0
  let b : Instr := .logicalShift .W64 .ORR .x1 .xzr (.gpr 19) .LSL 0
  let c : Instr := .moveWide .W64 .MOVZ .x2 32 0
  let u := (program base).evalInst a s
  let v := (program base).evalInst b u
  let t := (program base).evalInst c v
  have deca : instructions[35]! = a := by decide +kernel
  have decb : instructions[36]! = b := by decide +kernel
  have decc : instructions[37]! = c := by decide +kernel
  have f1 : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [deca] using fetch_image loaded (35 : Site)
  have ea : u = writeAt s 0 (s.readReg64 (.gpr 23)) (s.pc+4#64) := eval_move s 0 23 (by decide)
  have eb : v = writeAt u 1 (u.readReg64 (.gpr 19)) (u.pc+4#64) := eval_move u 1 19 (by decide)
  have ec : t = writeAt v 2 32#64 (v.pc+4#64) := eval_constant v 2 32 (by decide)
  have uf : u.pc = sitePC base (36 : Site) ∧ u.mem = s.mem ∧ u.status = s.status := by
    rw [ea]; simp [writeAt, State.setPC, State.writeReg64,pc,sitePC]; bv_omega
  have vf : v.pc = sitePC base (37 : Site) ∧ v.mem = s.mem ∧ v.status = s.status := by
    rw [eb]; simp [writeAt, State.setPC, State.writeReg64,uf,sitePC]; bv_omega
  have f2 : (program base).fetchMem u.mem u.pc = some b := by rw [uf.1,uf.2.1]; simpa only [decb] using fetch_image loaded (36 : Site)
  have f3 : (program base).fetchMem v.mem v.pc = some c := by rw [vf.1,vf.2.1]; simpa only [decc] using fetch_image loaded (37 : Site)
  have run : Replay base stop s [observe s a,observe u b,observe v c] t :=
    .next running (pc ▸ stops 35 (by decide) (by decide)) f1
      (.next (uf.2.2.trans running) (uf.1 ▸ stops 36 (by decide) (by decide)) f2
        (.next (vf.2.2.trans running) (vf.1 ▸ stops 37 (by decide) (by decide)) f3 (.done _)))
  refine ⟨_,t,run,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ec]; simp [writeAt, State.setPC, State.writeReg64,vf,sitePC]; bv_omega
  · change t.readReg64 (.gpr 0) = _
    rw [ec, write_other v 2 0 _ _ (by decide), eb,
      write_other u 1 0 _ _ (by decide), ea, write_same s 0 _ _ (by decide)]
  · change t.readReg64 (.gpr 1) = _
    rw [ec, write_other v 2 1 _ _ (by decide), eb, write_same u 1 _ _ (by decide),
      ea, write_other s 0 19 _ _ (by decide)]
  · change t.readReg64 (.gpr 2) = _
    rw [ec, write_same v 2 _ _ (by decide)]
  · rw [ec]; simpa [writeAt, State.setPC, State.writeReg64] using vf.2.1
  · rw [ec,eb,ea]; rfl
  · rw [ec]; simpa [writeAt, State.setPC, State.writeReg64] using vf.2.2
  · intro r h0 h1 h2
    rw [ec, write_other v 2 r _ _ h2, eb, write_other u 1 r _ _ h1,
      ea, write_other s 0 r _ _ h0]


theorem find_call_replay_prepare_copy {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (15 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.SessionFind.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (savedContext :
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))).readReg64 (.gpr 28)+8#64 =
      Discv5.SessionFind.ARM64.context ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬(Discv5.SessionFind.ARM64.stack
        ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64)))).Contains
          (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (copyStops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop)
    (calleeStop : ¬ Discv5.SessionFind.ARM64.CodeRegion
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))) stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
    ∃ events u, Replay base stop s events u ∧ u.pc = sitePC base (38 : Site) ∧
      u.readReg64 .x0 = scanSlot (Discv5.SessionFind.ARM64.table linked)
        (selected (Discv5.SessionFind.ARM64.slotData linked)
          (Discv5.SessionFind.ARM64.request linked) (Discv5.SessionFind.ARM64.endpointBytes linked)) ∧
      u.readReg64 .x2 = 32#64 ∧ u.readReg64 .x1 = linked.readReg64 (.gpr 19) ∧
      ImageLoaded base u.mem ∧ u.status = .Running ∧
      u.readReg64 (.gpr 23) = scanSlot (Discv5.SessionFind.ARM64.table linked)
        (selected (Discv5.SessionFind.ARM64.slotData linked)
          (Discv5.SessionFind.ARM64.request linked) (Discv5.SessionFind.ARM64.endpointBytes linked)) ∧
      u.readReg64 (.gpr 20) = linked.readReg64 (.gpr 20) := by
  dsimp only
  let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
  obtain ⟨t,trace,events,u,branch,done,run,upc,chosen,umem,ustatus,_,kept⟩ :=
    find_call_and_exact_selection loaded running pc outside entry savedContext separate stops
  obtain ⟨inner, lifted⟩ := lift_find done.1 (find_trace_outside entry done calleeStop)
  have linkedLoaded : ImageLoaded base linked.mem := loaded
  have image := find_preserves_caller_image linkedLoaded entry done separate
  have uimage : ImageLoaded base u.mem := umem ▸ image
  have urun : u.status = .Running := ustatus.trans done.2.2
  obtain ⟨tail,v,prep,vpc,x0,x1,x2,vmem,_,vstatus,prepKept⟩ := prepare_first_copy uimage urun upc copyStops
  have abi := ARM64.discv5_session_find.equal.abi linked t trace entry done
  have source : u.readReg64 (.gpr 19) = linked.readReg64 (.gpr 19) :=
    (kept 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (abi.2.2.2 19 (by decide))
  have endpoint : u.readReg64 (.gpr 20) = linked.readReg64 (.gpr 20) :=
    (kept 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (abi.2.2.2 20 (by decide))
  exact ⟨_,v,Replay.append (Replay.append (Replay.append branch lifted) run) prep,
    vpc,x0.trans chosen,x2,x1.trans source,vmem ▸ uimage,vstatus.trans urun,
    (prepKept 23 (by decide) (by decide) (by decide)).trans chosen,
    (prepKept 20 (by decide) (by decide) (by decide)).trans endpoint⟩

theorem copy_observe_pc (s : State) (i : Instr) : (Discv5.Copy.ARM64.observe s i).pc = s.pc := by
  unfold Discv5.Copy.ARM64.observe
  repeat split <;> rfl

theorem lift_copy {base stop cb cs : Address} {s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay cb cs s trace t)
    (outside : ∀ e ∈ trace, e.pc ≠ stop)
    (allowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions) :
    ∃ events, Replay base stop s events t := by
  induction run with
  | done => exact ⟨[], .done _⟩
  | @next s t i trace running inside fetched rest ih =>
    have ne : s.pc ≠ stop := by
      have h := outside (Discv5.Copy.ARM64.observe s i) (by simp)
      simpa only [copy_observe_pc] using h
    have tail : ∀ e ∈ trace, e.pc ≠ stop := by
      intro e he
      exact outside e (by simp [he])
    have tailAllowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
      intro e he
      exact allowed e (by simp [he])
    obtain ⟨events, replay⟩ := ih tail tailAllowed
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Copy.ARM64.program, Program.fetchMem, Program.externAt?, Program.ofWords] using fetched
    have inst := allowed (Discv5.Copy.ARM64.observe s i) (by simp)
    have instEq : (Discv5.Copy.ARM64.observe s i).instruction = i := by
      unfold Discv5.Copy.ARM64.observe
      repeat split <;> rfl
    rw [instEq] at inst
    have eval : (program base).evalInst i s = (Discv5.Copy.ARM64.program cb).evalInst i s := by
      simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inst
      rcases inst with h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> rfl
    exact ⟨observe s i :: events, .next running ne fetch (by simpa only [eval] using replay)⟩

theorem copy_trace_outside {s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (done : Discv5.Copy.ARM64.Completed s t trace)
    (outside : ¬ Discv5.Copy.ARM64.Within s.pc 48 stop) : ∀ e ∈ trace, e.pc ≠ stop := by
  intro e mem eq
  have granted := (ARM64.discv5_copy.equal.memorySafety s t trace entry done).1 e mem
  have code := (granted.2.1 0 (by decide)).1
  simp only [BitVec.add_zero] at code
  rw [eq] at code
  exact outside code

theorem first_copy_replay_equal {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
    (calleeStop : ¬ Discv5.Copy.ARM64.Within
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))).pc 48 stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))
    ∃ t events, Replay base stop s events t ∧
      t.pc = Discv5.Copy.ARM64.continuation linked ∧ t.status = .Running ∧
      Discv5.Copy.ARM64.destination t = Discv5.Copy.ARM64.destination linked + BitVec.ofNat 64 (Discv5.Copy.ARM64.size linked) ∧
      Discv5.Copy.ARM64.readBytes t.mem (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes linked.mem (Discv5.Copy.ARM64.source linked) (Discv5.Copy.ARM64.size linked)) ∧
      Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept linked ∧
      (∀ a, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) a →
        t.mem.cells a = linked.mem.cells a) ∧
      ∀ a, t.mem.perm a = linked.mem.perm a := by
  dsimp only
  obtain ⟨t,trace,branch,done,dest,bytes⟩ := first_copy_equal loaded running pc outside entry
  have allowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
    intro e mem
    exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ entry done).1 e mem).1
  obtain ⟨events, run⟩ := lift_copy done.1 (copy_trace_outside entry done calleeStop) allowed
  have abi := ARM64.discv5_copy.equal.abi _ _ _ entry done
  have safety := ARM64.discv5_copy.equal.memorySafety _ _ _ entry done
  exact ⟨t,_,Replay.append branch run,done.2.1,done.2.2,dest,bytes,abi.2,safety.2.1,safety.2.2⟩

theorem second_copy_replay_equal {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (42 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))))
    (calleeStop : ¬ Discv5.Copy.ARM64.Within
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))).pc 48 stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))
    ∃ t events, Replay base stop s events t ∧
      t.pc = Discv5.Copy.ARM64.continuation linked ∧ t.status = .Running ∧
      Discv5.Copy.ARM64.destination t = Discv5.Copy.ARM64.destination linked + BitVec.ofNat 64 (Discv5.Copy.ARM64.size linked) ∧
      Discv5.Copy.ARM64.readBytes t.mem (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes linked.mem (Discv5.Copy.ARM64.source linked) (Discv5.Copy.ARM64.size linked)) ∧
      Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept linked ∧
      (∀ a, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) a →
        t.mem.cells a = linked.mem.cells a) ∧
      ∀ a, t.mem.perm a = linked.mem.perm a := by
  dsimp only
  obtain ⟨t,trace,branch,done,dest,bytes⟩ := second_copy_equal loaded running pc outside entry
  have allowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
    intro e mem
    exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ entry done).1 e mem).1
  obtain ⟨events, run⟩ := lift_copy done.1 (copy_trace_outside entry done calleeStop) allowed
  have abi := ARM64.discv5_copy.equal.abi _ _ _ entry done
  have safety := ARM64.discv5_copy.equal.memorySafety _ _ _ entry done
  exact ⟨t,_,Replay.append branch run,done.2.1,done.2.2,dest,bytes,abi.2,safety.2.1,safety.2.2⟩

theorem find_through_first_copy {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (15 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.SessionFind.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (savedContext :
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))).readReg64 (.gpr 28)+8#64 =
      Discv5.SessionFind.ARM64.context ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬(Discv5.SessionFind.ARM64.stack
        ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64)))).Contains
          (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (copyStops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop)
    (calleeStop : ¬ Discv5.SessionFind.ARM64.CodeRegion
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))) stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
    ∃ events v, Replay base stop s events v ∧ v.pc = sitePC base (38 : Site) ∧
      v.readReg64 .x0 = scanSlot (Discv5.SessionFind.ARM64.table linked)
        (selected (Discv5.SessionFind.ARM64.slotData linked)
          (Discv5.SessionFind.ARM64.request linked) (Discv5.SessionFind.ARM64.endpointBytes linked)) ∧
      v.readReg64 .x1 = linked.readReg64 (.gpr 19) ∧ v.readReg64 .x2 = 32#64 ∧
      let call := (v.writeReg64 .lr (v.pc + 4#64)).setPC (v.pc + (-7112#64))
      Discv5.Copy.ARM64.Entry call → ¬Discv5.Copy.ARM64.Within call.pc 48 stop →
      v.pc ≠ stop → ∃ full u, Replay base stop s full u ∧
        Discv5.Copy.ARM64.readBytes u.mem (Discv5.Copy.ARM64.destination call) (Discv5.Copy.ARM64.size call) =
          Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes call.mem (Discv5.Copy.ARM64.source call) (Discv5.Copy.ARM64.size call)) := by
  dsimp only
  obtain ⟨events,v,replay,vpc,dst,size,src,image,status,_,_⟩ :=
    find_call_replay_prepare_copy loaded running pc outside entry savedContext separate stops copyStops calleeStop
  refine ⟨events,v,replay,vpc,dst,src,size,?_⟩
  intro copyEntry copyOutside callOutside
  obtain ⟨u,tail,call,_,_,_,bytes,_⟩ := first_copy_replay_equal image status vpc callOutside copyEntry copyOutside
  exact ⟨_,u,Replay.append replay call,bytes⟩

open Discv5.Model.NodeCount.ARM64 (eval_add)

theorem prepare_second_copy {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (39 : Site))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (42 : Site) ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) + 32#64 ∧
      t.readReg64 .x1 = s.readReg64 (.gpr 20) ∧ t.readReg64 .x2 = 32#64 ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  let a : Instr := .addSubImm .W64 .ADD .x0 (.gpr 23) 32 false
  let b : Instr := .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0
  let c : Instr := .moveWide .W64 .MOVZ .x2 32 0
  let u := (program base).evalInst a s
  let v := (program base).evalInst b u
  let t := (program base).evalInst c v
  have deca : instructions[39]! = a := by decide +kernel
  have decb : instructions[40]! = b := by decide +kernel
  have decc : instructions[41]! = c := by decide +kernel
  have f1 : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [deca] using fetch_image loaded (39 : Site)
  have ea : u = writeAt s 0 (s.readReg64 (.gpr 23) + 32#64) (s.pc+4#64) := eval_add s 0 23 32 (by decide)
  have eb : v = writeAt u 1 (u.readReg64 (.gpr 20)) (u.pc+4#64) := eval_move u 1 20 (by decide)
  have ec : t = writeAt v 2 32#64 (v.pc+4#64) := eval_constant v 2 32 (by decide)
  have uf : u.pc = sitePC base (40 : Site) ∧ u.mem = s.mem ∧ u.status = s.status := by
    rw [ea]; simp [writeAt, State.setPC, State.writeReg64,pc,sitePC]; bv_omega
  have vf : v.pc = sitePC base (41 : Site) ∧ v.mem = s.mem ∧ v.status = s.status := by
    rw [eb]; simp [writeAt, State.setPC, State.writeReg64,uf,sitePC]; bv_omega
  have f2 : (program base).fetchMem u.mem u.pc = some b := by rw [uf.1,uf.2.1]; simpa only [decb] using fetch_image loaded (40 : Site)
  have f3 : (program base).fetchMem v.mem v.pc = some c := by rw [vf.1,vf.2.1]; simpa only [decc] using fetch_image loaded (41 : Site)
  have run : Replay base stop s [observe s a,observe u b,observe v c] t :=
    .next running (pc ▸ stops 39 (by decide) (by decide)) f1
      (.next (uf.2.2.trans running) (uf.1 ▸ stops 40 (by decide) (by decide)) f2
        (.next (vf.2.2.trans running) (vf.1 ▸ stops 41 (by decide) (by decide)) f3 (.done _)))
  refine ⟨_,t,run,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ec]; simp [writeAt, State.setPC, State.writeReg64,vf,sitePC]; bv_omega
  · change t.readReg64 (.gpr 0) = _
    rw [ec, write_other v 2 0 _ _ (by decide), eb,
      write_other u 1 0 _ _ (by decide), ea, write_same s 0 _ _ (by decide)]
  · change t.readReg64 (.gpr 1) = _
    rw [ec, write_other v 2 1 _ _ (by decide), eb, write_same u 1 _ _ (by decide),
      ea, write_other s 0 20 _ _ (by decide)]
  · change t.readReg64 (.gpr 2) = _
    rw [ec, write_same v 2 _ _ (by decide)]
  · rw [ec]; simpa [writeAt, State.setPC, State.writeReg64] using vf.2.1
  · rw [ec,eb,ea]; rfl
  · rw [ec]; simpa [writeAt, State.setPC, State.writeReg64] using vf.2.2


theorem copied_image {base : Address} {s t : State} {dst : Address} {size : Nat}
    (loaded : ImageLoaded base s.mem)
    (frame : ∀ a, ¬Discv5.Copy.ARM64.Within dst size a → t.mem.cells a = s.mem.cells a)
    (perms : ∀ a, t.mem.perm a = s.mem.perm a)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Copy.ARM64.Within dst size (sitePC base i + BitVec.ofNat 64 j)) :
    ImageLoaded base t.mem := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  refine ⟨aligned, ?_, ?_⟩
  · have same : t.mem.perm = s.mem.perm := funext perms
    simpa [Memory.canExec, Memory.allPerm, same] using executable
  · apply (Discv5.Bucket.ARM64.read32_agrees (before := s.mem) ?_).trans word
    intro j hj
    exact frame _ (separate i j hj)

theorem copy_kept_reg {s t : State} (kept : Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept s)
    (r : BitVec 5) (nonzero : r ≠ 0#5) (nonone : r ≠ 1#5) (nontwo : r ≠ 2#5) (nonthree : r ≠ 3#5) :
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have h := congrArg (fun q : State => q.readReg64 (.gpr r)) kept
  simpa [Discv5.Copy.ARM64.kept, State.readReg64, RegFile.read, nonzero, nonone, nontwo, nonthree] using h

theorem first_copy_then_second_setup {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
    (calleeStop : ¬ Discv5.Copy.ARM64.Within
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))).pc 48 stop)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Copy.ARM64.Within
        (Discv5.Copy.ARM64.destination ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
        (Discv5.Copy.ARM64.size ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
        (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))
    ∃ t events, Replay base stop s events t ∧ t.pc = sitePC base (42 : Site) ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) + 32#64 ∧
      t.readReg64 .x1 = s.readReg64 (.gpr 20) ∧ t.readReg64 .x2 = 32#64 ∧
      Discv5.Copy.ARM64.readBytes t.mem (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes linked.mem (Discv5.Copy.ARM64.source linked) (Discv5.Copy.ARM64.size linked)) ∧
      ImageLoaded base t.mem ∧ t.status = .Running := by
  dsimp only
  let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))
  obtain ⟨u,trace,run,ret,status,_,bytes,kept,frame,perms⟩ := first_copy_replay_equal loaded running pc outside entry calleeStop
  have retpc : u.pc = sitePC base (39 : Site) := by
    rw [ret]
    simp [Discv5.Copy.ARM64.continuation, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, pc, sitePC]
    bv_omega
  have image : ImageLoaded base u.mem := copied_image loaded frame perms separate
  have r23 : u.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
    have h := copy_kept_reg kept 23 (by decide) (by decide) (by decide) (by decide)
    simpa [linked, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h
  have r20 : u.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) := by
    have h := copy_kept_reg kept 20 (by decide) (by decide) (by decide) (by decide)
    simpa [linked, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using h
  obtain ⟨tail,v,prep,vpc,x0,x1,x2,mem,_,vstatus⟩ := prepare_second_copy image status retpc stops
  exact ⟨v,_,Replay.append run prep,vpc,x0.trans (congrArg (fun q => q+32#64) r23),x1.trans r20,x2,by simpa [mem] using bytes,mem ▸ image,vstatus.trans status⟩

theorem first_through_second_copy {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
    (calleeStop : ¬ Discv5.Copy.ARM64.Within
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))).pc 48 stop)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Copy.ARM64.Within
        (Discv5.Copy.ARM64.destination ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
        (Discv5.Copy.ARM64.size ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
        (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ events v, Replay base stop s events v ∧ v.pc = sitePC base (42 : Site) ∧
      v.readReg64 .x0 = s.readReg64 (.gpr 23) + 32#64 ∧
      v.readReg64 .x1 = s.readReg64 (.gpr 20) ∧ v.readReg64 .x2 = 32#64 ∧
      let call := (v.writeReg64 .lr (v.pc + 4#64)).setPC (v.pc + (-7128#64))
      Discv5.Copy.ARM64.Entry call → ¬Discv5.Copy.ARM64.Within call.pc 48 stop →
      v.pc ≠ stop → ∃ full u, Replay base stop s full u ∧
        Discv5.Copy.ARM64.readBytes u.mem (Discv5.Copy.ARM64.destination call) (Discv5.Copy.ARM64.size call) =
          Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes call.mem (Discv5.Copy.ARM64.source call) (Discv5.Copy.ARM64.size call)) := by
  dsimp only
  obtain ⟨v,events,replay,vpc,dst,src,size,_,image,status⟩ :=
    first_copy_then_second_setup loaded running pc outside entry calleeStop separate stops
  refine ⟨events,v,replay,vpc,dst,src,size,?_⟩
  intro copyEntry copyOutside callOutside
  obtain ⟨u,tail,call,_,_,_,bytes,_⟩ := second_copy_replay_equal image status vpc callOutside copyEntry copyOutside
  exact ⟨_,u,Replay.append replay call,bytes⟩

theorem find_through_both_copies {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (15 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.SessionFind.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (savedContext :
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))).readReg64 (.gpr 28)+8#64 =
      Discv5.SessionFind.ARM64.context ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬(Discv5.SessionFind.ARM64.stack
        ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64)))).Contains
          (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (copyStops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop)
    (calleeStop : ¬ Discv5.SessionFind.ARM64.CodeRegion
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))) stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
    ∃ events v, Replay base stop s events v ∧ v.pc = sitePC base (38 : Site) ∧
      let first := (v.writeReg64 .lr (v.pc + 4#64)).setPC (v.pc + (-7112#64))
      Discv5.Copy.ARM64.Entry first → ¬Discv5.Copy.ARM64.Within first.pc 48 stop →
      v.pc ≠ stop →
      (∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within
        (Discv5.Copy.ARM64.destination first) (Discv5.Copy.ARM64.size first)
        (sitePC base i + BitVec.ofNat 64 j)) →
      (∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) →
      ∃ midEvents w, Replay base stop s midEvents w ∧ w.pc = sitePC base (42 : Site) ∧
        w.readReg64 .x0 = scanSlot (Discv5.SessionFind.ARM64.table linked)
          (selected (Discv5.SessionFind.ARM64.slotData linked)
            (Discv5.SessionFind.ARM64.request linked) (Discv5.SessionFind.ARM64.endpointBytes linked)) + 32#64 ∧
        w.readReg64 .x1 = linked.readReg64 (.gpr 20) ∧ w.readReg64 .x2 = 32#64 ∧
        let second := (w.writeReg64 .lr (w.pc + 4#64)).setPC (w.pc + (-7128#64))
        Discv5.Copy.ARM64.Entry second → ¬Discv5.Copy.ARM64.Within second.pc 48 stop → w.pc ≠ stop →
        ∃ full u, Replay base stop s full u ∧
          Discv5.Copy.ARM64.readBytes u.mem (Discv5.Copy.ARM64.destination second) (Discv5.Copy.ARM64.size second) =
            Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes second.mem (Discv5.Copy.ARM64.source second) (Discv5.Copy.ARM64.size second)) := by
  dsimp only
  obtain ⟨events,v,replay,vpc,_,_,_,image,status,slot,endpoint⟩ :=
    find_call_replay_prepare_copy loaded running pc outside entry savedContext separate stops copyStops calleeStop
  refine ⟨events,v,replay,vpc,?_⟩
  intro firstEntry firstOutside firstCallOutside firstSeparate nextStops
  obtain ⟨tail,w,run,wpc,dest,src,size,next⟩ :=
    first_through_second_copy image status vpc firstCallOutside firstEntry firstOutside firstSeparate nextStops
  refine ⟨_,w,Replay.append replay run,wpc,?_,src.trans endpoint,size,?_⟩
  · exact dest.trans (congrArg (fun q => q + 32#64) slot)
  · intro secondEntry secondOutside secondCallOutside
    obtain ⟨last,u,lastRun,bytes⟩ := next secondEntry secondOutside secondCallOutside
    exact ⟨_,u,Replay.append replay lastRun,bytes⟩

end Discv5.SessionPut.ARM64
