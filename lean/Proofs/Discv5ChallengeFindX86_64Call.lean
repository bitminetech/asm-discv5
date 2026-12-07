import Proofs.Discv5ChallengeFindX86_64Step
import Proofs.Discv5ChallengeFindX86_64Loans
import Proofs.Discv5ByteEqualX86_64Replay

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less call_effect read_write_word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option Elab.async false

abbrev CheckedCompare := Discv5.Requirements.ByteEqual.X86_64.Expected
abbrev CalleeSite := Fin 14
abbrev DataRead := Discv5.Model.ByteEqual.X86_64.DataRead

def readAddress : DataRead → Address × Nat
  | .inputByte addr => (addr, 1)
  | .returnWord addr => (addr, 8)

private def readsAt (i : CalleeSite) : Bool :=
  (i.val == 4) || (i.val == 5) || (i.val == 13)

def blend (base : Address) : List CalleeSite → List DataRead → List Access
  | [], _ => []
  | i :: more, reads =>
    let addr := Discv5.Model.ByteEqual.X86_64.sitePC base i
    let width := (Discv5.Model.ByteEqual.X86_64.instructionAt i).len
    if readsAt i then
      ⟨addr, width, reads.head?.map readAddress, none⟩ :: blend base more reads.tail
    else ⟨addr, width, none, none⟩ :: blend base more reads

def compareEvents (base left right stk : Address) : List Access :=
  blend (target base) (Discv5.Model.ByteEqual.X86_64.callSites 32)
    (Discv5.Model.ByteEqual.X86_64.expectedReads left right stk 32)

private theorem callee_shape (s : Cpu) (i : CalleeSite) :
    let inst := Discv5.Model.ByteEqual.X86_64.instructionAt i
    let read := Discv5.Model.ByteEqual.X86_64.dataRead s i
    (observe s inst = ⟨s.rip, inst.len, read.map readAddress, none⟩) ∧
      read.isSome = readsAt i := by
  have finite : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 := by omega
  rcases finite with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals
    have slot (n : Nat) (h : i.val = n) : i = ⟨n, h ▸ i.isLt⟩ := Fin.ext h
    rw [slot _ eq]
    exact ⟨rfl, rfl⟩

private theorem siteBytes_in (initial : Cpu) (i : CalleeSite) :
    Discv5.Model.ByteEqual.X86_64.offsets[i.val]! < (calleeCode initial).size := by
  have fits : ∀ j : CalleeSite, Discv5.Model.ByteEqual.X86_64.offsets[j.val]! <
      Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
  exact fits i

private theorem caller_fetch_outside {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (callee : (calleeCode initial).Contains s.rip) :
    ¬(s.rip - initial.rip).toNat < Image.x86_64.length := by
  intro off
  have addr : initial.rip + BitVec.ofNat 64 (s.rip - initial.rip).toNat = s.rip := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact entry.separateCode _ callee (addr ▸ offset_in entry.callerCodeValid off)

private theorem inline_compare {a : Authority} {initial s t : Cpu} {sites : List CalleeSite}
    (entry : Entry a initial)
    (run : Discv5.Model.ByteEqual.X86_64.Replay (target initial.rip) s sites t) :
    Replay initial.rip (continuation initial) s
      (blend (target initial.rip) sites (Discv5.Model.ByteEqual.X86_64.dataReads s sites)) t := by
  induction run with
  | done => exact .done _
  | @next current final later i atPC live fetched _ ih =>
    have inCode : (calleeCode initial).Contains current.rip := by
      rw [atPC]
      exact offset_in entry.calleeCodeValid (siteBytes_in initial i)
    have fetchOK : fetch initial.rip current = some (Discv5.Model.ByteEqual.X86_64.instructionAt i) := by
      unfold fetch
      rw [if_neg (caller_fetch_outside entry inCode)]
      exact fetched
    have before : current.rip ≠ continuation initial := fun hit => entry.returnSeparate.2 (hit ▸ inCode)
    have real : Replay initial.rip (continuation initial) current
        (observe current (Discv5.Model.ByteEqual.X86_64.instructionAt i) ::
          blend (target initial.rip) later
            (Discv5.Model.ByteEqual.X86_64.dataReads (Discv5.Model.ByteEqual.X86_64.retire i current) later)) final :=
      .next live before fetchOK ih
    obtain ⟨obs, hasRead⟩ := callee_shape current i
    rw [obs, atPC] at real
    cases read : Discv5.Model.ByteEqual.X86_64.dataRead current i with
    | none =>
      simp only [read, Option.isSome_none] at hasRead
      simpa only [Discv5.Model.ByteEqual.X86_64.dataReads, read, Option.toList_none, List.nil_append,
        Option.map_none, blend, ← hasRead, Bool.false_eq_true, if_false] using real
    | some d =>
      simp only [read, Option.isSome_some] at hasRead
      simpa only [Discv5.Model.ByteEqual.X86_64.dataReads, read, Option.toList_some, List.singleton_append,
        Option.map_some, blend, ← hasRead, if_pos rfl, List.head?_cons, List.tail_cons] using real

private theorem checked_ambient {s t : Cpu}
    (keep : Discv5.Requirements.ByteEqual.X86_64.StableMachineState s t)
    (live : t.ms = none) (old : s.ms = none) : ambient t = ambient s := by
  obtain ⟨_, direction, xmm, mmx, mxcsr, fs, gs, oracle⟩ := keep
  cases s
  cases t
  simp_all [ambient]

def entered (initial before : Cpu) (ep : Bool) : Cpu :=
  (before.push .q (resume initial.rip ep)).setRip (target initial.rip)

private theorem return_slot {s t : Cpu} (ep : Bool) (ready : t.regs.rsp = spillAddress s 9) :
    (entered s t ep).regs.rsp = spillAddress s 10 := by
  change t.regs.rsp - 8#64 = spillAddress s 10
  rw [ready, spill_one_less]

def slotBytes (s : Cpu) (index : Nat) (ep : Bool) : Nat → BitVec 8 :=
  if ep then (slotData s index).endpoint else (slotData s index).identifier

theorem invoke_compare {a : Authority} {initial s : Cpu} (callee : CheckedCompare)
    (entry : Entry a initial) (ep : Bool) (cursor : Cursor initial (compareSite ep) s) (index : Nat) (present : index < slotCount)
    (stackAt : s.regs.rsp = spillAddress initial 9)
    (left : s.regs.rdi = slotAddress (table initial) index + fieldOffset ep)
    (right : s.regs.rsi = peer initial ep) (size : s.regs.rdx = 32#64) :
    ∃ t, Replay initial.rip (continuation initial) s
      (⟨sitePC initial.rip (compareSite ep), 5, none, some (spillAddress initial 10, 8)⟩ ::
        compareEvents initial.rip (slotAddress (table initial) index + fieldOffset ep)
          (peer initial ep) (spillAddress initial 10)) t ∧
      Cursor initial (afterCompare ep) t ∧ t.regs.rsp = spillAddress initial 9 ∧
      t.regs.rax = Discv5.Reference.byteEqual (slotBytes initial index ep) (inputBytes initial ep) 32 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r14 = s.regs.r14 ∧ t.mem = s.mem.writeSize .q (spillAddress initial 10) (resume initial.rip ep) := by
  let enteredState := entered initial s ep
  have enteredStack : enteredState.regs.rsp = spillAddress initial 10 := return_slot ep stackAt
  have atBase : (calleeCode initial).Contains (target initial.rip) := by
    have h : 0 < (calleeCode initial).size := by change 0 < Discv5.Model.ByteEqual.Image.x86_64Bytes.length; decide
    have included := offset_in entry.calleeCodeValid (i := 0) h
    change (calleeCode initial).Contains (target initial.rip + 0#64) at included
    simpa only [BitVec.add_zero] using included
  have targetExecutable : canonical (target initial.rip) = true := by
    exact (entry.calleeExecutable _ atBase).2
  have effect : step (instructionAt (compareSite ep)) s = enteredState := by
    have op : instructionAt (compareSite ep) = ⟨.call (.rel (displacement ep)), 5⟩ := by cases ep <;> rfl
    rw [op]
    rw [call_effect s _ cursor.live (by rw [cursor.pc, exact_target _ ep]; exact targetExecutable),
      cursor.pc, exact_target _ ep, exact_resume _ ep]
    rfl
  have obs : observe s (instructionAt (compareSite ep)) =
      ⟨sitePC initial.rip (compareSite ep), 5, none, some (spillAddress initial 10, 8)⟩ := by
    have exactObs : observe s (instructionAt (compareSite ep)) =
        ⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ := by cases ep <;> rfl
    rw [exactObs, cursor.pc, stackAt, spill_one_less]
  have first := cursor.instruction entry effect obs
  have memory : enteredState.mem = s.mem.writeSize .q (spillAddress initial 10) (resume initial.rip ep) := by
    change s.mem.writeSize .q (s.regs.rsp - 8#64) (resume initial.rip ep) = _
    rw [stackAt, spill_one_less]
  have stored : StackFrame initial enteredState.mem :=
    memory.symm ▸ cursor.frame.store entry (by decide) (by decide) (resume initial.rip ep)
  have link : enteredState.mem.readSize .q enteredState.regs.rsp = resume initial.rip ep := by
    rw [enteredStack, memory, read_write_word]
  have resumeCanonical : canonical (resume initial.rip ep) = true := site_canonical entry (afterCompare ep)
  have loopCanonical : canonical (enteredState.rip + 5#64) = true := by
    have m : (calleeCode initial).Contains (enteredState.rip + 5#64) :=
      offset_in entry.calleeCodeValid (i := 5) (show 5 < Discv5.Model.ByteEqual.Image.x86_64Bytes.length by decide)
    exact (entry.calleeExecutable _ m).2
  have exitCanonical : canonical (enteredState.rip + 29#64) = true := by
    have m : (calleeCode initial).Contains (enteredState.rip + 29#64) :=
      offset_in entry.calleeCodeValid (i := 29) (show 29 < Discv5.Model.ByteEqual.Image.x86_64Bytes.length by decide)
    exact (entry.calleeExecutable _ m).2
  have loaded := stored.outside.callee entry
  have live : enteredState.ms = none := cursor.live
  have df : enteredState.flags.df = false := by
    change s.flags.df = false
    have flags := congrArg (fun cpu => cpu.flags.df) cursor.stable
    exact flags.trans entry.directionClear
  have checkedEntry : Discv5.Requirements.ByteEqual.X86_64.Entry a.toAuthority enteredState := by
    refine ⟨loaded, entry.calleeCodeValid, entry.calleeExecutable, live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, df, ?_, ?_, ?_⟩
    · change (Region.mk s.regs.rdi s.regs.rdx.toNat).Valid
      rw [left, size]
      exact field_valid entry present ep
    · change (Region.mk s.regs.rsi s.regs.rdx.toNat).Valid
      rw [right, size]
      cases ep
      · exact entry.needleValid
      · exact entry.endpointValid
    · intro p inLoan
      have h : (Region.mk s.regs.rdi s.regs.rdx.toNat).Contains p := inLoan
      rw [left, size] at h
      obtain ⟨j, hj, eq⟩ := point_offset h
      cases ep
      · exact entry.tableReadable _ (eq ▸ table_span entry present (off := 0) (width := 32) (by decide) j hj)
      · exact entry.tableReadable _ (eq ▸ table_span entry present (off := 32) (width := 32) (by decide) j hj)
    · intro p inLoan
      have h : (Region.mk s.regs.rsi s.regs.rdx.toNat).Contains p := inLoan
      rw [right, size] at h
      cases ep
      · exact entry.needleReadable _ h
      · exact entry.endpointReadable _ h
    · change (Region.mk enteredState.regs.rsp 8).Valid
      rw [enteredStack]
      exact call_slot_valid entry
    · intro p inLoan
      have h : (Region.mk enteredState.regs.rsp 8).Contains p := inLoan
      rw [enteredStack] at h
      obtain ⟨j, hj, eq⟩ := point_offset h
      exact entry.stackReadable _ (eq ▸ slot_inside entry (by decide : 0 < 10) (by decide : 10 ≤ 10) hj)
    · change enteredState.regs.rsp.toNat % 16 = 8
      rw [enteredStack]
      exact call_slot_aligned entry
    · change canonical (enteredState.mem.readSize .q enteredState.regs.rsp) = true
      rw [link]
      exact resumeCanonical
    · change a.exec (enteredState.mem.readSize .q enteredState.regs.rsp)
      rw [link]
      exact (entry.callerExecutable _ (site_inside entry (afterCompare ep))).1
    · intro i eq
      change enteredState.mem.readSize .q enteredState.regs.rsp =
        Discv5.Model.ByteEqual.X86_64.sitePC (target initial.rip) i at eq
      rw [link] at eq
      have site : (calleeCode initial).Contains (Discv5.Model.ByteEqual.X86_64.sitePC (target initial.rip) i) :=
        offset_in entry.calleeCodeValid (siteBytes_in initial i)
      exact entry.separateCode _ site (eq ▸ site_inside entry (afterCompare ep))
  obtain ⟨run, _, _, returned, _, _, running, _⟩ :=
    Discv5.Model.ByteEqual.X86_64.replay_returns enteredState loaded live loopCanonical exitCanonical
      (link.symm ▸ resumeCanonical)
  let t := Discv5.Model.ByteEqual.X86_64.executeCall enteredState
  let sites := Discv5.Model.ByteEqual.X86_64.callSites enteredState.regs.rdx.toNat
  have completed : Discv5.Requirements.ByteEqual.X86_64.Completed enteredState t sites := ⟨run, returned⟩
  obtain ⟨returned, popped, preserved, effects⟩ := callee.abi a.toAuthority enteredState t sites checkedEntry completed
  have output := callee.reference a.toAuthority enteredState t sites checkedEntry completed
  have reads := (callee.memorySafety a.toAuthority enteredState checkedEntry).2 t sites completed |>.1
  have tail := inline_compare entry run
  rw [reads] at tail
  have returned' : t.rip = sitePC initial.rip (afterCompare ep) := by
    change t.rip = enteredState.mem.readSize .q enteredState.regs.rsp at returned
    exact returned.trans link
  have sp : t.regs.rsp = spillAddress initial 9 := by
    change t.regs.rsp = enteredState.regs.rsp + 8#64 at popped
    rw [popped, enteredStack, ← spill_one_less]
    exact BitVec.sub_add_cancel _ _
  refine ⟨t, ?_, ⟨returned', running, effects.1.symm ▸ stored,
      (checked_ambient effects running live).trans cursor.stable⟩, sp, ?_, preserved.1, preserved.2.1, preserved.2.2.1,
      preserved.2.2.2.1, preserved.2.2.2.2.1, effects.1.trans memory⟩
  · change enteredState.regs.rdi = _ at left
    change enteredState.regs.rsi = _ at right
    change enteredState.regs.rdx = _ at size
    have readsFixed : Discv5.Model.ByteEqual.X86_64.expectedReads
        (Discv5.Requirements.ByteEqual.X86_64.left enteredState)
        (Discv5.Requirements.ByteEqual.X86_64.right enteredState)
        (Discv5.Requirements.ByteEqual.X86_64.stack enteredState)
        (Discv5.Requirements.ByteEqual.X86_64.count enteredState) =
        Discv5.Model.ByteEqual.X86_64.expectedReads
          (slotAddress (table initial) index + fieldOffset ep) (peer initial ep) enteredState.regs.rsp 32 := by
      change Discv5.Model.ByteEqual.X86_64.expectedReads enteredState.regs.rdi enteredState.regs.rsi
        enteredState.regs.rsp enteredState.regs.rdx.toNat = _
      rw [left, right, size]
      rfl
    rw [readsFixed, enteredStack, size] at tail
    exact first.append tail
  · unfold Discv5.Requirements.ByteEqual.X86_64.referenceResult Discv5.Requirements.ByteEqual.X86_64.count
      Discv5.Requirements.ByteEqual.X86_64.left Discv5.Requirements.ByteEqual.X86_64.right at output
    change enteredState.regs.rdi = _ at left
    change enteredState.regs.rsi = _ at right
    change enteredState.regs.rdx = _ at size
    rw [left, right, size] at output
    refine output.trans ?_
    apply congrArg (fun (b : Bool) => if b then 1 else 0)
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro member
    have hj : j < 32 := List.mem_range.mp member
    simp only []

    have cellA : enteredState.mem.read (slotAddress (table initial) index + fieldOffset ep + BitVec.ofNat 64 j) =
        slotBytes initial index ep j := by
      cases ep
      · exact stored.outside.identifier entry present j hj
      · exact stored.outside.endpointByte entry present j hj
    have cellB : enteredState.mem.read (peer initial ep + BitVec.ofNat 64 j) = inputBytes initial ep j := by
      cases ep
      · exact stored.outside.query entry j hj
      · exact stored.outside.endpointInput entry j hj
    rw [cellA, cellB]
where
  point_offset {r : Region} {p : Address} (h : r.Contains p) :
      ∃ i < r.size, r.base + BitVec.ofNat 64 i = p := by
    let i := p.toNat - r.base.toNat
    refine ⟨i, by unfold Region.Contains at h; omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    unfold Region.Contains at h
    have small : i < 2^64 := by have := p.isLt; omega
    have addressEq : r.base.toNat + i = p.toNat := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, addressEq, Nat.mod_eq_of_lt p.isLt]

end Discv5.ChallengeFind.X86_64
