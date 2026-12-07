import Proofs.Discv5CandidateFindX86_64Step
import Proofs.Discv5CandidateFindX86_64Loans
import Proofs.Discv5ByteEqualX86_64Replay

namespace Discv5.CandidateFind.X86_64

open X86 Discv5.Baseline Discv5.Reference.CandidateFind
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less call_effect read_write_word)

set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
set_option Elab.async false

abbrev CheckedCompare := Discv5.Requirements.ByteEqual.X86_64.Expected
abbrev CalleeSite := Fin 14
abbrev DataRead := Discv5.Model.ByteEqual.X86_64.DataRead

def readAddress : DataRead → Address × Nat
  | .inputByte addr => (addr, 1)
  | .returnWord addr => (addr, 8)

def readsAt (i : CalleeSite) : Bool :=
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
    ¬(s.rip - initial.rip).toNat < Image.x86_64Bytes.length := by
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

def entered (initial before : Cpu) : Cpu :=
  (before.push .q (resume initial.rip)).setRip (target initial.rip)

private theorem return_slot {s t : Cpu} (ready : t.regs.rsp = spillAddress s 7) :
    (entered s t).regs.rsp = spillAddress s 8 := by
  change t.regs.rsp - 8#64 = spillAddress s 8
  rw [ready, spill_one_less]

theorem invoke_compare {a : Authority} {initial s : Cpu} (callee : CheckedCompare)
    (entry : Entry a initial) (cursor : Cursor initial 17 s) (index : Nat) (present : index < capacity)
    (stackAt : s.regs.rsp = spillAddress initial 7)
    (left : s.regs.rdi = slotAddress (lookup initial) index)
    (right : s.regs.rsi = needle initial) (size : s.regs.rdx = 32#64) :
    ∃ t, Replay initial.rip (continuation initial) s
      (⟨sitePC initial.rip 17, 5, none, some (spillAddress initial 8, 8)⟩ ::
        compareEvents initial.rip (slotAddress (lookup initial) index)
          (needle initial) (spillAddress initial 8)) t ∧
      Cursor initial 18 t ∧ t.regs.rsp = spillAddress initial 7 ∧
      t.regs.rax = Discv5.Reference.byteEqual (slotData initial index) (request initial) 32 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  let enteredState := entered initial s
  have enteredStack : enteredState.regs.rsp = spillAddress initial 8 := return_slot stackAt
  have targetExecutable : canonical (target initial.rip) = true := by
    have atStart := offset_in entry.calleeCodeValid (i := 0) (by decide : 0 < Discv5.Model.ByteEqual.Image.x86_64Bytes.length)
    change (calleeCode initial).Contains (target initial.rip + 0#64) at atStart
    rw [BitVec.add_zero] at atStart
    exact (entry.calleeExecutable _ atStart).2
  have effect : step (instructionAt 17) s = enteredState := by
    change step ⟨.call (.rel (-11126#64)), 5⟩ s = enteredState
    rw [call_effect s _ cursor.live (by rw [cursor.pc, exact_target]; exact targetExecutable),
      cursor.pc, exact_target, exact_resume]
    rfl
  have obs : observe s (instructionAt 17) =
      ⟨sitePC initial.rip 17, 5, none, some (spillAddress initial 8, 8)⟩ := by
    change (⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ : Access) = _
    rw [cursor.pc, stackAt, spill_one_less]
  have first := cursor.instruction entry effect obs
  have memory : enteredState.mem = s.mem.writeSize .q (spillAddress initial 8) (resume initial.rip) := by
    change s.mem.writeSize .q (s.regs.rsp - 8#64) (resume initial.rip) = _
    rw [stackAt, spill_one_less]
  have stored : StackFrame initial enteredState.mem :=
    memory.symm ▸ cursor.frame.call entry (resume initial.rip)
  have link : enteredState.mem.readSize .q enteredState.regs.rsp = resume initial.rip := by
    rw [enteredStack, memory, read_write_word]
  have resumeCanonical : canonical (resume initial.rip) = true := site_canonical entry 18
  have loopCanonical : canonical (enteredState.rip + 5#64) = true := by
    have m : (calleeCode initial).Contains (enteredState.rip + 5#64) :=
      offset_in entry.calleeCodeValid (i := 5) (by decide : 5 < Discv5.Model.ByteEqual.Image.x86_64Bytes.length)
    exact (entry.calleeExecutable _ m).2
  have exitCanonical : canonical (enteredState.rip + 29#64) = true := by
    have m : (calleeCode initial).Contains (enteredState.rip + 29#64) :=
      offset_in entry.calleeCodeValid (i := 29) (by decide : 29 < Discv5.Model.ByteEqual.Image.x86_64Bytes.length)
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
      exact id_valid entry present
    · change (Region.mk s.regs.rsi s.regs.rdx.toNat).Valid
      rw [right, size]
      exact entry.needleValid
    · intro p inLoan
      have h : (Region.mk s.regs.rdi s.regs.rdx.toNat).Contains p := inLoan
      rw [left, size] at h
      obtain ⟨j, hj, eq⟩ := point_offset h
      exact entry.tableReadable _ (eq ▸ id_span entry present j hj)
    · intro p inLoan
      have h : (Region.mk s.regs.rsi s.regs.rdx.toNat).Contains p := inLoan
      rw [right, size] at h
      exact entry.needleReadable _ h
    · change (Region.mk enteredState.regs.rsp 8).Valid
      rw [enteredStack]
      exact call_slot_valid entry
    · intro p inLoan
      have h : (Region.mk enteredState.regs.rsp 8).Contains p := inLoan
      rw [enteredStack] at h
      obtain ⟨j, hj, eq⟩ := point_offset h
      exact entry.stackReadable _ (eq ▸ slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 8) hj)
    · change enteredState.regs.rsp.toNat % 16 = 8
      rw [enteredStack]
      exact call_slot_aligned entry
    · change canonical (enteredState.mem.readSize .q enteredState.regs.rsp) = true
      rw [link]
      exact resumeCanonical
    · change a.exec (enteredState.mem.readSize .q enteredState.regs.rsp)
      rw [link]
      exact (entry.callerExecutable _ (site_inside entry 18)).1
    · intro i eq
      change enteredState.mem.readSize .q enteredState.regs.rsp =
        Discv5.Model.ByteEqual.X86_64.sitePC (target initial.rip) i at eq
      rw [link] at eq
      have site : (calleeCode initial).Contains (Discv5.Model.ByteEqual.X86_64.sitePC (target initial.rip) i) :=
        offset_in entry.calleeCodeValid (siteBytes_in initial i)
      exact entry.separateCode _ site (eq ▸ site_inside entry 18)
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
  have returned' : t.rip = sitePC initial.rip 18 := by
    change t.rip = enteredState.mem.readSize .q enteredState.regs.rsp at returned
    exact returned.trans link
  have sp : t.regs.rsp = spillAddress initial 7 := by
    change t.regs.rsp = enteredState.regs.rsp + 8#64 at popped
    rw [popped, enteredStack, ← spill_one_less]
    exact BitVec.sub_add_cancel _ _
  refine ⟨t, ?_, ⟨returned', running, effects.1.symm ▸ stored,
      (checked_ambient effects running live).trans cursor.stable⟩, sp, ?_, preserved.1, preserved.2.1, preserved.2.2.1,
      preserved.2.2.2.1⟩
  · have count32 : enteredState.regs.rdx.toNat = 32 := by rw [show enteredState.regs.rdx = _ from size]; rfl
    have events : blend (target initial.rip) (Discv5.Model.ByteEqual.X86_64.callSites enteredState.regs.rdx.toNat)
        (Discv5.Model.ByteEqual.X86_64.expectedReads enteredState.regs.rdi enteredState.regs.rsi
          enteredState.regs.rsp enteredState.regs.rdx.toNat) =
        compareEvents initial.rip (slotAddress (lookup initial) index) (needle initial) (spillAddress initial 8) := by
      rw [count32, show enteredState.regs.rdi = _ from left, show enteredState.regs.rsi = _ from right, enteredStack]
      rfl
    change Replay initial.rip (continuation initial) enteredState
      (blend (target initial.rip) (Discv5.Model.ByteEqual.X86_64.callSites enteredState.regs.rdx.toNat)
        (Discv5.Model.ByteEqual.X86_64.expectedReads enteredState.regs.rdi enteredState.regs.rsi
          enteredState.regs.rsp enteredState.regs.rdx.toNat)) t at tail
    rw [events] at tail
    exact first.append tail
  · unfold Discv5.Requirements.ByteEqual.X86_64.referenceResult Discv5.Requirements.ByteEqual.X86_64.count
      Discv5.Requirements.ByteEqual.X86_64.left Discv5.Requirements.ByteEqual.X86_64.right at output
    change enteredState.regs.rdi = _ at left
    change enteredState.regs.rsi = _ at right
    change enteredState.regs.rdx = _ at size
    have count32 : enteredState.regs.rdx.toNat = 32 := by rw [size]; rfl
    rw [left, right, count32] at output
    have agree (f g f' g' : Nat → BitVec 8)
        (left : ∀ j < 32, f j = f' j) (right : ∀ j < 32, g j = g' j) :
        Discv5.Reference.byteEqual f g 32 = Discv5.Reference.byteEqual f' g' 32 := by
      unfold Discv5.Reference.byteEqual
      have tests : (List.range 32).all (fun j => f j == g j) = (List.range 32).all (fun j => f' j == g' j) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
        apply forall_congr'
        intro j
        apply imp_congr_right
        intro hj
        rw [left j hj, right j hj]
      rw [tests]
    exact output.trans (agree _ _ _ _ (stored.outside.idByte entry present) (stored.outside.query entry))
where
  point_offset {r : Region} {p : Address} (h : r.Contains p) :
      ∃ i < r.size, r.base + BitVec.ofNat 64 i = p := by
    let i := p.toNat - r.base.toNat
    refine ⟨i, by unfold Region.Contains at h; omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    unfold Region.Contains at h
    have small : i < 2^64 := by have := p.isLt; omega
    have exact : r.base.toNat + i = p.toNat := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, exact, Nat.mod_eq_of_lt p.isLt]

end Discv5.CandidateFind.X86_64
