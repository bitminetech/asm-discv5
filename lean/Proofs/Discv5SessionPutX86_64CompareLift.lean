import Proofs.Discv5SessionPutX86_64CompareStack
import Proofs.Discv5SessionPutX86_64FindRestoreStack
namespace Discv5.SessionFind.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private def putReadsAt (i : CalleeSite) : Bool :=
  (i.val == 4) || (i.val == 5) || (i.val == 13)


def putBlend (base : Address) : List CalleeSite → List DataRead → List Access
  | [], _ => []
  | i :: more, reads =>
    let addr := Discv5.Model.ByteEqual.X86_64.sitePC base i
    let width := (Discv5.Model.ByteEqual.X86_64.instructionAt i).len
    if putReadsAt i then
      ⟨addr, width, reads.head?.map readAddress, none⟩ :: putBlend base more reads.tail
    else ⟨addr, width, none, none⟩ :: putBlend base more reads


private theorem putCalleeShape (s : Cpu) (i : CalleeSite) :
    let inst := Discv5.Model.ByteEqual.X86_64.instructionAt i
    let read := Discv5.Model.ByteEqual.X86_64.dataRead s i
    (observe s inst = ⟨s.rip, inst.len, read.map readAddress, none⟩) ∧
      read.isSome = putReadsAt i := by
  have finite : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 := by omega
  rcases finite with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals
    have slot (n : Nat) (h : i.val = n) : i = ⟨n, h ▸ i.isLt⟩ := Fin.ext h
    rw [slot _ eq]
    exact ⟨rfl, rfl⟩

private theorem putSiteBytesIn (initial : Cpu) (i : CalleeSite) :
    Discv5.Model.ByteEqual.X86_64.offsets[i.val]! < (calleeCode initial).size := by
  have fits : ∀ j : CalleeSite, Discv5.Model.ByteEqual.X86_64.offsets[j.val]! <
      Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
  exact fits i

private theorem putCallerFetchOutside {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (callee : (calleeCode initial).Contains s.rip) :
    ¬(s.rip - initial.rip).toNat < Image.x86_64.length := by
  intro off
  have addr : initial.rip + BitVec.ofNat 64 (s.rip - initial.rip).toNat = s.rip := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact entry.separateCode _ callee (addr ▸ offset_in entry.callerCodeValid off)

private theorem putInlineCompare {a : Authority} {initial s t : Cpu} {sites : List CalleeSite}
    (entry : Entry a initial)
    (run : Discv5.Model.ByteEqual.X86_64.Replay (target initial.rip) s sites t) :
    Replay initial.rip (continuation initial) s
      (putBlend (target initial.rip) sites (Discv5.Model.ByteEqual.X86_64.dataReads s sites)) t := by
  induction run with
  | done => exact .done _
  | @next current final later i atPC live fetched _ ih =>
    have inCode : (calleeCode initial).Contains current.rip := by
      rw [atPC]
      exact offset_in entry.calleeCodeValid (putSiteBytesIn initial i)
    have fetchOK : fetch initial.rip current = some (Discv5.Model.ByteEqual.X86_64.instructionAt i) := by
      unfold fetch
      rw [if_neg (putCallerFetchOutside entry inCode)]
      exact fetched
    have before : current.rip ≠ continuation initial := fun hit => entry.returnSeparate.2 (hit ▸ inCode)
    have real : Replay initial.rip (continuation initial) current
        (observe current (Discv5.Model.ByteEqual.X86_64.instructionAt i) ::
          putBlend (target initial.rip) later
            (Discv5.Model.ByteEqual.X86_64.dataReads (Discv5.Model.ByteEqual.X86_64.retire i current) later)) final :=
      .next live before fetchOK ih
    obtain ⟨obs, hasRead⟩ := putCalleeShape current i
    rw [obs, atPC] at real
    cases read : Discv5.Model.ByteEqual.X86_64.dataRead current i with
    | none =>
      simp only [read, Option.isSome_none] at hasRead
      simpa only [Discv5.Model.ByteEqual.X86_64.dataReads, read, Option.toList_none, List.nil_append,
        Option.map_none, putBlend, ← hasRead, Bool.false_eq_true, if_false] using real
    | some d =>
      simp only [read, Option.isSome_some] at hasRead
      simpa only [Discv5.Model.ByteEqual.X86_64.dataReads, read, Option.toList_some, List.singleton_append,
        Option.map_some, putBlend, ← hasRead, if_pos rfl, List.head?_cons, List.tail_cons] using real



theorem putBlend_length (base : Address) (sites : List CalleeSite) (reads : List DataRead) :
    (putBlend base sites reads).length = sites.length := by
  induction sites generalizing reads with
  | nil => rfl
  | cons i sites ih =>
    unfold putBlend
    split <;> simp [ih]

theorem put_compare_native_prefix {a : Authority} {initial start u : Cpu} {events : List Access}
    (entry : Entry a initial) (base : start.rip = target initial.rip)
    (loaded : Discv5.Model.ByteEqual.X86_64.ImageLoaded start.rip start.mem)
    (running : start.ms = none) (loopCanonical : canonical (start.rip + 5#64) = true)
    (exitCanonical : canonical (start.rip + 29#64) = true) (count : start.regs.rdx = 32#64)
    (segment : Replay initial.rip (continuation initial) start events u)
    (short : events.length < (Discv5.Model.ByteEqual.X86_64.callSites 32).length) :
    u.regs.rsp = start.regs.rsp := by
  obtain ⟨v, child, sp⟩ := Discv5.Model.ByteEqual.X86_64.put_checked_compare_prefix_stack
    start loaded running loopCanonical exitCanonical count events.length short
  have translated : Discv5.Model.ByteEqual.X86_64.Replay (target initial.rip) start
      ((Discv5.Model.ByteEqual.X86_64.callSites 32).take events.length) v := by
    simpa only [base] using child
  have parent := putInlineCompare entry translated
  have length : (putBlend (target initial.rip)
      ((Discv5.Model.ByteEqual.X86_64.callSites 32).take events.length)
      (Discv5.Model.ByteEqual.X86_64.dataReads start ((Discv5.Model.ByteEqual.X86_64.callSites 32).take events.length))).length = events.length := by
    rw [putBlend_length, List.length_take, Nat.min_eq_left (by omega)]
  exact ((segment.same_length_put parent length.symm).1 ▸ sp)


theorem put_entered_compare_prefix {a : Authority} {initial before u : Cpu} {events : List Access}
    (entry : Entry a initial) (ep : Bool) (cursor : Cursor initial (compareSite ep) before)
    (stackAt : before.regs.rsp = Discv5.Bucket.X86_64.spillAddress initial 7)
    (size : before.regs.rdx = 32#64)
    (segment : Replay initial.rip (continuation initial) (entered initial before ep) events u)
    (short : events.length < (Discv5.Model.ByteEqual.X86_64.callSites 32).length) :
    u.regs.rsp = Discv5.Bucket.X86_64.spillAddress initial 8 := by
  let start := entered initial before ep
  have stack : start.regs.rsp = Discv5.Bucket.X86_64.spillAddress initial 8 := by
    change before.regs.rsp - 8#64 = _
    rw [stackAt, Discv5.Bucket.X86_64.spill_one_less]
  have memory : start.mem = before.mem.writeSize .q (Discv5.Bucket.X86_64.spillAddress initial 8) (resume initial.rip ep) := by
    change before.mem.writeSize .q (before.regs.rsp - 8#64) _ = _
    rw [stackAt, Discv5.Bucket.X86_64.spill_one_less]
  have stored : StackFrame initial start.mem := memory.symm ▸ cursor.frame.call entry (resume initial.rip ep)
  have loaded : Discv5.Model.ByteEqual.X86_64.ImageLoaded start.rip start.mem := stored.outside.callee entry
  have live : start.ms = none := cursor.live
  have loopCanonical : canonical (start.rip + 5#64) = true := by
    have m : (calleeCode initial).Contains (start.rip + 5#64) :=
      offset_in entry.calleeCodeValid (i := 5) (show 5 < Discv5.Model.ByteEqual.Image.x86_64Bytes.length by decide)
    exact (entry.calleeExecutable _ m).2
  have exitCanonical : canonical (start.rip + 29#64) = true := by
    have m : (calleeCode initial).Contains (start.rip + 29#64) :=
      offset_in entry.calleeCodeValid (i := 29) (show 29 < Discv5.Model.ByteEqual.Image.x86_64Bytes.length by decide)
    exact (entry.calleeExecutable _ m).2
  have result := put_compare_native_prefix entry (show start.rip = target initial.rip from rfl)
    loaded live loopCanonical exitCanonical (show start.regs.rdx = 32#64 from size) segment short
  exact result.trans stack

end Discv5.SessionFind.X86_64
