import Proofs.Discv5WakeupX86_64Payload
import Requirements.Discv5ActionX86_64

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (withGap spillAddress spills spill_one_less read_word_unchanged offset_in)

abbrev Grants := Discv5.Action.X86_64.Grants
abbrev CheckedAction := Equal Discv5.Action.X86_64.requirements

def actionBoundary (s : Cpu) : Cpu :=
  let callBase := withGap s
  let a := update callBase .rsi kind (actionPC s.rip)
  let b := update a .rdx (BitVec.ofNat 64 length) (actionPC s.rip)
  { b with
    regs := b.regs.set .rsp (spillAddress s 8)
    mem := (spills s 6).writeSize .q (spillAddress s 8) (actionResume s.rip) }

structure ActionView (a b : Cpu) : Prop where
  ip : a.rip = b.rip
  stack : a.regs.rsp = b.regs.rsp
  live : a.ms = b.ms
  df : a.flags.df = b.flags.df
  memory : a.mem = b.mem
  scratch : a.regs.rdi = b.regs.rdi
  size : a.regs.rdx = b.regs.rdx

theorem ActionView.samePublic {a b : Cpu} (view : ActionView a b) :
    Discv5.Action.X86_64.SamePublic a b := by
  open Discv5.Action.X86_64 in
  have ret : Discv5.Action.X86_64.continuation a = Discv5.Action.X86_64.continuation b := by
    unfold Discv5.Action.X86_64.continuation
    rw [view.memory, view.stack]
  have scratch : scratchField a = scratchField b := congrArg (· + 16#64) view.scratch
  have buf : buffer a = buffer b := by
    unfold buffer
    rw [view.memory, scratch]
  have count : countField a = countField b := congrArg (· + 16#64) buf
  refine ⟨view.ip, view.stack, ret, scratch, buf, ?_, ?_, congrArg BitVec.toNat view.size⟩
  · unfold capacity
    rw [view.memory, buf]
  · unfold used
    rw [view.memory, count]

theorem ActionView.entry {a b : Cpu} {g : Grants} {extent : Nat} (view : ActionView a b)
    (entry : Discv5.Action.X86_64.Entry g extent b) : Discv5.Action.X86_64.Entry g extent a := by
  open Discv5.Action.X86_64 in
  obtain ⟨rip, sp, ret, scratch, buffer, capacity, count, length⟩ := view.samePublic
  have Stack : Discv5.Action.X86_64.stack a = Discv5.Action.X86_64.stack b := by
    unfold Discv5.Action.X86_64.stack
    rw [sp]
  have Return : Discv5.Action.X86_64.returnSlot a = Discv5.Action.X86_64.returnSlot b := by
    unfold Discv5.Action.X86_64.returnSlot
    rw [sp]
  have Context : scratchLoan a = scratchLoan b := by unfold scratchLoan; rw [scratch]
  have Loan : loan a = loan b := by unfold loan; rw [buffer, capacity]
  have Caller : Discv5.Action.X86_64.callerCode a = Discv5.Action.X86_64.callerCode b := by
    unfold Discv5.Action.X86_64.callerCode
    rw [rip]
  have Child : childCode a = childCode b := by unfold childCode; rw [rip]
  exact {
    running := view.live.trans entry.running
    forward := view.df.trans entry.forward
    image := by simpa only [rip, view.memory] using entry.image
    childImage := by simpa only [rip,view.memory] using entry.childImage
    callerValid := by simpa only [Caller] using entry.callerValid
    childValid := by simpa only [Child] using entry.childValid
    targetBelow := by simpa only [rip] using entry.targetBelow
    codeApart := by simpa only [Caller,Child] using entry.codeApart
    stackLower := by simpa only [sp] using entry.stackLower
    stackAligned := by simpa only [sp] using entry.stackAligned
    returnValid := by simpa only [Return] using entry.returnValid
    resumedSPCanonical := by simpa only [sp] using entry.resumedSPCanonical
    returnCanonical := by simpa only [ret] using entry.returnCanonical
    returnExec := by simpa only [ret] using entry.returnExec
    returnApart := by simpa only [Caller,Child,Stack,Loan,ret] using entry.returnApart
    codeGrant := by simpa only [Caller,Child] using entry.codeGrant
    writeStack := by simpa only [Stack] using entry.writeStack
    readReturn := by simpa only [Return] using entry.readReturn
    contextValid := by simpa only [view.scratch] using entry.contextValid
    readContext := by simpa only [Context] using entry.readContext
    bufferValid := by simpa only [buffer] using entry.bufferValid
    capacityHeader := by simpa only [capacity] using entry.capacityHeader
    usedFits := by simpa only [count] using entry.usedFits
    requestHeader := by simpa only [length] using entry.requestHeader
    requestAligned := by simpa only [length] using entry.requestAligned
    usedAligned := by simpa only [count] using entry.usedAligned
    actionGrant := by simpa only [Loan] using entry.actionGrant
    stackApart := by simpa only [Stack,Caller,Child,Context,Loan,Return] using entry.stackApart
    bufferApart := by simpa only [Loan,Caller,Child,Context,Return] using entry.bufferApart
  }

def preCallTrace (s : Cpu) : List Access :=
  spillTrace s 6 ++ [plain s.rip 6] ++ beforeActionTrace s.rip (withGap s)

theorem pre_call {s : Cpu} (entry : FrameEntry s)
    (canSite : ∀ i : Site, canonical (sitePC s.rip i) = true)
    (canAction : canonical (actionPC s.rip) = true) :
    ∃ t, Replay s.rip (continuation s) s (preCallTrace s) t ∧ ActionView t (actionBoundary s) ∧
      t.regs.rsi = kind ∧ t.regs.rbp = expectedDeadline (withGap s) ∧ SystemPreserved s t := by
  have internal : ∀ i : Site, sitePC s.rip i ≠ continuation s := by
    intro i equal
    have fits := (by decide +kernel : ∀ j : Site, offsets[j.val]! < 133) i
    exact entry.returnOutside (equal ▸ offset_in entry.codeValid fits)
  let w := withGap s
  have cursor : Cursor s.rip (continuation s) 7 w := ⟨private_image entry 6 (by decide), entry.running, rfl, internal⟩
  obtain ⟨t, body, ip, live, sp, mem, scratch, kindReg, size, deadline, sys⟩ :=
    invoke_from_start cursor (canSite 15) (canSite 22) (canSite 17) canAction
  have actualSP : t.regs.rsp = spillAddress s 8 := sp.trans (spill_one_less s 7)
  have memory : t.mem = (actionBoundary s).mem := mem.trans (congrArg
    (fun address => (spills s 6).writeSize .q address (actionResume s.rip)) (spill_one_less s 7))
  have frame : SystemPreserved s w := ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨t, (prologue entry).append body, ⟨ip,actualSP,live.trans entry.running.symm,sys.direction,memory,scratch,size⟩,
    kindReg,deadline,frame.trans sys⟩

end Discv5.Wakeup.X86_64
