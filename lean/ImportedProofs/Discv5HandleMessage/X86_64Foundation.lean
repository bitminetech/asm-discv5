import ImportedProofs.Discv5HandleMessage.X86_64LocalSafety

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

structure Origin (auth : MsgFinish.X86_64.Authority) (l : Layout) (code : Word → Prop) (d : SendMessage.Input)
    (initial : Cpu) (plaintext : ByteArray) (offset : Nat) : Prop where
  entry : SaveEntry initial
  arg : initial.regs.rdi = l.scratch.base
  valid : l.Valid d
  input : Incoming l (byteView initial.mem) plaintext offset
  grants : LocalGrants auth l initial
  separate : ∀ q, Borrowed l q → ¬(stack initial).Contains q
  free : ∀ q, code q → ¬l.scratch.Contains q
  saved : ∀ q, (stack initial).Contains q → code q
  image : ∀ q, (callerCode initial).Contains q → code q
  linkCover : ∀ j < 8, code (initial.regs.rsp + BitVec.ofNat 64 j)
  top : initial.regs.rsp.toNat + 8 ≤ 2^64
  back : canonical (continuation initial) = true
  direction : initial.flags.df = false
  aligned : ((stack initial).base-8#64).toNat % 16 = 8
  validSlot : (Crypto.Baseline.Region.mk ((stack initial).base-8#64) 8).Valid
  away : ∀ j < 8, ¬code ((stack initial).base-8#64+BitVec.ofNat 64 j)
  privateSlot : ∀ j < 8, ¬Borrowed l ((stack initial).base-8#64+BitVec.ofNat 64 j)
  exitPC : canonical (sitePC initial.rip 71) = true
  copyPC : canonical (childPC initial.rip .copy) = true
  fieldPC : canonical (childPC initial.rip .msg_field) = true

/-- Facts propagated from the native saves to each dispatcher boundary. -/
structure Station (l : Layout) (code : Word → Prop) (initial s : Cpu) : Prop where
  data : Retained l (byteView initial.mem) (byteView s.mem)
  saved : Shield code (byteView (frameState initial).mem) (byteView s.mem)
  stack : s.regs.rsp = (stack initial).base
  fixed : fixedRegs s = fixedRegs initial

theorem Station.next (here : Station l code initial s)
    (segment : Framed l code s t) : Station l code initial t :=
  ⟨here.data.trans segment.data,here.saved.trans segment.protectedBytes,
    segment.stack.trans here.stack,segment.fixed.trans here.fixed⟩

theorem Origin.begin_run (h : Origin auth l code d initial plaintext offset) :
    let s := frameState initial
    Replay initial.rip (continuation initial) initial (prologue initial) s ∧
    Cursor initial 7 s ∧ s.regs.rdi = l.scratch.base ∧
    Incoming l (byteView s.mem) plaintext offset ∧ Station l code initial s := by
  obtain ⟨path,pc,stack,work,fixed,plain,kept⟩ :=
    prologue_run h.entry h.arg h.valid h.input h.separate
  exact ⟨path,pc,work,plain,kept,⟨fun _ _ => rfl⟩,stack,fixed⟩

theorem Origin.local (h : Origin auth l code d initial plaintext offset) :
    LocalSafety auth l initial (wrapper initial l offset (reference plaintext.data.toList)) :=
  local_safety h.entry h.valid h.input h.grants

theorem Station.cursor {k : Site} (here : Station l code initial s)
    (h : Origin auth l code d initial plaintext offset)
    (pc : s.rip = sitePC initial.rip k) (live : s.ms = none) :
    Cursor initial k s := by
  have original := h.begin_run.2.1.image
  exact ⟨pc,live,image_preserved h.entry original (fun q hq =>
    here.saved.byte q (h.image q hq))⟩

theorem Station.link (here : Station l code initial s) (h : Origin auth l code d initial plaintext offset) :
    LinkFree code s := by
  unfold LinkFree
  rw [here.stack]
  exact h.away

theorem Station.direction (here : Station l code initial s) (h : Origin auth l code d initial plaintext offset) :
    s.flags.df = false := by
  have regs := here.fixed
  simp only [fixedRegs,Crypto.X86_64.platformState,Prod.mk.injEq] at regs
  exact regs.2.2.2.2.2.trans h.direction

end Discv5.HandleMessage.X86_64
