import ImportedProofs.Discv5HandleMessage.ARM64LocalSafety

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

structure Origin (l : Layout) (code : Word → Prop) (d : SendMessage.Input)
    (initial : State) (plaintext : ByteArray) (offset : Nat) : Prop where
  entry : SaveEntry initial
  arg : initial.readReg64 (.gpr 0) = l.scratch.base
  valid : l.Valid d
  input : Incoming l initial.mem plaintext offset
  grants : LocalGrants l initial
  separate : ∀ q, Borrowed l q → ¬(stack initial).Contains q
  free : ∀ q, code q → ¬l.scratch.Contains q
  saved : ∀ q, (stack initial).Contains q → code q
  image : ∀ q, (callerCode initial).Contains q → code q
  aligned : (stack initial).base.toNat % 16 = 0

/-- Facts propagated from the native saves to each dispatcher boundary. -/
structure Station (l : Layout) (code : Word → Prop) (initial s : State) : Prop where
  data : Retained l initial.mem s.mem
  saved : Shield code (pushed initial 6).mem s.mem
  stack : s.sp = (stack initial).base
  fixed : fixedRegs s = fixedRegs initial

theorem Station.next (here : Station l code initial s)
    (segment : Framed l code s t) : Station l code initial t :=
  ⟨here.data.trans segment.data,here.saved.trans segment.protectedBytes,
    segment.stack.trans here.stack,segment.fixed.trans here.fixed⟩

theorem Origin.begin_run (h : Origin l code d initial plaintext offset) :
    let s := pushed initial 6
    Replay initial.pc (continuation initial) initial (prologue initial) s ∧
    Cursor initial 7 s ∧ s.readReg64 (.gpr 0) = l.scratch.base ∧
    Incoming l s.mem plaintext offset ∧ Station l code initial s := by
  obtain ⟨path,pc,stack,work,fixed,plain,kept⟩ :=
    prologue_run h.entry h.arg h.valid h.input h.separate
  exact ⟨path,pc,work,plain,kept,⟨fun _ _ => rfl⟩,stack,fixed⟩

theorem Origin.local (h : Origin l code d initial plaintext offset) :
    LocalSafety l initial (wrapper initial l offset (reference plaintext.data.toList)) :=
  local_safety h.entry h.valid h.input h.grants

theorem Station.cursor {k : Site} (here : Station l code initial s)
    (h : Origin l code d initial plaintext offset)
    (pc : s.pc = sitePC initial.pc k) (live : s.status = .Running)
    (exec : ∀ i, s.mem.canExec (sitePC initial.pc i) 4 = true) :
    Cursor initial k s := by
  have original := h.begin_run.2.1.image
  exact ⟨pc,live,image_preserved h.entry original exec (fun q hq =>
    here.saved.byte q (h.image q hq))⟩

end Discv5.HandleMessage.ARM64
