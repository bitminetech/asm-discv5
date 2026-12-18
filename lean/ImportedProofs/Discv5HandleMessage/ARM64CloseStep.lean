import ImportedProofs.Discv5HandleMessage.ARM64FieldStep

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

structure Restorable (code : Word → Prop) (initial s : State) : Prop where
  atExit : Cursor initial 82 s
  saved : Shield code (pushed initial 6).mem s.mem
  stack : s.sp = (stack initial).base
  fixed : fixedRegs s = fixedRegs initial

theorem Station.close (here : Station l code initial s) (pc : Cursor initial 82 s) :
    Restorable code initial s :=
  ⟨pc,here.saved,here.stack,here.fixed⟩

theorem Restorable.finish (frame : Restorable code initial s) (o : Origin l code d initial plaintext offset)
    (read : ∀ q, (Discv5.Bucket.ARM64.stack initial).Contains q → s.mem.canRead q 1 = true) :
    ∃ v, Replay initial.pc (continuation initial) s (finishTrace initial) v ∧
      v.mem = s.mem ∧ OnPing.ARM64.Returned initial v :=
  leave o.entry frame.atExit frame.stack frame.fixed frame.saved o.saved read

theorem Station.noHandler (here : Station l code initial s)
    (o : Origin l code d initial plaintext offset)
    (pc : Cursor initial 62 s) (held : Tagged l tag s)
    (selected : handler tag = none) :
    ∃ t, Replay initial.pc (continuation initial) s (toHandler initial none) t ∧
      t.mem = s.mem ∧ Station l code initial t ∧ Restorable code initial t := by
  obtain ⟨u,trace,path,_,schedule,eq,same,done⟩ :=
    unsupported o.entry pc held.label selected
  subst u
  rw [schedule] at path
  obtain ⟨sp,regs⟩ := unsupported_frame initial.pc tag.toBitVec s
  have frame : Station l code initial (routeState initial.pc tag.toBitVec s none) := by
    refine ⟨?_,?_,sp.trans here.stack,regs.trans here.fixed⟩
    · rw [same]
      exact here.data
    · rw [same]
      exact here.saved
  exact ⟨_,path,same,frame,frame.close done⟩

end Discv5.HandleMessage.ARM64
