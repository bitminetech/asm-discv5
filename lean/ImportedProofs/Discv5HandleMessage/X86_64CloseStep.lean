import ImportedProofs.Discv5HandleMessage.X86_64FieldStep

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

structure Restorable (code : Word → Prop) (initial s : Cpu) : Prop where
  atExit : Cursor initial 71 s
  saved : Shield code (byteView (frameState initial).mem) (byteView s.mem)
  stack : s.regs.rsp = (stack initial).base
  fixed : fixedRegs s = fixedRegs initial

theorem Station.close (here : Station l code initial s) (pc : Cursor initial 71 s) :
    Restorable code initial s :=
  ⟨pc,here.saved,here.stack,here.fixed⟩

theorem Restorable.finish (frame : Restorable code initial s) (o : Origin auth l code d initial plaintext offset) :
    ∃ v, Replay initial.rip (continuation initial) s (finishTrace initial) v ∧
      v.mem = s.mem ∧ OnPing.X86_64.Returned initial v :=
  leave o.entry frame.atExit frame.stack frame.fixed frame.saved o.saved o.linkCover o.top o.back

theorem Station.noHandler (here : Station l code initial s)
    (o : Origin auth l code d initial plaintext offset)
    (pc : Cursor initial 51 s) (held : Tagged l tag s)
    (valid : ∀ j, canonical (sitePC initial.rip j) = true)
    (selected : handler tag = none) :
    ∃ t, Replay initial.rip (continuation initial) s (toHandler initial none) t ∧
      t.mem = s.mem ∧ Station l code initial t ∧ Restorable code initial t := by
  obtain ⟨u,trace,path,_,schedule,eq,same,done⟩ :=
    unsupported o.entry pc held.label valid selected
  subst u
  rw [schedule] at path
  obtain ⟨sp,regs⟩ := unsupported_frame initial.rip tag.toBitVec s
  have frame : Station l code initial (routeState initial.rip tag.toBitVec s none) := by
    refine ⟨?_,?_,sp.trans here.stack,regs.trans here.fixed⟩
    · rw [same]
      exact here.data
    · rw [same]
      exact here.saved
  exact ⟨_,path,same,frame,frame.close done⟩

end Discv5.HandleMessage.X86_64
