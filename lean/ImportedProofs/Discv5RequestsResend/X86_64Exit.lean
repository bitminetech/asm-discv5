import ImportedProofs.Discv5RequestsResend.X86_64Recovery
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

open PacketEncode (SameBytes)

structure Returned (initial t : Cpu) : Prop where
  pc : t.rip = continuation initial
  sp : t.regs.rsp = initial.regs.rsp + 8#64
  running : t.ms = none
  saved : Discv5.NodeAdd.X86_64.Nonvolatile initial t
  fixed : fixedRegs t = fixedRegs initial

structure Epilogue (l : Layout) (initial t : Cpu) : Prop where
  pc : t.rip = sitePC initial.rip 45
  sp : t.regs.rsp = (stack initial).base
  live : t.ms = none
  fixed : fixedRegs t = fixedRegs initial

theorem leave (o : Start l i a code initial) (e : Epilogue l initial t)
    (saved : SameBytes (byteView (frameState initial).mem) (byteView t.mem) (upper l))
    (loaded : ImageLoaded initial.rip t.mem) :
    ∃ v, Replay initial.rip (continuation initial) t (finishTrace initial) v ∧ v.mem = t.mem ∧
      Returned initial v ∧ v.regs.rax = t.regs.rax := by
  obtain ⟨words,link⟩ := restore_frame o saved
  have top : t.regs.rsp = (stack initial).base := by
    exact e.sp
  have cur : Cursor initial 45 t := ⟨e.pc,e.live,loaded⟩
  obtain ⟨v,path,pc,sp',live,mem,res,regs,machine⟩ := finish o.entry cur top words o.back link
  have platform' := PacketEncode.X86_64.platform_of_kept machine
  exact ⟨v,path,mem,⟨pc,sp',live,regs,platform'.trans e.fixed⟩,res⟩


end Discv5.RequestsResend.X86_64
