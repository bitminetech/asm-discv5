import ImportedProofs.Discv5RequestsResend.X86_64Pins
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

theorem init_fixed (initial : Cpu) (l : Layout) : fixedRegs (boot initial l) = fixedRegs initial := by
  have move (t : Cpu) (d : GPR) (v pc : Address) : fixedRegs (movePC t d v pc) = fixedRegs t := rfl
  have add (t : Cpu) (d : GPR) (v pc : Address) : fixedRegs (addRegister t d v pc) = fixedRegs t := rfl
  simp only [boot,first,table,setupCall,move,add]
  rfl

theorem Start.head (o : Start l i a code initial) :
    Searching l a code initial 0 (sitePC initial.rip 12) (boot initial l) := by
  have sp := (setup_cursor initial).2.1
  refine ⟨rfl,?_,o.work,rfl,init_fixed initial l,o.entry.running,fun _ _ => rfl,o.peer,rfl⟩
  exact (congrArg (· - 8#64) sp).trans o.sp

end Discv5.RequestsResend.X86_64
