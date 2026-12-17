import ImportedProofs.Discv5LookupStart.X86_64Guard
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem Start.head (o : Start l i book d code initial) :
    Search l code initial 0 (sitePC initial.rip 12) (boot initial l) := by
  have retained (base root : Address) (s : Cpu) :
      fixedRegs (table base root s) = fixedRegs s := by
    simp only [table,addRegister,movePC,Flags.add,Flags.fromResult,fixedRegs,Crypto.X86_64.platformState]
  have sp := (setup_cursor initial).2.1
  refine ⟨⟨rfl,sp.trans o.sp,o.work,?_,o.entry.running,fun _ _ => rfl,rfl⟩,rfl,rfl⟩
  rw [boot,retained]
  rfl

end Discv5.LookupStart.X86_64
