import ImportedProofs.Secp256k1Sign.StepSavedHandlerX86_64
import ImportedProofs.Secp256k1Sign.StepQueryHostX86_64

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

open Discv5.Step.X86_64 (Entered HandlerFrame unread saved_handler)

variable {buf : OnDatagram.Buffers} {size count : Nat} {mode : Step.X86_64.LinkLayout}
  {origin : Address} {target : Vector UInt8 32} {caller : Cpu}
  {auth : MsgFinish.X86_64.Authority} {c : Driver l i book d code (Step.X86_64.invoke mode origin (.lookup target) caller)}

variable {P : BitVec 64 → Prop}

theorem Boundary.step (h : Boundary auth c)
    (entered : Entered mode origin buf (.lookup target) size (Step.X86_64.invoke mode origin (.lookup target) caller))
    (off : ∀ a, unread P caller count a → ∀ k < 8, a ≠ caller.regs.rsp-8 + BitVec.ofNat 64 k)
    (retained : ∀ a, unread P caller count a → code a) :
    ∃ es out, Execution c es out ∧ Settlement auth c es out ∧ RaceFree auth c es out ∧
      HandlerFrame P origin (.lookup target) caller out count := by
  obtain ⟨es,out,run⟩ := h.env.complete.1
  have safe := race_free h run
  have ret := (h.env.complete.2 _ _ run).2.1
  refine ⟨es,out,run,settled h run,safe,?_⟩
  refine saved_handler entered ret.pc ret.sp ret.running ret.saved off ?_
  intro a ha
  have eq := safe.text _ (retained a ha)
  rwa [Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read] at eq

end Discv5.LookupStart.X86_64
