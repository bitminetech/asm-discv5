import ImportedProofs.Discv5RequestEnd.Loans
import ImportedProofs.Discv5RequestEnd.X86_64Needle
namespace Discv5.NodeFind.X86_64
open X86 Discv5.Baseline

structure RequestEndHost (code : Address → Prop) (authority : Authority) (s : Cpu) : Prop where
  callerImage : ImageLoaded s.rip s.mem
  calleeImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (target s.rip) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeCodeValid : (calleeCode s).Valid
  calleeBelow : 7696 ≤ s.rip.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  callerExecutable : Executable authority.toAuthority (callerCode s)
  calleeExecutable : Executable authority.toAuthority (calleeCode s)
  contextReadable : Readable authority.toAuthority (contextLoan s)
  needleReadable : Readable authority.toAuthority (needleLoan s)
  tableReadable : Readable authority.toAuthority (tableLoan s)
  stackReadable : Readable authority.toAuthority (stack s)
  stackWritable : ∀ addr, (stack s).Contains addr → authority.write addr
  returnReadable : Readable authority.toAuthority (returnSlot s)
  returnExecutable : authority.exec (continuation s)
  returnSeparate : ¬(callerCode s).Contains (continuation s) ∧ ¬(calleeCode s).Contains (continuation s)
  text : ∀ q, (callerCode s).Contains q ∨ (calleeCode s).Contains q → code q

end Discv5.NodeFind.X86_64

namespace Discv5.CandidateFind.X86_64
open X86 Discv5.Baseline
open Discv5.Reference.CandidateFind

structure RequestEndHost (code : Address → Prop) (authority : Authority) (s : Cpu) : Prop where
  callerImage : ImageLoaded s.rip s.mem
  calleeImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (target s.rip) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeCodeValid : (calleeCode s).Valid
  calleeBelow : 11072 ≤ s.rip.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  callerExecutable : Executable authority.toAuthority (callerCode s)
  calleeExecutable : Executable authority.toAuthority (calleeCode s)
  needleReadable : Readable authority.toAuthority (needleLoan s)
  tableReadable : Readable authority.toAuthority (tableLoan s)
  stackReadable : Readable authority.toAuthority (stack s)
  stackWritable : ∀ addr, (stack s).Contains addr → authority.write addr
  returnReadable : Readable authority.toAuthority (returnSlot s)
  returnExecutable : authority.exec (continuation s)
  returnSeparate : ¬(callerCode s).Contains (continuation s) ∧ ¬(calleeCode s).Contains (continuation s)
  text : ∀ q, (callerCode s).Contains q ∨ (calleeCode s).Contains q → code q

end Discv5.CandidateFind.X86_64

namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : Cpu} {dest stop : Address}

theorem Handoff.find_stack (call : Handoff l code s u dest stop)
    (o : Start l i book d code initial) (hit : (NodeFind.X86_64.stack u).Contains q) :
    LookupStart.Below l q ∧ q.toNat < u.regs.rsp.toNat := by
  obtain ⟨low,_,hi⟩ := call.bounds o
  change (u.regs.rsp-64#64).toNat ≤ q.toNat ∧ q.toNat < (u.regs.rsp-64#64).toNat + 64 at hit
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ u.regs.rsp.toNat; omega),
    show (64#64).toNat = 64 by rfl] at hit
  unfold LookupStart.Below
  omega

theorem Handoff.search_stack (call : Handoff l code s u dest stop)
    (o : Start l i book d code initial) (hit : (CandidateFind.X86_64.stack u).Contains q) :
    LookupStart.Below l q ∧ q.toNat < u.regs.rsp.toNat :=
  call.find_stack o hit

end Discv5.RequestEnd.X86_64
