import ImportedProofs.Discv5RequestEnd.X86_64SearchEntry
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

theorem find_return {u : Cpu} {authn : NodeFind.X86_64.Authority} {ys} (entry : NodeFind.X86_64.Entry authn u)
    (run : NodeFind.X86_64.Completed u t ys) : Returned u t := by
  have abi := X86_64.discv5_node_find.equal.abi authn u t ys entry run
  obtain ⟨pc,sp,rbx,rbp,r12,r13,r14,r15,ms,df,xmm,mmx,csr,fs,gs,_⟩ := abi
  refine ⟨pc,sp,ms.trans entry.running,⟨rbx,rbp,r12,r13,r14,r15⟩,?_⟩
  simp only [fixedRegs,Crypto.X86_64.platformState,fs,gs,df,xmm,mmx,csr]

theorem search_return {u : Cpu} {authn : CandidateFind.X86_64.Authority} {ys} (entry : CandidateFind.X86_64.Entry authn u)
    (run : CandidateFind.X86_64.Completed u t ys) : Returned u t := by
  have abi := X86_64.discv5_candidate_find.equal.abi authn u t ys entry run
  have ambient := (CandidateFind.X86_64.post X86_64.discv5_equal.equal entry run).2.2.2.1
  exact ⟨abi.1,abi.2.1,abi.2.2.1,abi.2.2.2,by have same := congrArg fixedRegs ambient; exact same⟩

end Discv5.RequestEnd.X86_64
