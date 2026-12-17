import ImportedProofs.Discv5OnNodes.X86_64MatchEntry
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

theorem match_return {u : Cpu} {authn : RequestMatch.X86_64.Authority} {ys} (entry : RequestMatch.X86_64.Entry authn u)
    (run : RequestMatch.X86_64.Completed u t ys) : Returned u t := by
  have abi := X86_64.discv5_request_match.equal.abi authn u t ys entry run
  obtain ⟨pc,sp,rbx,rbp,r12,r13,r14,r15,ms,df,xmm,mmx,csr,fs,gs,_⟩ := abi
  refine ⟨pc,sp,ms.trans entry.running,⟨rbx,rbp,r12,r13,r14,r15⟩,?_⟩
  simp only [fixedRegs,Crypto.X86_64.platformState,fs,gs,df,xmm,mmx,csr]

theorem match_frame {u : Cpu} {authn : RequestMatch.X86_64.Authority} {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .request_match) (sitePC initial.rip 34))
    (entry : RequestMatch.X86_64.Entry authn u)
    (run : RequestMatch.X86_64.Completed u t ys) :
    Setup l code (byteView u.mem) (byteView t.mem) := by
  have frame := (X86_64.discv5_request_match.equal.memorySafety authn u t ys entry run).2
  intro q hit
  apply frame q
  intro stack
  exact (call.find_stack o stack).1.separate o.envelope o.retire hit

theorem match_post {u : Cpu} {authn : RequestMatch.X86_64.Authority} {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .request_match) (sitePC initial.rip 34))
    (arg : MatchArgs l i u)
    (data : Supplied l i d (byteView u.mem))
    (entry : RequestMatch.X86_64.Entry authn u)
    (run : RequestMatch.X86_64.Completed u t ys) :
    Pinned l code initial (sitePC initial.rip 34) t ∧
      t.regs.rax = (requestAddress l i) ∧
      Unchanged l (byteView s.mem) (byteView t.mem) := by
  have value := X86_64.discv5_request_match.equal.reference authn u t ys entry run
  have frame := match_frame o call entry run
  have done := call.resume (match_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done,?_,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  rw [RequestMatch.X86_64.resultAddress,arg.result data,arg.table data] at value
  have slots : RequestMatch.X86_64.slotAddress (l.state+233136) =
      (fun j => (record l j).base) := by
    funext k
    exact offset_record l k
  rw [slots] at value
  exact value

end Discv5.OnNodes.X86_64
