import ImportedProofs.Discv5OnNodes.ARM64MatchEntry
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

theorem match_return {u : State} {ys} (entry : RequestMatch.ARM64.Entry u)
    (run : RequestMatch.ARM64.Completed u t ys) : Returned u t := by
  have abi := ARM64.discv5_request_match.equal.abi u t ys entry run
  obtain ⟨pc,sp,machine,reg⟩ := abi
  refine ⟨pc,sp,run.2.2,?_,PacketEncode.ARM64.platform_of_kept machine (reg 18 (by decide))⟩
  intro r lo hi
  have keep : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 30 →
      RequestMatch.ARM64.preservedRegister k = true := by decide +kernel
  exact reg r (keep r lo hi)

theorem match_frame {u : State} {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .request_match) (sitePC initial.pc 34))
    (entry : RequestMatch.ARM64.Entry u)
    (run : RequestMatch.ARM64.Completed u t ys) :
    Setup l code u.mem t.mem := by
  have frame := (ARM64.discv5_request_match.equal.memorySafety u t ys entry run).2.1
  intro q hit
  apply Crypto.ARM64.Imported.read8_of_cell
  apply frame q
  intro stack
  exact (call.find_stack o stack).separate o.envelope o.retire hit

theorem match_post {u : State} {ys} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .request_match) (sitePC initial.pc 34))
    (arg : MatchArgs l i u)
    (data : Supplied l i d u.mem)
    (entry : RequestMatch.ARM64.Entry u)
    (run : RequestMatch.ARM64.Completed u t ys) :
    Pinned l code initial (sitePC initial.pc 34) t ∧
      t.readReg64 (.gpr 0) = (requestAddress l i) ∧
      Unchanged l s.mem t.mem := by
  have value := ARM64.discv5_request_match.equal.reference u t ys entry run
  have frame := match_frame o call entry run
  have done := call.resume (match_return entry run) (fun q hit => frame q (.inl hit))
  refine ⟨done,?_,
    fun q hit => (frame.same q hit).trans (call.setup.same q hit)⟩
  rw [RequestMatch.ARM64.resultAddress,arg.result data,arg.table data] at value
  have slots : RequestMatch.ARM64.slotAddress (l.state+233136) =
      (fun j => (record l j).base) := by
    funext k
    exact offset_record l k
  rw [slots] at value
  exact value

end Discv5.OnNodes.ARM64
