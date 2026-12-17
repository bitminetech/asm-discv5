import ImportedProofs.Discv5LookupStart.Trail
import ImportedProofs.Discv5LookupStart.X86_64Copy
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

theorem zero_post {xs} {u : Cpu} (o : Start l i book d code initial)
    (parent : Selected l code initial k (sitePC initial.rip 22) s) (call : Handoff l code s u (childPC initial.rip .zero) (sitePC initial.rip 25))
    (data : Before l i book d code (source initial) (byteView s.mem))
    (stable : LookupAdvance.Unchanged l (byteView initial.mem) (byteView s.mem)) (pick : vacant i = some k)
    (arg : ZeroArgs l k u)
    (en : Zero.X86_64.Entry (RequestStart.X86_64.zeroAuthority auth) u) (run : Zero.X86_64.Completed u t xs) :
    Selected l code initial k (sitePC initial.rip 25) t ∧
      Prepared l i book d code k (source initial) (byteView t.mem) ∧
      Mutation l (lookupArea l k) (byteView initial.mem) (byteView t.mem) := by
  obtain ⟨clear,stableBytes⟩ := zero_write o arg en run
  obtain ⟨change,text⟩ := Setup.trail o.space (lookup_inside o.space.valid k) call.setup stableBytes
  have saved := call.resume (zero_return en run) text
  have keep := fun a b => (text a b).trans (call.setup a (.inl b))
  exact ⟨saved.select parent,data.clear pick o.input clear change (fun q h => keep q (.inl h)),
    fun q b miss => (change q b miss).trans (stable q b)⟩

theorem copy_post {xs} {u : Cpu} (o : Start l i book d code initial)
    (parent : Selected l code initial k (sitePC initial.rip 25) s) (call : Handoff l code s u (childPC initial.rip .copy) (sitePC initial.rip 29))
    (data : Prepared l i book d code k (source initial) (byteView s.mem))
    (prior : Mutation l (lookupArea l k) (byteView initial.mem) (byteView s.mem))
    (sl : Slice l (lookupArea l k).base (source initial) 32 u)
    (en : Copy.X86_64.Entry (copyAuthority auth) u) (run : Copy.X86_64.Completed u t xs) :
    Selected l code initial k (sitePC initial.rip 29) t ∧
      Prepared l i book d code k (lookupArea l k).base (byteView t.mem) ∧
      Mutation l (lookupArea l k) (byteView initial.mem) (byteView t.mem) := by
  have copied := copy_effect o sl en run
  obtain ⟨change,text⟩ := Setup.trail o.space (copy_transfer o k).output call.setup copied.stable
  have saved := call.resume (copy_return en run) text
  exact ⟨saved.select parent,data.copy (fun j hj => (copied.byte j hj).trans
    (call.setup.read o.input j hj)) change,prior.slide change (prefix_inside o.space.valid k)⟩

end Discv5.LookupStart.X86_64
