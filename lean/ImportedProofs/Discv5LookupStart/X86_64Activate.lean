import ImportedProofs.Discv5LookupStart.Prepare
import ImportedProofs.Discv5LookupStart.X86_64Stride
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

theorem set_active (o : Start l i book d code initial)
    (h : Selected l code initial k (sitePC initial.rip 29) s)
    (data : Prepared l i book d code k (lookupArea l k).base (byteView s.mem))
    (guard : Guard initial s) :
    let t := activate initial.rip (lookupArea l k).base s
    Replay initial.rip (continuation initial) s (activateTrace initial.rip (lookupArea l k).base) t ∧
      Selected l code initial k (sitePC initial.rip 30) t ∧
      Scanned l i book d (reserve l code) k 0 (byteView t.mem) := by
  let t := activate initial.rip (lookupArea l k).base s
  have cell := active_inside o.space.valid k
  have sep : ∀ r < 8, ¬(callerCode initial).Contains (((lookupArea l k).base+32)+BitVec.ofNat 64 r) := by
    intro r hr bad
    apply (o.space.text _ (.inl (.inl (o.image _ bad)))).2
    apply Or.inr
    apply Or.inl
    apply cell.2
    exact mem_byte cell.1 hr
  obtain ⟨path,ct⟩ := activate_run o.entry (h.toPinned.cursor o guard) h.loc sep
  have write : Store l (reserve l code) (byteView s.mem) (byteView t.mem) ((lookupArea l k).base+32) 8 1 :=
    RequestDispatch.X86_64.store8 s.mem ((lookupArea l k).base+32) 1
  have same := (write.edit cell.1).text o.space cell
  have kept : Pinned l code initial (sitePC initial.rip 30) t := by
    refine ⟨ct.pc,h.sp,h.work,
      h.fixed,h.live,?_,h.target⟩
    intro q hit
    exact (same q (.inl (.inl hit))).trans (h.frame q hit)
  exact ⟨path,⟨kept,h.loc⟩,data.activate write⟩

end Discv5.LookupStart.X86_64
