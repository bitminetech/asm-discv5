import ImportedProofs.Discv5LookupStart.Prepare
import ImportedProofs.Discv5LookupStart.ARM64Stride
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem set_active (o : Start l i book d code initial)
    (h : Selected l code initial k (sitePC initial.pc 33) s)
    (data : Prepared l i book d code k (lookupArea l k).base s.mem)
    (guard : Guard initial s)
    (grant : s.mem.canWrite ((lookupArea l k).base+32) 8 = true) :
    let t := activate initial.pc (lookupArea l k).base s
    Replay initial.pc (continuation initial) s (activateTrace initial.pc (lookupArea l k).base) t ∧
      Selected l code initial k (sitePC initial.pc 35) t ∧
      Scanned l i book d (reserve l code) k 0 t.mem := by
  let t := activate initial.pc (lookupArea l k).base s
  have cell := active_inside o.space.valid k
  have sep : ∀ r < 8, ¬(callerCode initial).Contains (((lookupArea l k).base+32)+BitVec.ofNat 64 r) := by
    intro r hr bad
    apply (o.space.text _ (.inl (.inl (o.image _ bad)))).2
    apply Or.inr
    apply Or.inl
    apply cell.2
    exact mem_byte cell.1 hr
  obtain ⟨path,ct⟩ := activate_run o.entry (h.toPinned.cursor o guard) h.loc grant sep
  have write : Store l (reserve l code) s.mem t.mem ((lookupArea l k).base+32) 8 1 :=
    RequestDispatch.ARM64.store8 s.mem ((lookupArea l k).base+32) 1
  have same := (write.edit cell.1).text o.space cell
  have kept : Pinned l code initial (sitePC initial.pc 35) t := by
    refine ⟨ct.pc,h.sp,h.work,
      h.fixed,h.live,?_,h.target⟩
    intro q hit
    exact (same q (.inl (.inl hit))).trans (h.frame q hit)
  exact ⟨path,⟨kept,h.loc⟩,data.activate write⟩

end Discv5.LookupStart.ARM64
