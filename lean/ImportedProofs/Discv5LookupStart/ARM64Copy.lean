import ImportedProofs.Discv5LookupStart.ARM64Slice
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

variable {u : State}

theorem copy_transfer (o : Start l i book d code initial) (k : Fin 4) :
    Transfer l (lookupArea l k).base (source initial) 32 := by
  have sub := lookup_inside o.space.valid k
  have part : SendMessage.Within ⟨(lookupArea l k).base,32⟩ (lookupArea l k) := by
    have h := SendMessage.offset_within (off := 0) (n := 32) sub.1
      (by change 0+32 ≤ 1848; decide) (by decide)
    simpa only [SendMessage.Layout.atOffset,BitVec.add_zero] using h
  exact ⟨part.trans sub,o.input.valid,fun q b => o.input.apart k q ⟨b.1,part.2 q b.2⟩⟩

theorem copy_slice (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.pc .copy) (sitePC initial.pc 33))
    (arg : CopyArgs l k initial u) : Slice l (lookupArea l k).base (source initial) 32 u := by
  have align := (call.bounds o).2.1
  refine ⟨align,call.live,arg.first,arg.second,?_⟩
  change (u.readReg64 (.gpr 2)).toNat = _
  rw [arg.third]
  rfl

theorem copy_entry (o : Start l i book d code initial)
    (sl : Slice l (lookupArea l k).base (source initial) 32 u) (map : CopyMapping u (reserve l code)) :
    Copy.ARM64.Entry u := sl.enter (copy_transfer o k) o.space map

theorem copy_effect {xs} (o : Start l i book d code initial)
    (sl : Slice l (lookupArea l k).base (source initial) 32 u)
    (en : Copy.ARM64.Entry u) (run : Copy.ARM64.Completed u t xs) :
    Copied l (reserve l code) (lookupArea l k).base (source initial) 32 u.mem t.mem :=
  sl.effect (copy_transfer o k) en run

end Discv5.LookupStart.ARM64
