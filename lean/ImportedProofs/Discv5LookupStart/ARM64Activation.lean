import ImportedProofs.Discv5LookupStart.ARM64Walking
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

variable {c : Driver l i book d code initial}

theorem activate_rule (o : Start l i book d code initial) (w : Inv l i book d code initial (.copied k) s)
    (guard : Guard initial s)
    (grant : s.mem.canWrite ((lookupArea l k).base+32) 8 = true)
    (access : Guard initial (activate initial.pc (lookupArea l k).base s))
    (read : (activate initial.pc (lookupArea l k).base s).mem.canRead (l.scratch.base+8#64) 8 = true) :
    Total (Step c) (Audit c) (.body (.activate k)) s (Inv l i book d code initial (.scan k 0)) := by
  obtain ⟨parent,data,prior⟩ := w
  obtain ⟨first,middle,fresh⟩ := set_active o parent data guard grant
  obtain ⟨second,pins,done⟩ := begin_nodes o middle fresh access read
  let t := (activate initial.pc (lookupArea l k).base s)
  have write : Store l (reserve l code) s.mem t.mem ((lookupArea l k).base+32) 8 1 :=
    RequestDispatch.ARM64.store8 s.mem ((lookupArea l k).base+32) 1
  have changed := activation_edit (k := k) o.space write
  exact local_step (first.append second) (by intro h; cases h)
    ⟨pins,done,fun q b miss => (changed q b miss).trans (prior q b miss)⟩
end Discv5.LookupStart.ARM64
