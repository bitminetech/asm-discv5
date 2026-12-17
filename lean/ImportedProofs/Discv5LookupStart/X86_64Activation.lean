import ImportedProofs.Discv5LookupStart.X86_64Walking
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

variable {c : Driver l i book d code initial}

theorem activate_rule (o : Start l i book d code initial) (w : Inv l i book d code initial (.copied k) s)
    (guard : Guard initial s)
    (access : Guard initial (activate initial.rip (lookupArea l k).base s)) :
    Total (Step c) (Audit auth c) (.body (.activate k)) s (Inv l i book d code initial (.scan k 0)) := by
  obtain ⟨parent,data,prior⟩ := w
  obtain ⟨first,middle,fresh⟩ := set_active o parent data guard
  obtain ⟨second,pins,done⟩ := begin_nodes o middle fresh access
  let t := (activate initial.rip (lookupArea l k).base s)
  have write : Store l (reserve l code) (byteView s.mem) (byteView t.mem) ((lookupArea l k).base+32) 8 1 :=
    RequestDispatch.X86_64.store8 s.mem ((lookupArea l k).base+32) 1
  have changed := activation_edit (k := k) o.space write
  exact local_step (first.append second) (by intro h; cases h)
    ⟨pins,done,fun q b miss => (changed q b miss).trans (prior q b miss)⟩
end Discv5.LookupStart.X86_64
