import ImportedProofs.Discv5LookupStart.RISCV64Walking
noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

theorem activate_rule (o : Start p base l i book d code initial) (w : Inv p base l i book d code initial (.copied k) s)
    (guard : Guard p base initial s)
    (grant : Bucket.RISCV64.OrdinaryWordWrite (put (advanceData s (sitePC base 39) .x5 1) .nextPC (fallPC base 39))
      ((lookupArea l k).base+32) (p.physical ((lookupArea l k).base+32)))
    (aligned : ((lookupArea l k).base+32).toNat % 8 = 0)
    (map : Mapped p l (reserve l code) ((lookupArea l k).base+32) 8)
    (access : Guard p base initial (activate p base (lookupArea l k).base s))
    (read : WordRead p (put (activate p base (lookupArea l k).base s) .nextPC (fallPC base 40)) (l.scratch.base+8#64)) :
    Total (Step c) (Audit c) (.body (.activate k)) s (Inv p base l i book d code initial (.scan k 0)) := by
  obtain ⟨parent,data,prior⟩ := w
  obtain ⟨first,middle,fresh⟩ := set_active o parent data guard grant aligned map
  obtain ⟨second,pins,done⟩ := begin_nodes o middle fresh access read
  let t := (activate p base (lookupArea l k).base s)
  have write : Store l (reserve l code) (ramView p s) (ramView p t) ((lookupArea l k).base+32) 8 1 :=
    RequestDispatch.RISCV64.store8 s ((lookupArea l k).base+32) 1 map
  have changed := activation_edit (k := k) o.space write
  exact local_step (first.append second) (by intro h; cases h)
    ⟨pins,done,fun q b miss => (changed q b miss).trans (prior q b miss)⟩
end Discv5.LookupStart.RISCV64
