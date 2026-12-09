import Proofs.Discv5EntrySetRISCV64TraceData

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

private theorem scan_keys (key : List UInt8) (a b : List Discv5.EntrySet.Entry)
    (same : a.map Discv5.EntrySet.Entry.key = b.map Discv5.EntrySet.Entry.key) :
    scan key a = scan key b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [scan]
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at same
      have recursive := ih ys same.2
      simp only [scan,same.1,recursive]

theorem public_outcome {p q : Placement} {s t : Machine} (pub : SamePublic p q s t) :
    decideUpdate (oldEntries p s) (input p s).key =
      decideUpdate (oldEntries q t) (input q t).key := by
  have scanSame := scan_keys (input p s).key (oldEntries p s) (oldEntries q t) pub.keys
  rw [pub.key] at scanSame
  have counts : count p s = count q t := by
    have lengths := congrArg List.length pub.keys
    simpa [oldEntries,entries] using lengths
  have indexSame : chosen p s = chosen q t := by
    have same := congrArg Prod.fst scanSame
    simpa [scan_index,chosen,pub.key] using same
  have matchSame : matched p s = matched q t := by
    have same := congrArg Prod.snd scanSame
    simpa [matched,pub.key] using same
  rw [outcome_native,outcome_native,matchSame,indexSame,counts]

theorem public_return {p q : Placement} {s t u v : Machine} {base : Address} {a b : List Access}
    (left : Entry p s base) (right : Entry q t base)
    (checked : Equal Discv5.Copy.RISCV64.requirements) (pub : SamePublic p q s t)
    (runA : Completed base s u a) (runB : Completed base t v b) :
    u.regs.get? .x10 = v.regs.get? .x10 := by
  have l := (byte_result_universal left checked runA).1.1
  have r := (byte_result_universal right checked runB).1.1
  rw [l,r,public_outcome pub]

end Discv5.EntrySet.RISCV64
