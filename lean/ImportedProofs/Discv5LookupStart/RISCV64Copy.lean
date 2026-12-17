import ImportedProofs.Discv5LookupStart.RISCV64Slice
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

variable {u : Machine}

theorem copy_transfer (o : Start p base l i book d code initial) (k : Fin 4) :
    Transfer l (lookupArea l k).base (source initial) 32 := by
  have sub := lookup_inside o.space.valid k
  have part : SendMessage.Within ⟨(lookupArea l k).base,32⟩ (lookupArea l k) := by
    have h := SendMessage.offset_within (off := 0) (n := 32) sub.1
      (by change 0+32 ≤ 1848; decide) (by decide)
    simpa only [SendMessage.Layout.atOffset,BitVec.add_zero] using h
  exact ⟨part.trans sub,o.input.valid,fun q b => o.input.apart k q ⟨b.1,part.2 q b.2⟩⟩

theorem copy_slice (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .copy) (sitePC base 38))
    (arg : CopyArgs l k initial u) : Slice l (lookupArea l k).base (source initial) 32 u := by
  have align := (call.bounds o).2.1
  obtain ⟨v,linkAt⟩ := call.live 0 (by decide)
  change u.regs.get? .x1 = some v at linkAt
  have sp : CandidateInsert.RISCV64.stackPointer u = top l := by
    rw [CandidateInsert.RISCV64.stackPointer,call.sp]
    rfl
  rw [sp] at align
  refine ⟨call.sp,align,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Copy.RISCV64.pointer,Copy.RISCV64.sourcePointer,Copy.RISCV64.count,
    Copy.RISCV64.link,arg.first,arg.second,arg.third,linkAt,Option.getD_some]
  rfl

theorem copy_entry (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .copy) (sitePC base 38))
    (sl : Slice l (lookupArea l k).base (source initial) 32 u) (map : CopyMapping p (childPC base .copy) u (reserve l code)) :
    Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) u := sl.enter (copy_transfer o k) o.space map call.pc

theorem copy_effect {xs} (o : Start p base l i book d code initial)
    (sl : Slice l (lookupArea l k).base (source initial) 32 u)
    (en : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) u) (run : Copy.RISCV64.Call (childPC base .copy) u t xs) :
    Copied l (reserve l code) (lookupArea l k).base (source initial) 32 (ramView p u) (ramView p t) :=
  sl.effect (copy_transfer o k) o.linear.unique en run

end Discv5.LookupStart.RISCV64
