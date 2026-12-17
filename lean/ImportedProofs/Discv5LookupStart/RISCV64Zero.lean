import ImportedProofs.Discv5LookupStart.RISCV64Restore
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

theorem ZeroArgs.dest (arg : ZeroArgs l k u) :
    StoreBE.RISCV64.pointer u = (lookupArea l k).base ∧ (Zero.RISCV64.count u).toNat = 1848 := by
  refine ⟨by rw [StoreBE.RISCV64.pointer,arg.first]; rfl,?_⟩
  rw [Zero.RISCV64.count,arg.second]
  rfl

theorem zero_entry (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .zero) (sitePC base 34))
    (arg : ZeroArgs l k u) (b : RequestStart.RISCV64.ClearMapping p (childPC base .zero) u (reserve l code)) : Zero.RISCV64.Entry (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) u := by
  have g := o.space
  have region := lookup_inside g.valid k
  have align := (call.bounds o).2.1
  obtain ⟨ptr,size⟩ := arg.dest
  have dst : Zero.RISCV64.output u = native (lookupArea l k) := by
    rw [Zero.RISCV64.output,ptr,size]; rfl
  refine ⟨b.env,b.loaded,b.valid,?_,?_,b.aligned,call.pc,?_,?_,⟨_,?_,align⟩,?_,
    b.linkAligned,b.resume,b.outside⟩
  · rw [dst]; exact region.1
  · rw [dst]
    exact fun q a put => (g.text q (b.text q a)).2 (.inr (.inl (region.2 q put)))
  · rw [ptr]; exact arg.first
  · rw [Zero.RISCV64.count,arg.second]; rfl
  · rw [CandidateInsert.RISCV64.stackPointer,call.sp]; rfl
  · obtain ⟨value,hv⟩ := call.live 0 (by decide)
    change u.regs.get? .x1 = some value at hv
    rw [StoreBE.RISCV64.link,hv]
    rfl

theorem zero_write {xs} (o : Start p base l i book d code initial) (arg : ZeroArgs l k u)
    (en : Zero.RISCV64.Entry (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) u) (run : Zero.RISCV64.Completed (childPC base .zero) u t xs) :
    (∀ j < 1848, (ramView p t).read8 ((lookupArea l k).base+BitVec.ofNat 64 j) = 0) ∧
    (∀ q, Reply.footprint l (reserve l code) q → ¬(lookupArea l k).Contains q →
      (ramView p t).read8 q = (ramView p u).read8 q) := by
  have written := (RISCV64.discv5_zero.equal.reference (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) u t xs en run).2
  obtain ⟨ptr,size⟩ := arg.dest
  have sub := lookup_inside o.space.valid k
  constructor
  · intro j hj
    have hit := mem_byte sub.1 hj
    have value := written ((lookupArea l k).base+BitVec.ofNat 64 j) (by rw [Zero.RISCV64.output,ptr,size]; exact hit)
    rw [ptr,size,Zero.reference,if_pos (show (lookupArea l k).base.toNat ≤ ((lookupArea l k).base+BitVec.ofNat 64 j).toNat ∧
      ((lookupArea l k).base+BitVec.ofNat 64 j).toNat < (lookupArea l k).base.toNat + 1848 from hit)] at value
    exact value
  · intro q area miss
    have safe := (RISCV64.discv5_zero.equal.memorySafety (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) u t xs en run).2.2
    have outside := safe (p.physical q).toNat (by
      rintro ⟨j,hj,eq⟩
      rw [Zero.RISCV64.output] at hj
      change j < (Zero.RISCV64.count u).toNat at hj
      rw [size] at hj
      rw [ptr] at eq
      have b := mem_byte sub.1 hj
      have same := o.linear.unique _ _ area (o.space.data (.inl (sub.2 _ b))).1 (BitVec.eq_of_toNat_eq eq)
      exact miss (same.symm ▸ b))
    exact congrArg (fun z : Option (BitVec 8) => z.getD 0) outside

end Discv5.LookupStart.RISCV64
