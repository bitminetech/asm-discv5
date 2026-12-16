import ImportedProofs.Discv5OnPing.RISCV64Ready

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open PacketEncode.RISCV64 (fixedRegs)

theorem Prepared.scalar {j : SiteIndex} {a : Id} {v : Word} {xs}
    (o : Start p base l i r code initial) (ready : Prepared p base l r code initial j a s)
    (args : ScalarArgs l a v s)
    (bound : a.length + (RLPUInt.reference v).length ≤ (response r).payload.length)
    (entry : RLPUInt.RISCV64.Entry (scalarLayout p) s (childPC base .scalar))
    (run : RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) s t xs) :
    Writing p base l r code initial j (a ++ (RLPUInt.reference v)) t := by
  have abi := links.scalar.abi (scalarLayout p) s (childPC base .scalar) t xs entry run
  have keep := abi.2.2.2
  obtain ⟨ptr,put⟩ := scalar_effect links.scalar args (slice o.space bound) o.space o.distinct entry run
  have frame := ready.frame.trans (put.frame o.space bound)
  have stored := put.stored o.space bound ready.stored
  have ra : RLPUInt.RISCV64.link s = sitePC base j := Option.some.inj (args.linkReg.symm.trans ready.back)
  have reg := keep.protectedRegisters
  refine ⟨abi.1.trans (congrArg some ra),abi.2.1.trans (args.known.trans (congrArg some args.sp)),
    (reg .x26 (by decide)).trans ready.work,(reg .x18 (by decide)).trans ready.endpoint,
    ?_,ptr,frame,stored,?_⟩
  exact (show fixedRegs t = fixedRegs s from
    Prod.ext (reg .x3 (by decide)) (reg .x4 (by decide))).trans ready.fixed
  intro j hj nz
  obtain ⟨v,hv⟩ := ready.carried j hj nz
  refine ⟨v,Eq.trans ?_ hv⟩
  have split : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reg .x8 (by decide)
  · exact reg .x9 (by decide)
  · exact reg .x18 (by decide)
  · exact reg .x19 (by decide)
  · exact reg .x20 (by decide)
  · exact reg .x21 (by decide)
  · exact reg .x22 (by decide)
  · exact reg .x23 (by decide)
  · exact reg .x24 (by decide)
  · exact reg .x25 (by decide)
  · exact reg .x26 (by decide)
  · exact reg .x27 (by decide)

theorem Prepared.bytes {j : SiteIndex} {xs}
    (o : Start p base l i r code initial) (ready : Prepared p base l r code initial j (mid r) s)
    (args : BytesArgs p l r s)
    (bound : (mid r).length + r.ipBytes.length ≤ (response r).payload.length)
    (entry : RLPBytes.RISCV64.Entry (ReqidOut.RISCV64.layout p) s (childPC base .bytes))
    (run : RLPBytes.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .bytes) s t xs) :
    Writing p base l r code initial j ((mid r) ++ r.ipBytes) t := by
  have abi := links.bytes.abi (ReqidOut.RISCV64.layout p) s (childPC base .bytes) t xs entry run
  have keep := abi.2.2.2
  obtain ⟨ptr,put⟩ := bytes_effect links.bytes args (slice o.space bound) o.space o.distinct entry run
  have frame := ready.frame.trans (put.frame o.space bound)
  have stored := put.stored o.space bound ready.stored
  have ra : RLPBytes.RISCV64.link s = sitePC base j := Option.some.inj (args.linkReg.symm.trans ready.back)
  have reg := keep.protectedRegisters
  refine ⟨abi.1.trans (congrArg some ra),abi.2.1.trans (args.known.trans (congrArg some args.sp)),
    (reg .x26 (by decide)).trans ready.work,(reg .x18 (by decide)).trans ready.endpoint,
    ?_,ptr,frame,stored,?_⟩
  exact (show fixedRegs t = fixedRegs s from
    Prod.ext (reg .x3 (by decide)) (reg .x4 (by decide))).trans ready.fixed
  intro j hj nz
  obtain ⟨v,hv⟩ := ready.carried j hj nz
  refine ⟨v,Eq.trans ?_ hv⟩
  have split : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reg .x8 (by decide)
  · exact reg .x9 (by decide)
  · exact reg .x18 (by decide)
  · exact reg .x19 (by decide)
  · exact reg .x20 (by decide)
  · exact reg .x21 (by decide)
  · exact reg .x22 (by decide)
  · exact reg .x23 (by decide)
  · exact reg .x24 (by decide)
  · exact reg .x25 (by decide)
  · exact reg .x26 (by decide)
  · exact reg .x27 (by decide)

end Discv5.OnPing.RISCV64
