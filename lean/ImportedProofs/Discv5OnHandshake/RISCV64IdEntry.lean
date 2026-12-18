import ImportedProofs.Discv5OnHandshake.Identity
import ImportedProofs.Discv5OnHandshake.RISCV64Back
import Equal.Discv5ByteEqualRISCV64
import ImportedProofs.Discv5PacketEncode.RISCV64Platform

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open ENRDecode (CheckedRecord)
open Discv5.Model.ByteEqual.RISCV64
open Discv5.Requirements.ByteEqual.RISCV64
open PacketEncode.RISCV64 (fixedRegs ramView)
open LogDistance.RISCV64 (Machine)
open Bucket.RISCV64 (Placement view)

set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {r : CheckedRecord} {s t : Machine} {p : Placement}

structure IdHost (p : Placement) (l : Layout) (s : Machine) : Prop where
  environment : ReplayEnvironment (view p s) s (pc s)
    ⟨l.scratch.base+2264,32⟩ ⟨l.scratch.base+176,32⟩
  aligned : (pc s).toNat % entryAlignment = 0
  even : Sail.BitVec.access (link s) 0 = 0#1
  executable : p.executable (link s)
  outside : ∀ site ∈ Model.ByteEqual.RISCV64.sites, link s ≠ pc s + BitVec.ofNat 64 site.offset

theorem id_args (call : AtChild base l q .equal s) (work : q.work = l.scratch.base) :
    left s = l.scratch.base+2264 ∧ right s = l.scratch.base+176 ∧ count s = 32 := by
  have a := call.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    and_true,work] at a
  simp only [left,right,count,remaining,a.1,a.2.1,a.2.2,Option.getD_some]
  exact ⟨trivial,trivial,rfl⟩

theorem id_value (call : AtChild base l q .equal s) (work : q.work = l.scratch.base)
    (pair : IdPair l i r (ramView p s)) : referenceResult (view p s) s = identityBit i r := by
  obtain ⟨one,two,n⟩ := id_args call work
  rw [referenceResult,one,two,n]
  exact pair.compare

theorem id_entry (v : l.Valid d) (call : AtChild base l q .equal s)
    (work : q.work = l.scratch.base) (host : IdHost p l s) : Entry (view p s) s := by
  obtain ⟨one,two,n⟩ := id_args call work
  have a := identity_area v
  have b := (put_areas v).id
  have lv : (leftExtent s).Valid := by rw [leftExtent,one,n]; exact a.1
  have rv : (rightExtent s).Valid := by rw [rightExtent,two,n]; exact b.1
  have args := call.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    and_true,work] at args
  refine ⟨?_,host.aligned,?_,by rw [one]; exact args.1,by rw [two]; exact args.2.1,?_,?_,
    lv,rv,⟨_,call.sp,call.aligned⟩,host.even,host.executable,host.outside⟩
  · rw [leftExtent,rightExtent,one,two,n]
    exact host.environment
  · simp only [pc,call.pc,Option.getD_some]
  · simp only [remaining,args.2.2,Option.getD_some]
  · simp only [link,call.link,Option.getD_some]

end Discv5.OnHandshake.RISCV64
