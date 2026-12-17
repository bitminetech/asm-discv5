import ImportedProofs.Discv5RequestEnd.RISCV64FindEntry
noncomputable section

namespace Discv5.RequestEnd.RISCV64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem search_entry {u : Machine} {r : Fin 32} (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .candidate_find) (sitePC base 60))
    (arg : SearchArgs l i.lookup.lookup initial u)
    (data : Released l i book d code r (ramView p u))
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (host : CandidateFind.RISCV64.RequestEndHost code p u (childPC base .candidate_find)) :
    CandidateFind.RISCV64.Entry p u (childPC base .candidate_find) := by
  have v := o.space.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have idArea : SendMessage.Within (⟨CandidateFind.RISCV64.needle u,32⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.needle o]
    exact data.layout.id_area v
  have needle (q : Address) (hit : (CandidateFind.RISCV64.needleLoan u).Contains q) : Reply.Data l q :=
    .inl (idArea.2 q hit)
  have area : SendMessage.Within (⟨CandidateFind.RISCV64.lookup u,1848⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.lookup]
    exact lookup_inside v _
  have table (q : Address) (hit : (CandidateFind.RISCV64.tableLoan u).Contains q) : Reply.Data l q :=
    .inl (area.2 q hit)
  have apart (q : Address) (hit : (CandidateFind.RISCV64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.search_stack o hit).separate o.envelope o.space
    exact fun h => sep (h.imp_left Or.inl)
  exact {
    pc := call.pc
    alignment := host.alignment
    callerValid := host.callerValid
    calleeValid := host.calleeValid
    calleeBelow := host.calleeBelow
    callerLoaded := host.callerLoaded
    calleeLoaded := host.calleeLoaded
    codeApart := host.codeApart
    stackReg := by rw [CandidateFind.RISCV64.stackPointer,call.sp]; rfl
    stackAligned := aligned
    stackLower := by change 112 ≤ (stackPointer u).toNat; omega
    stackApart := by
      intro q stack
      have exclude := apart q stack
      refine ⟨fun text => exclude (.inl (host.text q text)),?_⟩
      rintro (tab|id)
      · exact exclude (.inr (table q tab))
      · exact exclude (.inr (needle q id))
    leftReg := by rw [CandidateFind.RISCV64.lookup,arg.first]; rfl
    rightReg := by rw [CandidateFind.RISCV64.needle,arg.second]; rfl
    tableValid := area.1
    needleValid := idArea.1
    countAligned := by
      rw [CandidateFind.RISCV64.countAddress,arg.lookup]
      have len : l.stateArea.bytes = 245392 := rfl
      change (l.state + BitVec.ofNat 64 (238000+1848 * i.lookup.lookup.val) + 48#64).toNat % 8 = 0
      rw [BitVec.add_assoc,show 48#64 = BitVec.ofNat 64 48 from rfl,← BitVec.ofNat_add]
      exact (SendMessage.offset_aligned (off := 238000+1848 * i.lookup.lookup.val+48) (n := 8)
        v.state (by omega) (by decide) (by omega)).2
    countLimit := by rw [arg.count data purpose active]; exact (data.layout.valid purpose active).1
    linkReg := by
      obtain ⟨value,hv⟩ := call.live 0 (by decide)
      change u.regs.get? .x1 = some value at hv
      rw [link,hv]
      rfl
    linkAligned := host.linkAligned
    linkExecutable := host.linkExecutable
    linkApart := ⟨host.outside,fun z small hit => apart _ hit (.inl (host.resume z small))⟩
    saved := call.live
    platform := host.platform }

end Discv5.RequestEnd.RISCV64
