import ImportedProofs.Discv5LookupStart.RISCV64Mapping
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

theorem insert_entry {u : Machine} (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .candidate_insert) (sitePC base 52))
    (arg : InsertArgs l k n u) (loans : Loans p l k n u) (small : n < NodeFind.slotCount)
    (map : InsertMapping p u (childPC base .candidate_insert) code) : CandidateInsert.RISCV64.Entry p u (childPC base .candidate_insert) := by
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have v := o.space.valid
  obtain ⟨work,localId,node,area⟩ := loans.valid v small
  have outside (q : Address) (hit : (CandidateInsert.RISCV64.callerStack u).Contains q ∨ (CandidateInsert.RISCV64.childStack u).Contains q) :
      ¬ (borrow l code q ∨ Reply.Data l q) :=
    (call.insert_stack o hit).separate o.envelope o.space
  have lookup (q : Address) (b : (CandidateInsert.RISCV64.lookupLoan u).Contains q) :
      Reply.Data l q := by
    rw [loans.area] at b
    exact .inl ((lookup_inside v k).2 q b)
  have linkReg : u.regs.get? .x1 = some (link u) := by
    obtain ⟨value,hv⟩ := call.live 0 (by decide)
    change u.regs.get? .x1 = some value at hv
    rw [link,hv]
    rfl
  have len : l.stateArea.bytes = 245392 := rfl
  have lookupAligned : (CandidateInsert.RISCV64.lookup u).toNat % 8 = 0 := by
    rw [loans.loc]
    exact (SendMessage.offset_aligned (off := 238000+1848*k.val) (n := 1848)
      v.state (by omega) (by decide) (by omega)).2
  have contextAligned : (CandidateInsert.RISCV64.context u).toNat % 8 = 0 := by
    rw [CandidateInsert.RISCV64.context,loans.work]
    exact (SendMessage.offset_aligned (off := 8) (n := 8)
      v.scratch (by have := v.room; omega) (by decide) (by decide)).2
  have stable (q : Address) (b : CandidateInsert.RISCV64.Writable u q) :
      ¬ (CandidateInsert.RISCV64.contextLoan u).Contains q ∧ ¬ (CandidateInsert.RISCV64.localLoan p u).Contains q ∧ ¬ (CandidateInsert.RISCV64.nodeLoan u).Contains q := by
    have miss (hit : (CandidateInsert.RISCV64.contextLoan u).Contains q ∨ (CandidateInsert.RISCV64.localLoan p u).Contains q ∨ (CandidateInsert.RISCV64.nodeLoan u).Contains q) : False := by
      obtain ⟨data,apart⟩ := loans.unchanged o.space small hit
      exact b.elim (fun a => outside q (.inl a) (.inr data)) fun w =>
        w.elim (fun a => outside q (.inr a) (.inr data)) apart
    exact ⟨fun a => miss (.inl a),fun a => miss (.inr (.inl a)),fun a => miss (.inr (.inr a))⟩
  exact {
    textValid := map.textValid
    textDisjoint := map.textDisjoint
    alignment := map.alignment
    calleeBelow := map.calleeBelow
    loaded := map.loaded
    calleeLoaded := map.calleeLoaded
    linkAligned := map.linkAligned
    linkExecutable := map.linkExecutable
    linkOutside := map.linkOutside
    platform := map.platform
    contextValid := work
    localValid := localId
    nodeValid := node
    lookupValid := area
    countLimit := loans.bound
    stackAligned := aligned
    stackBelow := by omega
    pc := call.pc
    contextReg := by rw [loans.work]; exact arg.first
    lookupReg := by rw [loans.loc]; exact arg.second
    nodeReg := by rw [loans.node]; exact arg.third
    lookupAligned := lookupAligned
    contextAligned := contextAligned
    stackReg := by rw [CandidateInsert.RISCV64.stackPointer,call.sp]; rfl
    stableSeparate := stable
    stackSeparate := fun q hit b => outside q hit (.inr (lookup q b))
    saved := call.live
    linkReg := linkReg }

end Discv5.LookupStart.RISCV64
