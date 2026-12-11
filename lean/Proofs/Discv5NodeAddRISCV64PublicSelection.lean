import Proofs.Discv5NodeAddRISCV64Selection
import Proofs.Discv5NodeAddRISCV64PublicCount

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)
open Discv5.Reference.NodeCount (resultAddress)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem public_selected_free {p q : Placement} {a b : Machine}
    {left right : EthLib.Networking.Enr.Enr} (same : PublicEq p q a b left right) (bucket : Address) :
    selectedFree p a bucket = selectedFree q b bucket := by
  have members : countValue p a bucket 1 = countValue q b bucket 1 := public_count_agrees same bucket 1
  have replacements : countValue p a bucket 2 = countValue q b bucket 2 := public_count_agrees same bucket 2
  unfold selectedFree
  rw [members,replacements]

private theorem count_call_public {p q : Placement} {a b u v x y : Machine} {base bucket : Address}
    {left right : EthLib.Networking.Enr.Enr} {phase : CountPhase}
    {ea eb : List Discv5.Model.NodeCount.RISCV64.Observation}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (callA : CountCallTrace p a u x base bucket phase ea)
    (callB : CountCallTrace q b v y base bucket phase eb) : ea = eb :=
  count_public entryA entryB same callA.frame callB.frame callA.loan callB.loan callA.context callB.context
    callA.bucketReg callB.bucketReg callA.kindReg callB.kindReg callA.pc callB.pc
    (callA.link.trans callB.link.symm) callA.child callB.child callA.done callB.done

theorem selection_public {p q : Placement} {a b u v : Machine} {base bucket : Address}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right) (same : PublicEq p q a b left right)
    (readyA : PreparedState p a u) (readyB : PreparedState q b v)
    (pcA : u.regs.get? .PC = some (base + 148#64)) (pcB : v.regs.get? .PC = some (base + 148#64))
    (labelA : u.regs.get? .x20 = some bucket) (labelB : v.regs.get? .x20 = some bucket)
    (platformA : ∀ t, Frame p a t → t.regs.get? .x10 = some (scratchBase a) → CountEnvironment p t base)
    (platformB : ∀ t, Frame q b t → t.regs.get? .x10 = some (scratchBase b) → CountEnvironment q t base) :
    let choice := selectedFree p a bucket
    ∃ x y events, Replay base (continuation a) u events x ∧ Replay base (continuation b) v events y ∧
      PreparedState p a x ∧ PreparedState q b y ∧
      x.regs.get? .PC = some (base + 192#64) ∧ y.regs.get? .PC = some (base + 192#64) ∧
      x.regs.get? .x19 = some (resultAddress (tableBase p a) choice.1) ∧
      y.regs.get? .x19 = some (resultAddress (tableBase q b) choice.1) ∧
      x.regs.get? .x21 = some choice.2 ∧ y.regs.get? .x21 = some choice.2 ∧
      x.regs.get? .x20 = some bucket ∧ y.regs.get? .x20 = some bucket := by
  obtain ⟨x,traceA,runA,_,stateA,targetA,slotA,markerA,labelX,_,_,_,memberA,callA,resultA⟩ :=
    selected_free_replay entryA readyA pcA labelA platformA
  obtain ⟨y,traceB,runB,_,stateB,targetB,slotB,markerB,labelY,_,_,_,memberB,callB,resultB⟩ :=
    selected_free_replay entryB readyB pcB labelB platformB
  have members : countValue p a bucket 1 = countValue q b bucket 1 := public_count_agrees same bucket 1
  have replacements : countValue p a bucket 2 = countValue q b bucket 2 := public_count_agrees same bucket 2
  have memberTrace := count_call_public entryA entryB same callA callB
  rw [← members,← replacements] at resultB
  have exactTrace : traceA = traceB := by
    by_cases space : (countValue p a bucket 1).count < 16
    · rw [if_pos space] at resultA resultB
      rw [resultA,resultB,memberTrace]
    · rw [if_neg space] at resultA resultB
      obtain ⟨_,_,eventsA,replacementA,exactA⟩ := resultA
      obtain ⟨_,_,eventsB,replacementB,exactB⟩ := resultB
      have replacementTrace := count_call_public entryA entryB same replacementA replacementB
      rw [exactA,exactB,memberTrace,replacementTrace]
  rw [← public_selected_free same bucket] at slotB markerB
  refine ⟨x,y,traceA,runA,?_,stateA,stateB,targetA,targetB,slotA,slotB,markerA,markerB,labelX,labelY⟩
  rw [exactTrace]
  exact runB

end Discv5.NodeAdd.RISCV64
