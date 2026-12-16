import ImportedProofs.Discv5OnPing.RISCV64Limit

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

variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))}
theorem bounded (h : Interface base r d c initial) : ∀ e v, Execution base c initial e v → Budget base r c initial e.steps := by
  intro f v' run
  obtain ⟨e,t,y,probe,small⟩ := h.front.shortProbe
  have width := restore_size initial base
  by_cases bad : selected t = 0#64
  · obtain ⟨s,path⟩ := h.front.decompose probe
    obtain ⟨v,finish,_⟩ := path.drop h.front bad (h.drop _ _ _ probe bad)
    have out : Execution base c initial ⟨e,none,(exitTrace initial base)⟩ v :=
      ⟨t,y,y,probe,⟨bad,rfl⟩,finish,width⟩
    rw [unique_trace h run out]
    left
    change e.steps + 0 + (exitTrace initial base).length ≤ _
    omega
  have h0 : Accepted p base initial y := ⟨e,t,probe,bad⟩
  obtain ⟨p0,n0,e0,_⟩ := h.idStep h0
  obtain ⟨u,xs0,c0,b0,_⟩ :=
    links.finish.termination p (identifierCall y base l.scratch.base) (childPC base .identifier) e0
  have h1 : Identified p base l initial u := ⟨_,_,h0,c0⟩
  obtain ⟨p1,n1,e1,_⟩ := h.seqStep h1
  obtain ⟨w,xs1,c1,b1,_⟩ :=
    links.scalar.termination (scalarLayout p) (sequenceCall base l.state r.sequence u) (childPC base .scalar) e1
  have h2 : Sequenced p base l r initial w := ⟨_,_,h1,c1⟩
  obtain ⟨p2,n2,e2,_⟩ := h.ipStep h2
  obtain ⟨k,xs2,c2,b2,_⟩ :=
    links.bytes.termination (ReqidOut.RISCV64.layout p) (bytesCall base (sender l) r.family w) (childPC base .bytes) e2
  have h3 : Addressed p base l r initial k := ⟨_,_,h2,c2⟩
  obtain ⟨p3,n3,e3,_⟩ := h.portStep h3
  obtain ⟨m,xs3,c3,b3,_⟩ :=
    links.scalar.termination (scalarLayout p) (portCall base r.portWord k) (childPC base .scalar) e3
  have h4 : Ported p base l r initial m := ⟨_,_,h3,c3⟩
  obtain ⟨p4,n4,e4,_⟩ := h.replyStep h4
  have sub :=
    (links.send.termination p (childPC base .reply) l i (response r) (loan l code) c (replyCall m base (atField l (response r).payload.length) l.scratch.base) e4)
  obtain ⟨xs4,z,c4⟩ := sub.1
  obtain ⟨_,j,js,finishMsg,upper⟩ := sub
  obtain ⟨v,finish,_⟩ := h.restore h4 c4
  let answer : Answer := ⟨(identifierEvents base),xs0,
    (sequenceEvents base l.scratch.base l.state),xs1,
    (bytesEvents base (sender l) r.family),xs2,
    (portEvents base (sender l)),xs3,
    (replyEvents base),xs4⟩
  have out : Execution base c initial ⟨e,some answer,(exitTrace initial base)⟩ v := by
    refine ⟨t,y,z,probe,?_,finish,width⟩
    exact ⟨bad,_,u,_,w,_,k,_,m,_,p0,n0,c0,p1,n1,c1,p2,n2,c2,p3,n3,c3,p4,n4,c4⟩
  rw [unique_trace h run out]
  right
  refine ⟨m,j,js,h4,finishMsg,?_⟩
  have size := (h.idStep h0).2.2.2.1.size
  have bytes := (h.ipStep h2).2.2.2.1.length
  have fit := h.front.origin.space.idSize
  rw [size] at b0
  rw [bytes] at b2
  have len : r.address.length ≤ 16 := by rw [address_length]; split <;> decide
  have last := upper _ _ c4
  have maxSteps : ipSteps p w ≤ 7 := by unfold ipSteps; split <;> decide
  change e.steps + answer.steps + (exitTrace initial base).length ≤ _
  dsimp only [Answer.steps,answer]
  omega

end Discv5.OnPing.RISCV64
