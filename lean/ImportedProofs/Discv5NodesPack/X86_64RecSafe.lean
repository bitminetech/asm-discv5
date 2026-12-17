import ImportedProofs.Discv5NodesPack.X86_64Check

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {rec : Record} {u v : Cpu}

namespace RecordArgs
variable (h : RecordArgs l rec s) {q : Address}
include h

theorem context_inside (g : l.Valid i)
    (hit : (Discv5.Requirements.ResultRecord.X86_64.contextExtent s).Contains q) : NodesSend.privateByte l q := by
  apply NodesSend.private_scratch
  rw [Discv5.Requirements.ResultRecord.X86_64.contextExtent,h.work] at hit
  have room := g.room
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.scratch.base.toNat + 16 := hit.2
  omega

theorem state_inside (hit : (Discv5.Requirements.ResultRecord.X86_64.stateExtent s).Contains q) : NodesSend.privateByte l q := by
  apply NodesSend.X86_64.private_state
  rw [Discv5.Requirements.ResultRecord.X86_64.stateExtent,h.state] at hit
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.state.toNat + 492 := hit.2
  change q.toNat < l.state.toNat + 245392
  omega

theorem slot_inside (nz : Discv5.Model.ResultRecord.X86_64.selected s ≠ 0#64)
    (hit : (Discv5.Requirements.ResultRecord.X86_64.slotExtent s).Contains q) : NodesSend.privateByte l q := by
  rw [Discv5.Requirements.ResultRecord.X86_64.slotExtent,h.selector] at hit
  rw [h.selector] at nz
  exact NodesSend.X86_64.private_state ((h.lease.slot nz).2 _ hit)

end RecordArgs

theorem safe_record (o : Start l I R flag code initial) (args : RecordArgs l rec u)
    (en : Discv5.Requirements.ResultRecord.X86_64.Entry (NodesSend.X86_64.recordAuthority auth) u) (text : ∀ q, (Discv5.Requirements.ResultRecord.X86_64.codeExtent u).Contains q → code q)
    {ys} (body : Discv5.Requirements.ResultRecord.X86_64.Completed u v ys) :
    NodesSend.X86_64.RecordSafe auth l code u ys := by
  obtain ⟨reads,fetch,_⟩ := (links.record.memorySafety (NodesSend.X86_64.recordAuthority auth) u en).2 _ _ body
  constructor
  · intro read hit
    have ok := reads read hit
    refine ⟨ok,?_⟩
    cases read with
    | input q n =>
      intro j hj
      have loc := ok.2.2
      split at loc
      · exact loc.elim (fun t => args.context_inside o.data.valid (t j hj)) (fun t => args.state_inside (t j hj))
      · exact args.slot_inside (by assumption) (loc j hj)
    | returnWord q =>
      intro j hj
      have loc := ok.2.1 j hj
      rw [Discv5.Requirements.ResultRecord.X86_64.stackExtent,Discv5.Model.ResultRecord.X86_64.stack,args.sp] at loc
      exact .inl (o.slot.2 _ loc)
  · intro ev hit
    obtain ⟨j,pc,grant⟩ := fetch ev hit
    exact ⟨j,pc,fun n hn => ⟨text _ (grant n hn).1,(grant n hn).2⟩⟩

end Discv5.NodesPack.X86_64
