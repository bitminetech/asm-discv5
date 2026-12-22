import ImportedProofs.Discv5SendMessage.ARM64StampRun

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


structure AtHeader (c : Context l i code) (initial s : State) : Prop where
  arrived : Arrived c initial s
  cur : Cursor initial 71 s
  live : Live s l
  args : Routed s l i
  ready : ∃ m, Prepared l i initial.mem m ∧ DataSame l m s.mem

variable {c : Context l i code} {initial : State}

theorem session_segment (o : Origin c initial) (draw : DrawGrants c initial)
    (g : SessionGrants c initial) (atSlot : Located c initial s) (hit : selected i = some j) :
    ∃ t es, Chain (Step c) (sessionBlocks l.isa) s es t ∧
      Recorded c initial (sessionLabels initial.pc l j) es ∧ AtHeader c initial t := by
  obtain ⟨u,_,early,record,arrived,back,ptr,wrote,frame,bytes,gen⟩ := count_segment o g atSlot hit
  obtain ⟨run,call⟩ := prepare_suffix o.entry (arrived.cursor o back.pc back.running) back.live code
  obtain ⟨v,_,suffix,obs,found,ret,tail⟩ := draw_segment (n := 4) o draw arrived gen run rfl call
    rfl (sendSuffix_platform _ _)
  have prepared := session_prepared o.v hit o.input atSlot.front wrote frame bytes tail
  obtain ⟨last,cur,live,args,same,keep⟩ := join_hit o.v code hit ret.live
    (ret.slot.trans ptr) o.entry (found.cursor o ret.pc ret.running)
  have step := o.body (n := 4) last rfl
  have path := early.append (suffix.append (Chain.single step))
  have endState := found.resident.advance (matched_platform _ _) keep (fun _ _ => rfl)
  rw [o.a]
  exact ⟨_,_,path,record.append (.cons (.body rfl)
    (.cons obs (.cons (.body rfl) .nil))),
    ⟨found.reach.extend (Chain.single step),endState⟩,cur,live,args,_,prepared,same⟩

end Discv5.SendMessage.ARM64
