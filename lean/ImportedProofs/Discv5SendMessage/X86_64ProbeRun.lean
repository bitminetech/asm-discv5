import ImportedProofs.Discv5SendMessage.X86_64SessionRun

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


structure MaterialGrants (c : Context l i code) (initial : Cpu) : Prop
    extends FrontGrants c initial, SessionGrants c initial where

variable {c : Context l i code} {initial : Cpu}

theorem probe_keys (o : Origin c initial) (g : DrawGrants c initial)
    (atSlot : Located c initial s) (miss : selected i = none) :
    ∃ t v es, Chain (Step c) [.body 4,.random,.body 4,.random] s es v ∧
      Recorded c initial (keyLabels initial.rip l) es ∧
      Arrived c initial v ∧ Resumed l t v initial.rip 54 ∧
      DrawEffect l i code (byteView s.mem) (byteView t.mem) .nonce (i.start+1) ∧
      DrawEffect l i code (byteView t.mem) (byteView v.mem) .key (i.start+2) := by
  have cur := atSlot.cur
  rw [lookupPC,miss] at cur
  obtain ⟨start,nonceCall⟩ := prepare_nonce o.entry cur o.v o.a (o.canonical .random) atSlot.live code
  obtain ⟨t,_,path,first,atKey,back,nonce⟩ := draw_segment (n := 4) o g atSlot.arrived atSlot.front.next
    start rfl nonceCall (sendNonce_platform _ _)
  obtain ⟨middle,keyCall⟩ := prepare_key o.entry (atKey.cursor o back.pc back.running) o.v o.a (o.canonical .random) back.live code
  have gen := nonce.next
  rw [BitVec.add_assoc] at gen
  obtain ⟨v,_,rest,second,arrived,returned,key⟩ := draw_segment (n := 4) o g atKey gen
    middle rfl keyCall (sendKey_platform _ _)
  exact ⟨t,v,_,path.append rest,
    .cons (.body (congrArg (nonceTrace initial.rip) atSlot.live.sp.symm)) (.cons first
      (.cons (.body (congrArg (keyTrace initial.rip) back.live.sp.symm)) (.cons second .nil))),arrived,returned,nonce,key⟩

theorem probe_segment (o : Origin c initial) (g : MaterialGrants c initial)
    (atSlot : Located c initial s) (miss : selected i = none) :
    ∃ t es, Chain (Step c) (probeBlocks l.isa) s es t ∧
      Recorded c initial (probeLabels initial.rip l) es ∧ AtHeader c initial t := by
  obtain ⟨_,v,_,draws,record,arrived,back,nonce,key⟩ := probe_keys o g.toDrawGrants atSlot miss
  obtain ⟨pre,pc,live,buf,frame,words,kept⟩ := setup_probe o.v o.sep back.live
    o.entry (arrived.cursor o back.pc back.running) o.image
  have step := o.body (n := 4) pre rfl
  have atMsg : Arrived c initial (probeHeader initial.rip l.scratch.base v) :=
    ⟨arrived.reach.extend (Chain.single step),
     arrived.resident.advance (probeHeader_platform _ _ _) kept⟩
  have gen := generator_preserved o.v key.next frame.state
  rw [BitVec.add_assoc] at gen
  obtain ⟨body,call⟩ := prepare_probe o.entry pc o.v o.a (o.canonical .random) live buf code
  obtain ⟨u,_,send,obs,ready,ret,message⟩ := draw_segment (n := 4) o g.toDrawGrants atMsg gen
    body rfl call (sendProbe_platform _ _)
  have prepared := probe_prepared o.v miss atSlot.front nonce key frame words message
  obtain ⟨last,cur,exitLive,args,same,keep⟩ := join_miss o.v o.a o.sep o.image miss ret.live
    (ret.probe.trans buf) o.entry (ready.cursor o ret.pc ret.running)
  have finish := o.body (n := 3) last rfl
  have path := draws.append (.next step (send.append (Chain.single finish)))
  have resident := ready.resident.advance (unmatched_platform _ _) keep
  rw [o.a]
  exact ⟨_,_,path,record.append (.cons (.body rfl) (.cons (.body (congrArg (probeTrace initial.rip) live.sp.symm))
    (.cons obs (.cons (.body (congrArg (unmatchedTrace initial.rip) ret.live.sp.symm)) .nil)))),
    ⟨ready.reach.extend (Chain.single finish),resident⟩,cur,exitLive,args,_,prepared,same⟩

theorem material_segment (o : Origin c initial) (g : MaterialGrants c initial) :
    ∃ t es, Chain (Step c) (startBlocks l.isa ++ materialBlocks l.isa i) initial es t ∧
      Recorded c initial (frontLabels initial.rip l initial ++ branchLabels initial.rip l (selected i)) es ∧
      AtHeader c initial t := by
  obtain ⟨s,_,early,record,slot⟩ := start_segment o g.toFrontGrants
  have middle : ∃ t es, Chain (Step c) (materialBlocks l.isa i) s es t ∧
      Recorded c initial (branchLabels initial.rip l (selected i)) es ∧ AtHeader c initial t := by
    unfold materialBlocks
    cases found : selected i with
    | none => exact probe_segment o g slot found
    | some j => exact session_segment o g.toDrawGrants g.toSessionGrants slot found
  obtain ⟨t,_,path,events,header⟩ := middle
  exact ⟨t,_,early.append path,record.append events,header⟩

end Discv5.SendMessage.X86_64
