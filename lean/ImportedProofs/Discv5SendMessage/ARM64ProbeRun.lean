import ImportedProofs.Discv5SendMessage.ARM64SessionRun

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


structure MaterialGrants (c : Context l i code) (initial : State) : Prop
    extends FrontGrants c initial, SessionGrants c initial where
  probe : ∀ {s}, Reach c initial s → selected i = none →
    ∀ off : Nat, off+8 ≤ 24 → s.mem.canWrite (l.probeData.base+BitVec.ofNat 64 off) 8 = true

variable {c : Context l i code} {initial : State}

theorem probe_keys (o : Origin c initial) (g : DrawGrants c initial)
    (atSlot : Located c initial s) (miss : selected i = none) :
    ∃ t v es, Chain (Step c) [.body 4,.random,.body 5,.random] s es v ∧
      Recorded c initial (keyLabels initial.pc) es ∧
      Arrived c initial v ∧ Resumed l t v initial.pc 56 ∧
      DrawEffect l i code s.mem t.mem .nonce (i.start+1) ∧
      DrawEffect l i code t.mem v.mem .key (i.start+2) := by
  have cur := atSlot.cur
  rw [lookupPC,miss] at cur
  obtain ⟨start,nonceCall⟩ := prepare_nonce o.entry cur atSlot.live code
  obtain ⟨t,_,path,first,atKey,back,nonce⟩ := draw_segment (n := 4) o g atSlot.arrived atSlot.front.next
    start rfl nonceCall rfl (sendNonce_platform _ _)
  obtain ⟨middle,keyCall⟩ := prepare_key o.entry (atKey.cursor o back.pc back.running) back.live code
  have gen := nonce.next
  rw [BitVec.add_assoc] at gen
  obtain ⟨v,_,rest,second,arrived,returned,key⟩ := draw_segment (n := 5) o g atKey gen
    middle rfl keyCall rfl (sendKey_platform _ _)
  exact ⟨t,v,_,path.append rest,
    .cons (.body rfl) (.cons first
      (.cons (.body rfl) (.cons second .nil))),arrived,returned,nonce,key⟩

theorem probe_segment (o : Origin c initial) (g : MaterialGrants c initial)
    (atSlot : Located c initial s) (miss : selected i = none) :
    ∃ t es, Chain (Step c) (probeBlocks l.isa) s es t ∧
      Recorded c initial (probeLabels initial.pc l) es ∧ AtHeader c initial t := by
  obtain ⟨_,v,_,draws,record,arrived,back,nonce,key⟩ := probe_keys o g.toDrawGrants atSlot miss
  obtain ⟨pre,pc,live,buf,frame,words,kept⟩ := setup_probe o.v o.sep back.live
    o.entry (arrived.cursor o back.pc back.running) o.image (g.probe arrived.reach miss)
  have step := o.body (n := 8) pre rfl
  have atMsg : Arrived c initial (probeHeader initial.pc l.scratch.base v) :=
    ⟨arrived.reach.extend (Chain.single step),
     arrived.resident.advance (probeHeader_platform _ _ _) kept
       (by intro q _; simp only [probeHeader,put_perm,update_perm])⟩
  have gen := generator_preserved o.v key.next frame.state
  rw [BitVec.add_assoc] at gen
  obtain ⟨body,call⟩ := prepare_probe o.entry pc live buf code
  obtain ⟨u,_,send,obs,ready,ret,message⟩ := draw_segment (n := 4) o g.toDrawGrants atMsg gen
    body rfl call rfl (sendProbe_platform _ _)
  have prepared := probe_prepared o.v miss atSlot.front nonce key frame words message
  obtain ⟨last,cur,live,args,same,keep⟩ := join_miss o.v code miss ret.live
    (ret.probe.trans buf) o.entry (ready.cursor o ret.pc ret.running)
  have finish := o.body (n := 3) last rfl
  have path := draws.append (.next step (send.append (Chain.single finish)))
  have resident := ready.resident.advance (unmatched_platform _ _) keep (fun _ _ => rfl)
  rw [o.a]
  exact ⟨_,_,path,record.append (.cons (.body rfl) (.cons (.body rfl)
    (.cons obs (.cons (.body rfl) .nil)))),
    ⟨ready.reach.extend (Chain.single finish),resident⟩,cur,live,args,_,prepared,same⟩

theorem material_segment (o : Origin c initial) (g : MaterialGrants c initial) :
    ∃ t es, Chain (Step c) (startBlocks l.isa ++ materialBlocks l.isa i) initial es t ∧
      Recorded c initial (frontLabels initial.pc l initial ++ branchLabels initial.pc l (selected i)) es ∧
      AtHeader c initial t := by
  obtain ⟨s,_,early,record,slot⟩ := start_segment o g.toFrontGrants
  have middle : ∃ t es, Chain (Step c) (materialBlocks l.isa i) s es t ∧
      Recorded c initial (branchLabels initial.pc l (selected i)) es ∧ AtHeader c initial t := by
    unfold materialBlocks
    cases found : selected i with
    | none => exact probe_segment o g slot found
    | some j => exact session_segment o g.toDrawGrants g.toSessionGrants slot found
  obtain ⟨t,_,path,events,header⟩ := middle
  exact ⟨t,_,early.append path,record.append events,header⟩

end Discv5.SendMessage.ARM64
