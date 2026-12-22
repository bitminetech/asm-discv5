import ImportedProofs.Discv5SendMessage.RISCV64SessionRun

namespace Discv5.SendMessage.RISCV64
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

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


structure MaterialGrants (c : Context p l i code) (initial : Machine) : Prop
    extends FrontGrants c initial, SessionGrants c initial where
  probe : ∀ {s}, Reach c initial s → selected i = none →
    HeaderAccess p c.base (link initial) l.probeData.base s
  span : ∀ j < 3, Mapping p (scope l code).protected (l.probeData.base+BitVec.ofNat 64 (8*j))

variable {c : Context p l i code} {initial : Machine}

theorem probe_keys (o : Origin c initial) (g : DrawGrants c initial)
    (atSlot : Located c initial s) (miss : selected i = none) :
    ∃ t v es, Chain (Step c) [.body 4,.random,.body 6,.random] s es v ∧
      Recorded c initial (keyLabels c.base) es ∧
      Arrived c initial v ∧ Resumed l t v c.base 63 ∧
      DrawEffect l i code (ramView p s) (ramView p t) .nonce (i.start+1) ∧
      DrawEffect l i code (ramView p t) (ramView p v) .key (i.start+2) := by
  have cur := atSlot.cur
  rw [lookupPC,miss] at cur
  obtain ⟨start,nonceCall⟩ := prepare_nonce (atSlot.arrived.region o) cur (o.align .random) atSlot.live code
  obtain ⟨t,_,_,path,first,atKey,back,nonce⟩ := draw_segment (n := 4) o g atSlot.arrived atSlot.front.next
    start rfl nonceCall (sendNonce_platform _ _ _ _) (sendNonce_ambient _ _ _ _)
  obtain ⟨middle,keyCall⟩ := prepare_key (atKey.region o) back.pc (o.align .random) back.live code
  have gen := nonce.next
  rw [BitVec.add_assoc] at gen
  obtain ⟨v,_,_,rest,second,arrived,returned,key⟩ := draw_segment (n := 6) o g atKey gen
    middle rfl keyCall (sendKey_platform _ _ _ _) (sendKey_ambient _ _ _ _)
  exact ⟨t,v,_,path.append rest,
    .cons (.body rfl) (.cons first
      (.cons (.body rfl) (.cons second .nil))),arrived,returned,nonce,key⟩

theorem probe_segment (o : Origin c initial) (g : MaterialGrants c initial)
    (atSlot : Located c initial s) (miss : selected i = none) :
    ∃ t es, Chain (Step c) (probeBlocks l.isa) s es t ∧
      Recorded c initial (probeLabels c.base l) es ∧ AtHeader c initial t := by
  obtain ⟨_,v,_,draws,record,arrived,back,nonce,key⟩ := probe_keys o g.toDrawGrants atSlot miss
  obtain ⟨pre,pc,live,buf,frame,words,kept⟩ := setup_probe o.v o.sep back.live
    (g.probe arrived.reach miss) g.span back.pc
  have step := o.body (n := 9) pre rfl
  have atMsg : Arrived c initial (probeHeader p c.base l.scratch.base v) :=
    ⟨arrived.reach.extend (Chain.single step),
     arrived.resident.advance (probeHeader_platform p _ _ _) kept
       (fun ram => probeHeader_ambient p _ _ _ ram.probe)⟩
  have gen := generator_preserved o.v key.next frame.state
  rw [BitVec.add_assoc] at gen
  obtain ⟨body,call⟩ := prepare_probe (atMsg.region o) pc (o.align .random) live buf code
  obtain ⟨u,_,_,send,obs,ready,ret,message⟩ := draw_segment (n := 4) o g.toDrawGrants atMsg gen
    body rfl call (sendProbe_platform _ _ _ _) (sendProbe_ambient _ _ _ _)
  have prepared := probe_prepared o.v miss atSlot.front nonce key frame words message
  obtain ⟨last,cur,live,args,same,keep⟩ := join_miss o.v code miss ret.live
    (ret.probe.trans buf) (ready.region o) ret.pc
  have finish := o.body (n := 4) last rfl
  have path := draws.append (.next step (send.append (Chain.single finish)))
  have resident := ready.resident.advance (unmatched_platform _ _ _ _) keep (fun _ => unmatched_ambient _ _ _ _)
  rw [o.a]
  exact ⟨_,_,path,record.append (.cons (.body rfl) (.cons (.body rfl)
    (.cons obs (.cons (.body rfl) .nil)))),
    ⟨ready.reach.extend (Chain.single finish),resident⟩,cur,live,args,_,prepared,same⟩

theorem material_segment (o : Origin c initial) (g : MaterialGrants c initial) :
    ∃ t es, Chain (Step c) (startBlocks l.isa ++ materialBlocks l.isa i) initial es t ∧
      Recorded c initial (frontLabels c.base l initial ++ branchLabels c.base l (selected i)) es ∧
      AtHeader c initial t := by
  obtain ⟨s,_,early,record,slot⟩ := start_segment o g.toFrontGrants
  have middle : ∃ t es, Chain (Step c) (materialBlocks l.isa i) s es t ∧
      Recorded c initial (branchLabels c.base l (selected i)) es ∧ AtHeader c initial t := by
    unfold materialBlocks
    cases found : selected i with
    | none => exact probe_segment o g slot found
    | some j => exact session_segment o g.toDrawGrants g.toSessionGrants slot found
  obtain ⟨t,_,path,events,header⟩ := middle
  exact ⟨t,_,early.append path,record.append events,header⟩

end Discv5.SendMessage.RISCV64
