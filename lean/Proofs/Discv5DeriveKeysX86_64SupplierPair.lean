import Proofs.Discv5DeriveKeysX86_64Supplier

/- Strengthen the pinned X86PublicAccepted and X86Pair constructions to
   retain both return addresses through restoration. -/
namespace Crypto.Secp256k1.ECDH.X86_64.Discv5Peer

open Crypto.Secp256k1.PublicKey (orderWords valid)
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Secp256k1.PointMul.X86_64 (restoreCode)
set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

theorem accepted_returns {base : Val} {a b : Authority} {s t : Cpu}
    [Prefix s] (c : Entry base a s) [Prefix t] (d : Entry base b t) (placeS : Placement base a s) (placeT : Placement base b t)
    (litS : TableValues base s) (litT : TableValues base t) (extents : AffineCodeExtents base)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (openTrace : prefixEvents s = prefixEvents t)
    (output : s.regs.get .rdx = t.regs.get .rdx)
    (yesS : valid (inputValue s) = true) (yesT : valid (inputValue t) = true) :
    ∃ outS outT events, LinkedReplay (family base) a s events outS ∧ LinkedReplay (family base) b t events outT ∧
      outS.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ outT.rip = t.mem.readSize .q (t.regs.get .rsp) := by
  have ps := prepare_mul c yesS
  have pt := prepare_mul d yesT
  have ms := enter_mul c placeS yesS
  have mt := enter_mul d placeT yesT
  have prepSP := ps.stack.trans ((congrArg (· - 344#64) sp).trans pt.stack.symm)
  have childPublic : PointMul.X86_64.SamePublic (mulEntered s) (mulEntered t) :=
    ⟨ms.stack.trans ((congrArg (· - 8#64) prepSP).trans mt.stack.symm),
      ms.result.trans ((congrArg (· + 128#64) prepSP).trans mt.result.symm),
      ms.first.trans ((congrArg (· + 0#64) prepSP).trans mt.first.symm),
      (ms.second rfl).trans ((congrArg (· + 32#64) prepSP).trans (mt.second rfl).symm),
      ms.link.trans mt.link.symm⟩
  obtain ⟨ks, gs⟩ := child_input c placeS litS yesS
  obtain ⟨kt, gt⟩ := child_input d placeT litT yesT
  obtain ⟨mS, mT, me, mrunS, mrunT, mrS, mrT⟩ :=
    PointMul.X86_64.execute_pair (mul_child_invocation c litS placeS yesS)
      (mul_child_invocation d litT placeT yesT) (peerPoint s) (peerPoint t) gs gt childPublic
  rw [ks] at mrS
  rw [kt] at mrT
  have initialS := (mul_call_replay c yesS).append (embed_mul mrunS)
  have initialT := (mul_call_replay d yesT).append (embed_mul mrunT)
  have beforeS := mul_return_pc c placeS yesS mrS
  have beforeT := mul_return_pc d placeT yesT mrT
  have mulSP := (mul_return_stack c placeS yesS mrS).trans
    ((congrArg (· - 344#64) sp).trans (mul_return_stack d placeT yesT mrT).symm)
  have as0 := enter_affine c placeS yesS mrS
  have at0 := enter_affine d placeT yesT mrT
  have affinePublic : PointAffine.X86_64.SameEntry (affineEntered mS) (affineEntered mT) :=
    ⟨as0.pc.trans at0.pc.symm, as0.stack.trans ((congrArg (· - 8#64) mulSP).trans at0.stack.symm),
      as0.first.trans ((congrArg (· + 128#64) mulSP).trans at0.first.symm),
      as0.result.trans ((congrArg (· + 224#64) mulSP).trans at0.result.symm), as0.link.trans at0.link.symm⟩
  let invS := affine_child_invocation c placeS litS extents yesS mrS initialS
  let invT := affine_child_invocation d placeT litT extents yesT mrT initialT
  obtain ⟨aS, aT, ae, arunS, arunT, arS, arT⟩ := invS.execute_pair invT affinePublic
  have throughS := (affine_call_replay c placeS yesS mrS initialS).append (embed_affine arunS)
  have throughT := (affine_call_replay d placeT yesT mrT initialT).append (embed_affine arunT)
  obtain ⟨finishS, rs, _⟩ := success_finish_replay c placeS yesS mrS invS arS throughS
  obtain ⟨finishT, rt, _⟩ := success_finish_replay d placeT yesT mrT invT arT throughT
  obtain ⟨pcS, spS, liveS, ptrS, _, _⟩ := affine_ready c placeS yesS mrS invS arS
  obtain ⟨pcT, spT, liveT, ptrT, _, _⟩ := affine_ready d placeT yesT mrT invT arT
  have serialPair : SerializePair aS aT := ⟨pcS.trans pcT.symm,
    spS.trans ((congrArg (· - 344#64) sp).trans spT.symm), ptrS.trans (output.trans ptrT.symm), liveS, liveT⟩
  have ser := serialize_public serialPair
  have stateS := serialized_state aS liveS
  have stateT := serialized_state aT liveT
  have returnPC : (serialized aS).rip = (serialized aT).rip := by rw [stateS.2.2.2.2.1, stateT.2.2.2.2.1, serialPair.pc]
  have returnSP : (serialized aS).regs.get .rsp = (serialized aT).regs.get .rsp := by rw [stateS.2.1, stateT.2.1, serialPair.stack]
  have endTrace := restore_public returnPC returnSP stateS.2.2.2.2.2 stateT.2.2.2.2.2
  have gateTrace := gate_public ((enter_native c).pc.trans (enter_native d).pc.symm) (enter_native c).live (enter_native d).live
  have setupTrace := setup_public c d sp yesS yesT
  have mulTrace := Child.events_public .multiply (ps.pc.trans pt.pc.symm) prepSP ps.live pt.live
  have affineTrace := Child.events_public .affine (beforeS.trans beforeT.symm) mulSP mrS.live mrT.live
  have left := throughS.append finishS
  have right := throughT.append finishT
  rw [← openTrace, ← gateTrace, ← setupTrace, ← mulTrace, ← affineTrace, ← ser, ← endTrace] at right
  exact ⟨_, _, _, left, right, rs.pc, rt.pc⟩

attribute [local irreducible] LiftX.lift initialKey

structure PublicEntry (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  peer : s.regs.get .rdi = t.regs.get .rdi
  input : s.regs.get .rsi = t.regs.get .rsi
  output : s.regs.get .rdx = t.regs.get .rdx
  bytes : initialKey s = initialKey t

private theorem validated_pair {base : Val} (cs ct : Call base) (same : PublicEntry cs.cpu ct.cpu) :
    ∃ x y events, LinkedReplay (family base) cs.authority cs.cpu events x ∧
    LinkedReplay (family base) ct.authority ct.cpu events y ∧
    PeerResult base cs.cpu x ∧ PeerResult base ct.cpu y ∧ events.length ≤ LiftX.X86_64.stepBound + 24 := by
  obtain ⟨u,events,left,obs,ru⟩ := cs.loader.run_lift cs.entry cs.placement
  obtain ⟨v,other,right,obs2,rv⟩ := ct.loader.run_lift ct.entry ct.placement
  have bound := lift_bound obs
  have eqTrace := lift_run_public cs.loader ct.loader cs.entry ct.entry cs.placement ct.placement
    same.stack same.peer same.bytes obs obs2
  subst other
  obtain ⟨px,rx,xpc⟩ := peer_run cs.entry cs.placement left ru
  obtain ⟨py,ry,ypc⟩ := peer_run ct.entry ct.placement right rv
  have eq : peerEvents cs.cpu events u = peerEvents ct.cpu events v := by
    unfold peerEvents
    rw [start_public cs.entry ct.entry same.stack,peer_gate_public (xpc.trans ypc.symm) ru.live rv.live]
  rw [← eq] at py
  refine ⟨_,_,_,px,py,rx,ry,?_⟩
  simp only [peerEvents,startEvents,List.length_append,parent_trace_length,List.length_singleton]
  change 12 + 1 + events.length + 2 ≤ LiftX.X86_64.stepBound + 24
  omega

theorem peer_paths {base : Val} (cs ct : Call base) (same : PublicEntry cs.cpu ct.cpu)
    (allowed : (basePoint (initialKey cs.cpu)).isSome = true →
      valid (inputValue cs.cpu) = valid (inputValue ct.cpu)) :
    ∃ x y events, LinkedReplay (family base) cs.authority cs.cpu events x ∧
      LinkedReplay (family base) ct.authority ct.cpu events y ∧
      x.rip = cs.cpu.mem.readSize .q (cs.cpu.regs.get .rsp) ∧
      y.rip = ct.cpu.mem.readSize .q (ct.cpu.regs.get .rsp) := by
  obtain ⟨x,y,events,left,right,rx,ry,bound⟩ := validated_pair cs ct same
  have hx := rx.value
  have hy := ry.value
  cases peer : basePoint (initialKey cs.cpu) with
  | none =>
    have pt := (congrArg basePoint same.bytes).symm.trans peer
    obtain ⟨la,ra⟩ := peer_rejected cs.entry left rx peer
    obtain ⟨lb,rb⟩ := peer_rejected ct.entry right ry pt
    rw [peer] at hx
    rw [pt] at hy
    have eq := restore_public (hx.1.trans hy.1.symm)
      (rx.stack.trans ((congrArg (· - 344#64) same.stack).trans ry.stack.symm)) rx.live ry.live
    rw [← eq] at lb
    exact ⟨_,_,_,la,lb,ra.pc,rb.pc⟩
  | some q =>
    have pt := (congrArg basePoint same.bytes).symm.trans peer
    rw [peer] at hx
    rw [pt] at hy
    have ke := load_key_public (hx.1.trans hy.1.symm)
      (rx.input.trans (same.input.trans ry.input.symm)) rx.live ry.live
    letI : Prefix cs.cpu := completePrefix cs.cpu x events q
    letI : Prefix ct.cpu := completePrefix ct.cpu y events q
    have a := peer_accepted cs.entry left rx bound peer
    have b := peer_accepted ct.entry right ry bound pt
    have start : prefixEvents cs.cpu = prefixEvents ct.cpu := congrArg (events ++ ·) ke
    have acceptance := allowed (by rw [peer];rfl)
    cases decision : valid (inputValue cs.cpu) with
    | true =>
      exact accepted_returns a b cs.placement ct.placement cs.literals ct.literals cs.extents
        same.stack start same.output decision (acceptance.symm.trans decision)
    | false =>
      obtain ⟨trace,pa,pb,ra,rb⟩ := rejected_pair a b same.stack start decision (acceptance.symm.trans decision)
      exact ⟨_,_,trace,pa,pb,ra.pc,rb.pc⟩

end Crypto.Secp256k1.ECDH.X86_64.Discv5Peer
