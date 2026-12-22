import Proofs.Secp256k1PublicKey.X86Equal

namespace Discv5.Init.X86_64.KeyCall.Supplier

open Crypto.Secp256k1
open Crypto.Secp256k1.PublicKey
open Crypto.Secp256k1.PublicKey.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

private theorem accept_result {s out : Cpu} (yes : valid (inputValue s) = true)
    (result : SuccessReturn s out)
    (bytes : let q := PointMul.reference (inputValue s) generator
             ∀ i : Fin 33, out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) =
               ((encode (PointAffine.reference ⟨q.x,q.y,q.z⟩)).get i).toBitVec) :
    NativeResult s out := by
  refine ⟨?_, ?_, result.stack, result.pc, result.saved, result.outside, result.live⟩
  · simp only [derive,yes,if_true,Option.isSome_some]
    exact result.status
  · simp only [OutputMatches,derive,yes,if_true]
    exact bytes

private theorem reject_result {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s)
    (bad : valid (inputValue s) = false) (result : Rejected s (rejected s)) :
    NativeResult s (rejected s) := by
  have ref : derive (inputValue s) = none := by simp [derive,bad]
  refine ⟨?_, ?_, result.stack, result.pc, result.saved, ?_, result.live⟩
  · rw [ref]; exact result.status
  · unfold OutputMatches
    rw [ref]
    intro p within
    exact result.outside p (fun hit => c.frameOutput p ⟨hit, within⟩)
  · intro p away _
    exact result.outside p away

theorem reject_bounded {base : Val} {a b : Authority} {s t : Cpu}
    (c : Entry base a s) (d : Entry base b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi)
    (badS : valid (inputValue s) = false) (badT : valid (inputValue t) = false) :
    ∃ events, LinkedReplay (family base) a s events (rejected s) ∧
      LinkedReplay (family base) b t events (rejected t) ∧ NativeResult s (rejected s) ∧ NativeResult t (rejected t) ∧ events.length ≤ nativeBound := by
  obtain ⟨left, lr⟩ := rejected_replay c badS
  obtain ⟨right, rr⟩ := rejected_replay d badT
  have pc := c.pc.trans d.pc.symm
  have es := enter_native c
  have et := enter_native d
  have gs := native_gate c
  have gt := native_gate d
  have epc : (entered s).rip = (entered t).rip := es.pc.trans et.pc.symm
  have gatePC := (rejected_returns c badS).1.trans (rejected_returns d badT).1.symm
  have gateSP : (tested s).regs.get .rsp = (tested t).regs.get .rsp := by
    rw [gs.stack, gt.stack, es.stack, et.stack, sp]
  have trace : (parentTrace openingCode s ++ parentTrace gate (entered s)) ++ parentTrace restoreCode (tested s) =
      (parentTrace openingCode t ++ parentTrace gate (entered t)) ++ parentTrace restoreCode (tested t) := by
    rw [opening_public pc sp input c.live d.live, gate_public epc es.live et.live,
      restore_public gatePC gateSP gs.live gt.live]
  refine ⟨_, left, trace.symm ▸ right, reject_result c badS lr, reject_result d badT rr, ?_⟩
  simp only [List.length_append,parent_trace_length]
  exact Nat.le_max_right _ _

theorem accept_bounded {base : Val} {a b : Authority} {s t : Cpu}
    (c : Entry base a s) (d : Entry base b t) (placeS : Placement base a s) (placeT : Placement base b t)
    (litS : TableValues base s) (litT : TableValues base t) (extents : AffineCodeExtents base)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi)
    (output : s.regs.get .rsi = t.regs.get .rsi)
    (yesS : valid (inputValue s) = true) (yesT : valid (inputValue t) = true) :
    ∃ outS outT events, LinkedReplay (family base) a s events outS ∧ LinkedReplay (family base) b t events outT ∧
      NativeResult s outS ∧ NativeResult t outT ∧ events.length ≤ nativeBound := by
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
  obtain ⟨mS, mT, me, mrunS, mrunT, mrS, mrT, mulBound⟩ :=
    PointMul.X86_64.execute_pair_bounded (mul_child_invocation c litS placeS yesS)
      (mul_child_invocation d litT placeT yesT) generator generator gs gt childPublic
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
  obtain ⟨aS, aT, ae, arunS, arunT, arS, arT, mid, power, eq⟩ :=
    invS.execute_pair_transcript invT affinePublic
  have throughS := (affine_call_replay c placeS yesS mrS initialS).append (embed_affine arunS)
  have throughT := (affine_call_replay d placeT yesT mrT initialT).append (embed_affine arunT)
  obtain ⟨finishS, resultS, bytesS⟩ := success_finish_replay c placeS yesS mrS invS arS throughS
  obtain ⟨finishT, resultT, bytesT⟩ := success_finish_replay d placeT yesT mrT invT arT throughT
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
  have openTrace := opening_public (c.pc.trans d.pc.symm) sp input c.live d.live
  have gateTrace := gate_public ((enter_native c).pc.trans (enter_native d).pc.symm) (enter_native c).live (enter_native d).live
  have setupTrace := setup_public c d sp yesS yesT
  have mulTrace := Child.events_public .multiply (ps.pc.trans pt.pc.symm) prepSP ps.live pt.live
  have affineTrace := Child.events_public .affine (beforeS.trans beforeT.symm) mulSP mrS.live mrT.live
  have left := throughS.append finishS
  have right := throughT.append finishT
  rw [← openTrace, ← gateTrace, ← setupTrace, ← mulTrace, ← affineTrace, ← ser, ← endTrace] at right
  refine ⟨_, _, _, left, right, accept_result yesS resultS bytesS, accept_result yesT resultT bytesT, ?_⟩
  apply Nat.le_trans _ (Nat.le_max_left _ _)
  have affineBound := PointAffine.X86_64.transcript_bound (affineEntered mS) mid power
  rw [← eq] at affineBound
  simp only [List.length_append, parent_trace_length, Child.events, List.length_singleton]
  unfold acceptedBound
  omega

end Discv5.Init.X86_64.KeyCall.Supplier
