import ImportedProofs.Secp256k1PointAffine.ARM64.PublicPrefix

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode restore_code_events)
open Crypto.P256.ModMul.ARM64 (Operands)

private structure StageReady (base : Word) (s : Arm64.State) (off : Nat) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 off
  running : s.status = .Running
  wrapper : (affineImage base).CodeLoaded s.mem
  product : (images base .multiply).CodeLoaded s.mem

attribute [local irreducible] ProductSite.result

private theorem StageReady.advance {base : Word} {s : Arm64.State} {site : ProductSite}
    (h : StageReady base s site.offset) (operands : Operands (site.callee s)) :
    StageReady base (site.result s) (site.offset + 20) := by
  have run := site.replay h.pc h.wrapper h.product h.running operands
  refine ⟨?_, site.public_live operands h.running, run.keeps_code h.wrapper, run.keeps_code h.product⟩
  rw [site.public_pc _ operands, h.pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem ready_first {s : Arm64.State} (h : WrapperEntry s) (first : PrefixReplay h.prefix) :
    StageReady s.pc first.out 80 :=
  ⟨first.public_pc h, first.outcome.live, first.run.keeps_code h.wrapper, first.run.keeps_code h.multiplier⟩

private theorem public_product {base : Word} {s t : Arm64.State} (site : ProductSite)
    (same : SuffixPublic s t) (st : StageReady base s site.offset) (tt : StageReady base t site.offset)
    (os : Operands (site.callee s)) (ot : Operands (site.callee t)) :
    productEvents site s = productEvents site t ∧ SuffixPublic (site.result s) (site.result t) :=
  ⟨site.public_events same st.pc st.running tt.running os ot st.product tt.product, site.public_state same os ot⟩

private def releaseLocal : Arm64.Instr := .addSubImm .W64 .ADD .sp .sp 64 false

attribute [local irreducible] runDecoded

private theorem public_exit {s t : Arm64.State} (same : SuffixPublic s t) (gs : ExitGrants s) (gt : ExitGrants t)
    (link : (runDecoded exit s).pc = (runDecoded exit t).pc) :
    decodedEvents exit s = decodedEvents exit t := by
  let after (u : Arm64.State) := runDecoded [releaseLocal] u
  have observation := sp_immediate_observation_eq .ADD 64 false s t same.pc same.sp
  have reduced (u : Arm64.State) :
      after u = (u.writeReg64 .sp (u.sp + 64#64)).advancePC :=
    Crypto.P256.ModPow.ARM64.popLocal_effect u
  have stack (u : Arm64.State) : (after u).sp = u.sp + 64#64 := by rw [reduced]; rfl
  have memory (u : Arm64.State) : (after u).mem = u.mem := by rw [reduced]; rfl
  have pc : (after s).pc = (after t).pc := by
    rw [reduced, reduced]
    exact congrArg (fun p => p + 4#64) same.pc
  have sp : (after s).sp = (after t).sp := by rw [stack, stack, same.sp]
  have ready (u : Arm64.State) (g : ExitGrants u) :
      (after u).spAligned = true ∧
        (∀ i : Fin 12, (after u).mem.canRead ((after u).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :=
    by
      constructor
      · change ((after u).sp &&& 15#64 == 0#64) = true
        rw [stack, g.aligned]
        rfl
      · intro i
        rw [memory, stack]
        exact g.readable i
  have sReady := ready s gs
  have tReady := ready t gt
  have equal : (after s).mem.read64 ((after s).sp + 8#64) =
      (after t).mem.read64 ((after t).sp + 8#64) := by
    have lhs := (exit_effect s gs).pc
    have rhs := (exit_effect t gt).pc
    rw [memory, memory, stack, stack, BitVec.add_assoc, BitVec.add_assoc]
    exact lhs.symm.trans (link.trans rhs)
  have restore : decodedEvents (restoreCode 96#64) (after s) = decodedEvents (restoreCode 96#64) (after t) := by
    rw [restore_code_events _ _ sReady.1 sReady.2, restore_code_events _ _ tReady.1 tReady.2, equal, pc, sp]
  rw [show exit = [releaseLocal] ++ restoreCode 96#64 from rfl, decodedEvents_append, decodedEvents_append]
  exact congrArg₂ List.append (congrArg List.singleton observation) restore

theorem WrapperPublic.full_trace {s t : Arm64.State} (same : WrapperPublic s t)
    (hs : WrapperEntry s) (ht : WrapperEntry t) (a : FunctionalStages hs) (b : FunctionalStages ht) :
    trace hs.prefix a.first.out = trace ht.prefix b.first.out := by
  have front :=  same.power_events hs ht
  have pub0 := same.suffix_state hs ht a.first b.first
  have ls0 := ready_first hs a.first
  have rt0 : StageReady s.pc b.first.out 80 := same.pc ▸ ready_first ht b.first
  obtain ⟨e0, pub1⟩ := public_product .xProduct pub0 ls0 rt0 a.grants.xProduct b.grants.xProduct
  have ls1 : StageReady s.pc (xDecodeEntry a.first.out) 100 := ls0.advance a.grants.xProduct
  have rt1 : StageReady s.pc (xDecodeEntry b.first.out) 100 := rt0.advance b.grants.xProduct
  obtain ⟨e1, pub2⟩ := public_product (s := xDecodeEntry a.first.out) (t := xDecodeEntry b.first.out) .xDecode pub1 ls1 rt1 a.grants.xDecode b.grants.xDecode
  have ls2 : StageReady s.pc (yProductEntry a.first.out) 120 := ls1.advance a.grants.xDecode
  have rt2 : StageReady s.pc (yProductEntry b.first.out) 120 := rt1.advance b.grants.xDecode
  obtain ⟨e2, pub3⟩ := public_product (s := yProductEntry a.first.out) (t := yProductEntry b.first.out) .yProduct pub2 ls2 rt2 a.grants.yProduct b.grants.yProduct
  have ls3 : StageReady s.pc (yDecodeEntry a.first.out) 140 := ls2.advance a.grants.yProduct
  have rt3 : StageReady s.pc (yDecodeEntry b.first.out) 140 := rt2.advance b.grants.yProduct
  obtain ⟨e3, pub4⟩ := public_product (s := yDecodeEntry a.first.out) (t := yDecodeEntry b.first.out) .yDecode pub3 ls3 rt3 a.grants.yDecode b.grants.yDecode
  have returnedS := hs.returnABI a.first a.grants a.exitGrants
  have returnedT := ht.returnABI b.first b.grants b.exitGrants
  have e4 := public_exit (s := exitEntry a.first.out) (t := exitEntry b.first.out) pub4 a.exitGrants b.exitGrants
    (returnedS.pc.trans (same.link.trans returnedT.pc.symm))
  unfold trace
  rw [front, e0, e1, e2, e3, e4]

end Discv5.Imported.Secp256k1PointAffine.ARM64
