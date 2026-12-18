import ImportedProofs.Discv5SendWhoareyouRISCV64.HeaderRun

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (read8_of_cell)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure MaskNativeLoan (base : Addr) (s : CPU) (seen : Addr → Prop) : Prop where
  regions : WrapperCallRegions base s 72 72
  aligned : base.toNat % 2 = 0
  returnAligned : (s.reg 1#5).toNat % 2 = 0
  code : CtrCodeLoaded base s.mem
  executable : CodeExecutable base s
  literals : CtrLiteralsLoaded base s.mem
  observed : ∀ a, codeBytes base a → seen a
  fetches : CtrUserFetchGrants base s

attribute [local irreducible] Fragment.run

set_option maxHeartbeats 4500000 in
theorem linked_mask_from_header {binary : Binary} {base : Addr} {original current : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    {challenge : Challenge}
    (platform : PeerPlatform layout ordinary entered original)
    (view : VirtualState layout m current)
    (system : SystemRegistersAgree entered m)
    (rights : SamePermission original current) (metadata : RAMFrame ordinary entered m)
    (ready : HeaderReady original current challenge)
    (pc : current.pc = Callee.copyHeader.resume base)
    (image : CallerText binary base original current)
    (loan : MaskNativeLoan (Callee.ctr.target binary base)
      (Callee.ctr.enter binary base (Fragment.mask.run current)) layout.observed)
    (argsPeers : List (Option (PeerWrite layout ordinary)))
    (argsTicks : argsPeers.length = (Fragment.mask.events current).length)
    (linkPeer : Option (PeerWrite layout ordinary))
    (nativePeers : List (Option (PeerWrite layout ordinary)))
    (nativeTicks : nativePeers.length = (wrapperSuccessEvents
      (Callee.ctr.enter binary base (Fragment.mask.run current))).length) :
    ∃ before args child link final ops out,
      ObservedPath layout ordinary original m argsPeers args before (Fragment.mask.events current) ∧
      ObservedJump layout ordinary original base .ctr before linkPeer link child ∧
      ObservedPath layout ordinary original child nativePeers ops final
        (wrapperSuccessEvents (Callee.ctr.enter binary base (Fragment.mask.run current))) ∧
      VirtualState layout final out ∧ SystemRegistersAgree entered final ∧
      RAMFrame ordinary entered final ∧ SamePermission original out ∧
      out.pc = Callee.ctr.resume base ∧ out.reg 2#5 = current.reg 2#5 ∧
      out.reg 9#5 = original.reg 11#5 ∧ out.reg 19#5 = (maskListRegion original).base ∧
      out.reg 26#5 = current.reg 26#5 ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = current.reg r) ∧
      (∀ a, layout.observed a →
        ¬(wrapperAllocation (Callee.ctr.enter binary base (Fragment.mask.run current))).Contains a →
        ¬(wrapperOutputRegion (Callee.ctr.enter binary base (Fragment.mask.run current)) 72).Contains a →
        out.mem.cells a = current.mem.cells a) ∧
      (∀ (i : Nat) (hi : i < challenge.maskedHeader.size),
        layout.observed (atByte ((CopySegment.masked.source original).base) i) →
        out.mem.read8 (atByte ((CopySegment.masked.source original).base) i) =
          challenge.maskedHeader[i].toBitVec) := by
  let arranged := Fragment.mask.run current
  let cpu := Callee.ctr.enter binary base arranged
  have aligned : base.toNat % 2 = 0 := by have h := image.alignment; omega
  have start : current.pc = base + BitVec.ofNat 64 Fragment.mask.entryOffset := pc
  have empty : ∀ a ∈ Fragment.mask.data current, a.permitted current.mem = true := by
    rw [mask_data]
    simp
  obtain ⟨before, args, packed, seen, stable, frame, arrangedRights⟩ :=
    Fragment.mask.retire_with_peers binary base platform view system rights metadata aligned start
      image.loaded image.readonly image.executable empty argsPeers argsTicks
  have argsFacts := mask_arguments current
  have memory : arranged.mem = current.mem := argsFacts.2.2.2.2.2
  have atMask : arranged.pc = base + BitVec.ofNat 64 Callee.ctr.site := by
    change (Fragment.mask.run current).pc = _
    rw [argsFacts.1, pc]
    change base + 102#64 + 10#64 = base + 112#64
    rw [BitVec.add_assoc]
    rfl
  have maskImage : CallerText binary base original arranged :=
    image.after (fun a => by rw [memory]) (fun i hi => by rw [memory])
  obtain ⟨child, ast, linked, jal, enteredSys, enteredFrame⟩ :=
    maskImage.link .ctr platform seen (system.trans stable) arrangedRights
      (metadata.trans frame) atMask linkPeer
  have link := (ctr_resumes binary base arranged).2
  have returnEven : (Callee.ctr.resume base).toNat % 2 = 0 := by
    rw [← link]
    exact loan.returnAligned
  have encoded : MaskEncoding cpu challenge := Callee.mask_encoding binary base ready.encoding
  obtain ⟨final, ops, out, ran, viewOut, stableOut, frameOut, rightsOut, pcOut, fixed, spOut, _,
    frameBytes, saved, payload⟩ :=
    linked_mask_stage linked platform enteredSys arrangedRights enteredFrame nativePeers
      ⟨loan.regions, loan.aligned, returnEven, encoded, loan.code, loan.executable, loan.literals,
        loan.observed, loan.fetches, nativeTicks⟩
  have kept (r : Reg) (i : Fin 13) (slot : (frameSlot i.val).register = r)
      (nolink : r ≠ 1#5) (a0 : r ≠ 10) (a1 : r ≠ 11) (a2 : r ≠ 12) (a3 : r ≠ 13) :
      out.reg r = current.reg r := by
    have h := saved i
    rw [slot] at h
    exact h.trans ((Callee.ctr.non_link_reg binary base arranged r nolink).trans
      (mask_keeps a0 a1 a2 a3))
  refine ⟨before, args, child, ast, final, ops, out, packed, jal, ran, viewOut,
    enteredSys.trans stableOut, enteredFrame.trans frameOut, rightsOut, pcOut, ?_,
    (kept 9 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.record,
    (kept 19 4 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.destination,
    kept 26 11 rfl (by decide) (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · exact spOut.trans ((Callee.ctr.non_link_reg binary base arranged 2#5 (by decide)).trans
      (mask_keeps (by decide) (by decide) (by decide) (by decide)))
  · intro r platformReg
    refine (fixed r platformReg).trans ?_
    rcases platformReg with rfl | rfl <;>
      exact (Callee.ctr.non_link_reg binary base arranged _ (by decide)).trans
        (mask_keeps (by decide) (by decide) (by decide) (by decide))
  · intro a observed stack output
    obtain ⟨io, allocated, resultSize⟩ := mask_frame_limits loan.regions stack output
    have data := frameBytes a observed io allocated (by rwa [encoded.length, encoded.count])
    apply data.trans
    change arranged.mem.cells a = _
    rw [memory]
  · intro i hi observed
    have target : wrapperTarget cpu = (CopySegment.masked.source original).base := by
      rw [wrapperTarget, Callee.non_link_reg .ctr binary base arranged 13#5 (by decide),
        argsFacts.2.2.2.2.1, ready.destination]
      change original.reg 10#5 + 11096#64 + 24#64 = original.reg 10#5 + 11120#64
      rw [BitVec.add_assoc]
      rfl
    have byte := payload i hi
    rw [target] at byte
    exact byte observed

end Discv5.SendWhoareyou.RISCV64
