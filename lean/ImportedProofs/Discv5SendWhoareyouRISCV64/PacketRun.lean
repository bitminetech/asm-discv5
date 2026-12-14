import ImportedProofs.Discv5SendWhoareyouRISCV64.PacketBuild

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

def SegmentPlatform (p : Placement) (binary : Binary) (base : Addr) (segment : CopySegment)
    (original : CPU) (layout : TranslatedMemory) (ordinary : Addr → Prop) (entered : RegisterMachine) : Prop :=
  ∀ current : CPU, ∀ child : RegisterMachine, VirtualState layout child
    (segment.callee.enter binary base current) →
    SystemRegistersAgree entered child → RAMFrame ordinary entered child →
    LinuxBoundary p child (codeRegion (segment.callee.target binary base))
      (segment.source original) (segment.target original)

attribute [local irreducible] Fragment.run
set_option maxRecDepth 12000

set_option maxHeartbeats 4500000 in
theorem linked_packet_from_mask {binary : Binary} {base : Addr} {original current : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    {challenge : Challenge} {ivPlacement maskPlacement : Placement}
    (platform : PeerPlatform layout ordinary entered original)
    (view : VirtualState layout m current)
    (system : SystemRegistersAgree entered m)
    (rights : SamePermission original current) (metadata : RAMFrame ordinary entered m)
    (image : CallerText binary base original current)
    (observeCode : ∀ i < byteLength binary.chunks, layout.observed (base + BitVec.ofNat 64 i))
    (textOutsideCtx : ∀ i < byteLength binary.chunks,
      ¬(scratch original).Contains (base + BitVec.ofNat 64 i))
    (pc : current.pc = Callee.ctr.resume base)
    (stackAligned : (current.reg 2#5).toNat % 16 = 0)
    (scratchPointer : current.reg 26#5 = original.reg 10#5)
    (recordPointer : current.reg 9#5 = original.reg 11#5)
    (maskPointer : current.reg 19#5 = (maskListRegion original).base)
    (ctx : (scratch original).Valid) (rec : (challengeSlot original).Valid)
    (apart : (challengeSlot original).Disjoint (scratch original))
    (seeScratch : ∀ a, (scratch original).Contains a → layout.observed a)
    (seeRecord : ∀ a, (challengeSlot original).Contains a → layout.observed a)
    (scratchAlign : (current.reg 26#5).toNat % 8 = 0)
    (scratchWrite : current.mem.canWrite (current.reg 26#5) 6800 = true)
    (endpoint : ∀ i : Fin 32, current.mem.read8 (atByte (original.reg 11#5 + 32#64) i.val) =
      Discv5.SendPacket.endpointBytes challenge.destination challenge.padding i)
    (udp : challenge.destination.wellFormed)
    (iv : ∀ i : Fin 16, current.mem.read8 (atByte (original.reg 11#5 + 72#64) i.val) =
      challenge.iv[i].toBitVec)
    (mask : ∀ (i : Nat) (hi : i < challenge.maskedHeader.size),
      current.mem.read8 (atByte ((CopySegment.masked.source original).base) i) =
        challenge.maskedHeader[i].toBitVec)
    (ivImage : CopyText layout (Callee.copyIV.target binary base) current)
    (maskImage : CopyText layout (Callee.copyMasked.target binary base) current)
    (ivImageOutsideCtx : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
      ¬(scratch original).Contains (Callee.copyIV.target binary base + BitVec.ofNat 64 i.val))
    (maskImageOutsideCtx : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
      ¬(scratch original).Contains (Callee.copyMasked.target binary base + BitVec.ofNat 64 i.val))
    (ivLoan : SegmentCopyLoan ivPlacement binary base .iv original layout ordinary)
    (maskLoan : SegmentCopyLoan maskPlacement binary base .masked original layout ordinary)
    (ivPlatform : SegmentPlatform ivPlacement binary base .iv original layout ordinary entered)
    (maskPlatform : SegmentPlatform maskPlacement binary base .masked original layout ordinary entered)
    (ivSetupPeers : List (Option (PeerWrite layout ordinary)))
    (ivSetupTicks : ivSetupPeers.length = (Fragment.iv.events current).length)
    (ivLinkPeer : Option (PeerWrite layout ordinary))
    (ivPeers : List (Option (PeerWrite layout ordinary))) (ivTicks : ivPeers.length = 114)
    (maskSetupPeers : List (Option (PeerWrite layout ordinary))) (maskSetupTicks : maskSetupPeers.length = 2)
    (maskLinkPeer : Option (PeerWrite layout ordinary))
    (maskPeers : List (Option (PeerWrite layout ordinary))) (maskTicks : maskPeers.length = 331)
    (sendSetupPeers : List (Option (PeerWrite layout ordinary))) (sendTicks : sendSetupPeers.length = 2) :
    ∃ ivSetup ivOps ivEnter ivLink ivFinal ivOut ivTrace maskSetup maskOps maskEnter maskLink
      maskFinal maskOut maskTrace final sendOps,
      ObservedPath layout ordinary original m ivSetupPeers ivOps ivSetup (Fragment.iv.events current) ∧
      ObservedJump layout ordinary original base .copyIV ivSetup ivLinkPeer ivLink ivEnter ∧
      CopyRun binary base .iv original (Fragment.iv.run current) ivEnter ivFinal ivOut ivPeers ivTrace ∧
      ObservedPath layout ordinary original ivFinal maskSetupPeers maskOps maskSetup (Fragment.masked.events ivOut) ∧
      ObservedJump layout ordinary original base .copyMasked maskSetup maskLinkPeer maskLink maskEnter ∧
      CopyRun binary base .masked original (Fragment.masked.run ivOut)
        maskEnter maskFinal maskOut maskPeers maskTrace ∧
      ObservedPath layout ordinary original maskFinal sendSetupPeers sendOps final (Fragment.send.events maskOut) ∧
      VirtualState layout final (Fragment.send.run maskOut) ∧
      SystemRegistersAgree entered final ∧ RAMFrame ordinary entered final ∧
      SamePermission original (Fragment.send.run maskOut) ∧
      CallerText binary base original (Fragment.send.run maskOut) ∧
      (Fragment.send.run maskOut).pc = base + BitVec.ofNat 64 Callee.sendPacket.site ∧
      PacketReady (Fragment.send.run maskOut) (original.reg 10#5) (original.reg 11#5) challenge := by
  have aligned : base.toNat % 2 = 0 := by have h := image.alignment; omega
  have beginIv : current.pc = base + BitVec.ofNat 64 Fragment.iv.entryOffset := pc
  obtain ⟨ivSetup, ivOps, ivRun, ivView, ivStable, ivFrame, ivRights⟩ :=
    Fragment.iv.retire_with_peers binary base platform view system rights metadata aligned beginIv
      image.loaded image.readonly image.executable (packet_data_grants _ scratchAlign scratchWrite)
      ivSetupPeers ivSetupTicks
  have ivCaller : CallerText binary base original (Fragment.iv.run current) := by
    have permission : SamePermission current (Fragment.iv.run current) :=
      fun a => (rights a).symm.trans (ivRights a)
    exact image.after permission (fun i hi => iv_preserves scratchPointer ctx
      (fun h => textOutsideCtx i hi ((packet_header_valid ctx).2 _ h)))
  have atIV : (Fragment.iv.run current).pc = base + BitVec.ofNat 64 Callee.copyIV.site := by
    rw [(iv_arguments current).1, pc]
    change base + 116#64 + 42#64 = base + 158#64
    rw [BitVec.add_assoc]
    rfl
  have invSP : (Fragment.iv.run current).reg 2#5 = current.reg 2#5 :=
    iv_keeps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ivText : CopyText layout (Callee.copyIV.target binary base) (Fragment.iv.run current) :=
    ivImage.preserved (fun i => iv_preserves scratchPointer ctx
      (fun h => ivImageOutsideCtx i ((packet_header_valid ctx).2 _ h)))
  obtain ⟨ivEnter, ivLink, ivFinal, ivOut, ivTrace, ivJAL, copiedIV, ivSys, ivRAM, ivPerm⟩ :=
    linked_copy_from_site (segment := .iv) platform ivView ivCaller (system.trans ivStable)
      ivRights (metadata.trans ivFrame) atIV (by rwa [invSP])
      (iv_copy_registers scratchPointer recordPointer) ctx rec apart seeRecord seeScratch
      ivLoan ivText (ivPlatform _) ivLinkPeer ivPeers ivTicks
  have ivTarget := (CopySegment.iv.geometry ctx rec apart).2.2.2.2
  have copiedIVImage : CallerText binary base original ivOut :=
    ivCaller.after_copy copiedIV observeCode (fun i hi h => textOutsideCtx i hi (ivTarget _ h))
  have maskBegin : ivOut.pc = base + BitVec.ofNat 64 Fragment.masked.entryOffset := copiedIV.returned
  have noMaskOps : ∀ a ∈ Fragment.masked.data ivOut, a.permitted ivOut.mem = true := by
    rw [masked_data]
    simp
  obtain ⟨maskSetup, maskOps, maskRun, maskView, maskStable, maskFrame, maskRights⟩ :=
    Fragment.masked.retire_with_peers binary base platform copiedIV.view ivSys ivPerm ivRAM aligned
      maskBegin copiedIVImage.loaded copiedIVImage.readonly copiedIVImage.executable noMaskOps
      maskSetupPeers maskSetupTicks
  have maskArgs := masked_arguments ivOut
  have maskedMem := maskArgs.2.2.2.2
  have maskCaller : CallerText binary base original (Fragment.masked.run ivOut) :=
    copiedIVImage.after (fun a => by rw [maskedMem]) (fun i hi => by rw [maskedMem])
  have atMasked : (Fragment.masked.run ivOut).pc = base + BitVec.ofNat 64 Callee.copyMasked.site := by
    rw [maskArgs.1, copiedIV.returned]
    change base + 162#64 + 8#64 = base + 170#64
    rw [BitVec.add_assoc]
    rfl
  have spIV : ivOut.reg 2#5 = (Fragment.iv.run current).reg 2#5 := copiedIV.saved 2 (by decide)
  have spMask : (Fragment.masked.run ivOut).reg 2#5 = ivOut.reg 2#5 :=
    masked_keeps (by decide) (by decide)
  have cursor : ivOut.reg 10#5 = original.reg 10#5 + 6816#64 := by
    have h := copiedIV.cursor
    change ivOut.reg 10#5 = original.reg 10#5 + 6800#64 + 16#64 at h
    rw [BitVec.add_assoc] at h
    exact h
  have maskSource : ivOut.reg 19#5 = original.reg 10#5 + 11096#64 :=
    (copiedIV.saved 19 (by decide)).trans
      ((iv_keeps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans maskPointer)
  have maskText : CopyText layout (Callee.copyMasked.target binary base) (Fragment.masked.run ivOut) := by
    apply maskImage.preserved
    intro i
    rw [maskedMem]
    have keep := copiedIV.preserved _ (maskImage i).1
      (fun h => maskImageOutsideCtx i (ivTarget _ h))
    exact keep.trans (iv_preserves scratchPointer ctx
      (fun h => maskImageOutsideCtx i ((packet_header_valid ctx).2 _ h)))
  obtain ⟨maskEnter, maskLink, maskFinal, maskOut, maskTrace, maskJAL, copiedMask, maskSys, maskRAM,
    maskPerm⟩ :=
    linked_copy_from_site (segment := .masked) platform maskView maskCaller (ivSys.trans maskStable)
      maskRights (ivRAM.trans maskFrame) atMasked (by rwa [spMask, spIV, invSP])
      (masked_copy_registers cursor maskSource) ctx rec apart seeRecord seeScratch
      maskLoan maskText (maskPlatform _) maskLinkPeer maskPeers maskTicks
  have maskTarget := (CopySegment.masked.geometry ctx rec apart).2.2.2.2
  have copiedMaskImage : CallerText binary base original maskOut :=
    maskCaller.after_copy copiedMask observeCode (fun i hi h => textOutsideCtx i hi (maskTarget _ h))
  have beginSend : maskOut.pc = base + BitVec.ofNat 64 Fragment.send.entryOffset := copiedMask.returned
  have noSendOps : ∀ a ∈ Fragment.send.data maskOut, a.permitted maskOut.mem = true := by
    rw [send_data]
    simp
  obtain ⟨final, sendOps, sendRun, sendView, sendStable, sendFrame, sendRights⟩ :=
    Fragment.send.retire_with_peers binary base platform copiedMask.view maskSys maskPerm maskRAM aligned
      beginSend copiedMaskImage.loaded copiedMaskImage.readonly copiedMaskImage.executable noSendOps
      sendSetupPeers sendTicks
  obtain ⟨sendPC, _, _, sendMem⟩ := send_arguments maskOut
  have sendImage : CallerText binary base original (Fragment.send.run maskOut) :=
    copiedMaskImage.after (fun a => by rw [sendMem]) (fun i hi => by rw [sendMem])
  have atSend : (Fragment.send.run maskOut).pc = base + BitVec.ofNat 64 Callee.sendPacket.site := by
    rw [sendPC, copiedMask.returned]
    change base + 174#64 + 6#64 = base + 180#64
    rw [BitVec.add_assoc]
    rfl
  exact ⟨ivSetup, ivOps, ivEnter, ivLink, ivFinal, ivOut, ivTrace, maskSetup, maskOps,
    maskEnter, maskLink, maskFinal, maskOut, maskTrace, final, sendOps,
    ivRun, ivJAL, copiedIV, maskRun, maskJAL, copiedMask, sendRun, sendView,
    maskSys.trans sendStable, maskRAM.trans sendFrame, sendRights, sendImage, atSend,
    copies_build_packet copiedIV copiedMask scratchPointer recordPointer ctx rec apart
      seeScratch seeRecord endpoint udp iv mask⟩

theorem PacketReady.after_link {s : CPU} {binary : Binary} {base scratchPtr recordPtr : Addr}
    {challenge : Challenge} (encoded : PacketReady s scratchPtr recordPtr challenge) :
    PacketReady (Callee.sendPacket.enter binary base s) scratchPtr recordPtr challenge := by
  have sameMem (call : Callee) : (call.enter binary base s).mem = s.mem := rfl
  have mem := sameMem .sendPacket
  refine ⟨(Callee.sendPacket.non_link_reg binary base s 10#5 (by decide)).trans encoded.scratch,
    (Callee.sendPacket.non_link_reg binary base s 11#5 (by decide)).trans encoded.destination,
    encoded.udp, ?_, ?_, ?_⟩
  · intro i; rw [mem]; exact encoded.endpoint i
  · rw [mem]; exact encoded.count
  · intro i fit; rw [mem]; exact encoded.payload i fit

set_option maxHeartbeats 4500000 in
theorem linked_send_from_ready {binary : Binary} {base : Addr} {original current : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    {challenge : Challenge} {p : Discv5.Bucket.RISCV64.Placement} {actual : Nat}
    (platform : PeerPlatform layout ordinary entered original)
    (view : VirtualState layout m current)
    (system : SystemRegistersAgree entered m) (rights : SamePermission original current)
    (metadata : RAMFrame ordinary entered m)
    (image : CallerText binary base original current)
    (atCall : current.pc = base + BitVec.ofNat 64 Callee.sendPacket.site)
    (ready : PacketReady current (original.reg 10#5) (original.reg 11#5) challenge)
    (makeEntry : ∀ child, VirtualState layout child (Callee.sendPacket.enter binary base current) →
      SystemRegistersAgree entered child → RAMFrame ordinary entered child →
      Discv5.SendPacket.RISCV64.Inputs p child challenge.destination challenge.padding challenge.wireBytes →
      Discv5.SendPacket.RISCV64.Entry p actual child (Callee.sendPacket.target binary base))
    (mapping : ∀ a, p.physical a = layout.backing a)
    (recordFit : (challengeSlot original).Valid) (ctxFit : (scratch original).Valid)
    (observeRecord : ∀ a, (challengeSlot original).Contains a → layout.observed a)
    (observeScratch : ∀ a, (scratch original).Contains a → layout.observed a)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ child ast out events,
      ObservedJump layout ordinary original base .sendPacket m peer ast child ∧
      VirtualState layout child (Callee.sendPacket.enter binary base current) ∧
      SystemRegistersAgree entered child ∧ RAMFrame ordinary entered child ∧
      Discv5.SendPacket.RISCV64.Inputs p child challenge.destination challenge.padding challenge.wireBytes ∧
      Discv5.SendPacket.RISCV64.Entry p actual child (Callee.sendPacket.target binary base) ∧
      Discv5.SendPacket.RISCV64.Completed (Callee.sendPacket.target binary base) child out events ∧
      events.length ≤ 18000 ∧ out.regs.get? .PC = some (Callee.sendPacket.resume base) ∧
      out.regs.get? .x2 = child.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr out i = Discv5.Bucket.RISCV64.savedGpr child i) ∧
      RAMFrame p.ordinary child out ∧ publication p child out challenge := by
  obtain ⟨child, ast, linked, jal, enteredSys, enteredFrame⟩ :=
    image.link .sendPacket platform view system rights metadata atCall peer
  have recordBytes := slice_within recordFit (offset := 32) (bytes := 32)
    (by change _ ≤ 136; decide) (by decide)
  have countBytes := slice_within ctxFit (offset := 6792) (bytes := 8)
    (by change _ ≤ 65536; decide) (by decide)
  have payloadSpace := slice_within ctxFit (offset := 6800) (bytes := 63)
    (by change _ ≤ 65536; decide) (by decide)
  have endpoint (i : Fin 32) : layout.observed (atByte (original.reg 11#5 + 32#64) i.val) :=
    observeRecord _ (recordBytes.2 _ (region_byte recordBytes.1 i.isLt))
  have count (i : Nat) (fit : i < 8) : layout.observed
      (atByte (original.reg 10#5 + 6776#64 + 16#64) i) := by
    have offset : original.reg 10#5 + 6776#64 + 16#64 = (slice (scratch original) 6792 8).base := by
      rw [BitVec.add_assoc]
      rfl
    rw [offset]
    exact observeScratch _ (countBytes.2 _ (region_byte countBytes.1 fit))
  have payload (i : Nat) (fit : i < challenge.wireBytes.size) : layout.observed
      (atByte (original.reg 10#5 + 6776#64 + 24#64) i) := by
    have offset : original.reg 10#5 + 6776#64 + 24#64 = (slice (scratch original) 6800 63).base := by
      rw [BitVec.add_assoc]
      rfl
    rw [offset]
    rw [wire_size] at fit
    exact observeScratch _ (payloadSpace.2 _ (region_byte payloadSpace.1 fit))
  have inputs := send_inputs linked.afterView mapping ready.after_link endpoint count payload
  have entry := makeEntry child linked.afterView enteredSys enteredFrame inputs
  obtain ⟨out, events, done, bound, pc, sp, kept, frame, result⟩ :=
    send_matches_reference linked entry mapping ready.after_link endpoint count payload
  exact ⟨child, ast, out, events, jal, linked.afterView, enteredSys, enteredFrame,
    inputs, entry, done, bound, pc, sp, kept, frame, result⟩

end Discv5.SendWhoareyou.RISCV64
