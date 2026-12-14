import ImportedProofs.Discv5SendWhoareyouRISCV64.MaskGeometry
import ImportedProofs.Discv5SendWhoareyouRISCV64.CopyRun

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

theorem header_copy_feeds_mask {binary : Binary} {base : Addr}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {original out : CPU}
    {child final : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))}
    {events : List Discv5.Copy.RISCV64.Access} {challenge : Challenge}
    (run : CopyRun binary base .header original (Fragment.header.run original)
      child final out peers events)
    (challengeLoan : ChallengeLoan original challenge)
    (ctx : (scratch original).Valid) (stack : (privateStack original).Valid)
    (recordCtx : (challengeSlot original).Disjoint (scratch original))
    (recordStack : (challengeSlot original).Disjoint (privateStack original))
    (observeRecord : ∀ a, (challengeSlot original).Contains a → layout.observed a)
    (observeScratch : ∀ a, (scratch original).Contains a → layout.observed a) :
    HeaderReady original out challenge ∧
      (Fragment.mask.run out).pc = base + BitVec.ofNat 64 Callee.ctr.site ∧
      MaskEncoding (Fragment.mask.run out) challenge := by
  obtain ⟨stackValid, stackWithin⟩ := callerFrame_inside stack
  have apart : (challengeSlot original).Disjoint (callerFrame original) :=
    fun a rec frame => recordStack a rec (stackWithin a frame)
  have regs : ∀ r ∈ ([9, 18, 19] : List Reg),
      out.reg r = (Fragment.header.run original).reg r := by
    intro r known
    apply run.saved r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl <;> decide
  have data := header_ready challengeLoan ctx stackValid recordCtx apart regs run.copied
    (fun a h outside => run.preserved a (h.elim (observeScratch a) (observeRecord a)) outside)
  refine ⟨data, ?_, data.encoding⟩
  have pc := (mask_arguments out).1
  rw [pc, run.returned]
  change base + 102#64 + 10#64 = base + 112#64
  rw [BitVec.add_assoc]
  rfl

theorem header_copy_preserves {binary : Binary} {base : Addr} {original out : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {child final : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))}
    {events : List Discv5.Copy.RISCV64.Access} {a : Addr}
    (run : CopyRun binary base .header original (Fragment.header.run original)
      child final out peers events)
    (ctx : (scratch original).Valid) (record : (challengeSlot original).Valid)
    (stack : (privateStack original).Valid)
    (apart : (challengeSlot original).Disjoint (scratch original))
    (outsideCtx : ¬(scratch original).Contains a)
    (outsideStack : ¬(privateStack original).Contains a)
    (seen : layout.observed a) :
    out.mem.read8 a = original.mem.read8 a := by
  obtain ⟨localStack, inside⟩ := callerFrame_inside stack
  have dst := (CopySegment.header.geometry ctx record apart).2.2.2.2
  exact (run.preserved a seen (fun h => outsideCtx (dst a h))).trans
    (header_preserves ctx localStack outsideCtx (fun h => outsideStack (inside a h)))

open Discv5.Copy.RISCV64 (CodeLoaded LinuxBoundary Placement codeRegion)

def CopyText (layout : TranslatedMemory) (base : Addr) (s : CPU) : Prop :=
  ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
    layout.observed (base + BitVec.ofNat 64 i.val) ∧
    s.mem.read8 (base + BitVec.ofNat 64 i.val) = Discv5.Copy.RISCV64.imageBytes[i.val]

theorem CopyText.native {layout : TranslatedMemory} {p : Placement} {code : Addr}
    {s : CPU} {native : RegisterMachine}
    (text : CopyText layout code s) (view : VirtualState layout native s)
    (mapping : ∀ a, p.physical a = layout.backing a) : CodeLoaded p code native := by
  intro i
  obtain ⟨seen, byte⟩ := text i
  change native.mem[(p.physical (code + BitVec.ofNat 64 i.val)).toNat]?.getD 0 = _
  rw [mapping]
  exact (view.ram _ seen).trans byte

theorem CopyText.preserved {layout : TranslatedMemory} {code : Addr} {s t : CPU}
    (text : CopyText layout code s)
    (same : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
      t.mem.read8 (code + BitVec.ofNat 64 i.val) = s.mem.read8 (code + BitVec.ofNat 64 i.val)) :
    CopyText layout code t := fun i => ⟨(text i).1, (same i).trans (text i).2⟩

structure SegmentCopyLoan (p : Placement) (binary : Binary) (base : Addr) (segment : CopySegment)
    (original : CPU) (layout : TranslatedMemory) (ordinary : Addr → Prop) : Prop where
  textFit : (codeRegion (segment.callee.target binary base)).Valid
  textAligned : (segment.callee.target binary base).toNat % 4 = 0
  textDisjoint : (codeRegion (segment.callee.target binary base)).Disjoint
    (segment.target original)
  textSeen : ∀ a, (codeRegion (segment.callee.target binary base)).Contains a → layout.observed a
  returnAligned : (segment.callee.resume base).toNat % 2 = 0
  returnExec : p.executable (segment.callee.resume base)
  returnOutside : ¬(codeRegion (segment.callee.target binary base)).Contains (segment.callee.resume base)
  addressMap : ∀ a, p.physical a = layout.backing a
  ordinaryRAM : ∀ a, ordinary a → p.ordinary a
  ramOrdinary : ∀ a, p.ordinary a → ordinary a
  exclusive : ∀ a b, layout.observed a → (segment.target original).Contains b →
    layout.backing a = layout.backing b → a = b

attribute [local irreducible] Fragment.run Arm64.Memory.read64 Arm64.Memory.read8

set_option maxHeartbeats 3000000 in
theorem linked_copy_from_site {binary : Binary} {base : Addr} {original current : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered m : RegisterMachine}
    {p : Placement} {segment : CopySegment}
    (platform : PeerPlatform layout ordinary entered original)
    (view : VirtualState layout m current)
    (image : CallerText binary base original current)
    (system : SystemRegistersAgree entered m) (rights : SamePermission original current)
    (metadata : RAMFrame ordinary entered m)
    (site : current.pc = base + BitVec.ofNat 64 segment.callee.site)
    (stack : (current.reg 2#5).toNat % 16 = 0)
    (arguments : CopyRegisters original current segment)
    (ctx : (scratch original).Valid) (record : (challengeSlot original).Valid)
    (recordCtx : (challengeSlot original).Disjoint (scratch original))
    (observeRecord : ∀ a, (challengeSlot original).Contains a → layout.observed a)
    (observeScratch : ∀ a, (scratch original).Contains a → layout.observed a)
    (copy : SegmentCopyLoan p binary base segment original layout ordinary)
    (copyImage : CopyText layout (segment.callee.target binary base) current)
    (copyPlatform : ∀ child, VirtualState layout child (segment.callee.enter binary base current) →
      SystemRegistersAgree entered child → RAMFrame ordinary entered child →
      LinuxBoundary p child (codeRegion (segment.callee.target binary base))
        (segment.source original) (segment.target original))
    (linkPeer : Option (PeerWrite layout ordinary))
    (copyPeers : List (Option (PeerWrite layout ordinary)))
    (copyTicks : copyPeers.length = 7 * segment.bytes + 2) :
    ∃ child link final out events,
      ObservedJump layout ordinary original base segment.callee m linkPeer link child ∧
      CopyRun binary base segment original current child final out copyPeers events ∧
      SystemRegistersAgree entered final ∧ RAMFrame ordinary entered final ∧
      SamePermission original out := by
  obtain ⟨child, link, linked, jal, linkedSys, linkedMetadata⟩ :=
    image.link segment.callee platform view system rights metadata site linkPeer
  have mappedImage : CopyText layout (segment.callee.target binary base)
      (segment.callee.enter binary base current) :=
    copyImage.preserved (fun _ => rfl)
  have code := mappedImage.native linked.afterView copy.addressMap
  have childRAM := copyPlatform child linked.afterView linkedSys linkedMetadata
  have entry := copy_entry (segment := segment) linked arguments code copy.textFit copy.textAligned
    stack copy.returnAligned copy.returnExec copy.returnOutside ctx record recordCtx copy.textDisjoint childRAM
  obtain ⟨final, out, events, ran⟩ := run_copy_segment (segment := segment)
    linked arguments entry ctx record recordCtx observeScratch observeRecord copy.textSeen copy.addressMap
    copy.ordinaryRAM copy.ramOrdinary copy.exclusive copyPeers copyTicks
  exact ⟨child, link, final, out, events, jal, ran, linkedSys.trans ran.registers,
    linkedMetadata.trans ran.frame, fun a => (rights a).trans (ran.rights a)⟩

set_option maxHeartbeats 3000000 in
theorem linked_header_prefix {binary : Binary} {base : Addr} {original : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {challenge : Challenge} {p : Placement}
    (platform : PeerPlatform layout ordinary entered original)
    (initialView : VirtualState layout entered original)
    (initialText : CallerText binary base original original) (pc : original.pc = base)
    (scratchGrant : original.mem.canWrite (original.reg 10#5) 11168 = true)
    (saveGrant : original.mem.canWrite (original.reg 2#5 - 112#64) 112 = true)
    (stackAlign : (original.reg 2#5 - 112#64).toNat % 16 = 0)
    (scratchAlign : (original.reg 10#5).toNat % 8 = 0)
    (record : ChallengeLoan original challenge)
    (ctx : (scratch original).Valid) (stack : (privateStack original).Valid)
    (recordCtx : (challengeSlot original).Disjoint (scratch original))
    (recordStack : (challengeSlot original).Disjoint (privateStack original))
    (observeRecord : ∀ a, (challengeSlot original).Contains a → layout.observed a)
    (observeScratch : ∀ a, (scratch original).Contains a → layout.observed a)
    (textOutsideScratch : ∀ i < Crypto.Keccak256.byteLength binary.chunks,
      ¬(scratch original).Contains (base + BitVec.ofNat 64 i))
    (textOutsideStack : ∀ i < Crypto.Keccak256.byteLength binary.chunks,
      ¬(privateStack original).Contains (base + BitVec.ofNat 64 i))
    (copy : SegmentCopyLoan p binary base .header original layout ordinary)
    (copyLoaded : CopyText layout (Callee.copyHeader.target binary base) original)
    (copyOutsideScratch : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
      ¬(scratch original).Contains (Callee.copyHeader.target binary base + BitVec.ofNat 64 i.val))
    (copyOutsideStack : ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length,
      ¬(privateStack original).Contains (Callee.copyHeader.target binary base + BitVec.ofNat 64 i.val))
    (copyPlatform : ∀ child, VirtualState layout child (Callee.copyHeader.enter binary base (Fragment.header.run original)) →
      SystemRegistersAgree entered child → RAMFrame ordinary entered child →
      LinuxBoundary p child (codeRegion (Callee.copyHeader.target binary base))
        (CopySegment.header.source original) (CopySegment.header.target original))
    (prologuePeers : List (Option (PeerWrite layout ordinary)))
    (prologueTicks : prologuePeers.length = (Fragment.header.events original).length)
    (linkPeer : Option (PeerWrite layout ordinary))
    (copyPeers : List (Option (PeerWrite layout ordinary))) (copyTicks : copyPeers.length = 331) :
    ∃ before asts child link final out events,
      ObservedPath layout ordinary original entered prologuePeers asts before (Fragment.header.events original) ∧
      ObservedJump layout ordinary original base .copyHeader before linkPeer link child ∧
      CopyRun binary base .header original (Fragment.header.run original)
        child final out copyPeers events ∧
      HeaderReady original out challenge ∧
      SystemRegistersAgree entered final ∧ RAMFrame ordinary entered final ∧
      SamePermission original out := by
  have stack8 : (original.reg 2#5 - 112#64).toNat % 8 = 0 := by omega
  obtain ⟨before, asts, started, viewed, checked, metadata, rights, site, sp, _, _, _⟩ :=
    header_with_peers platform initialView (fun _ _ => rfl) (fun _ => rfl)
      (RAMFrame.refl _ _) initialText pc stack8 scratchAlign saveGrant scratchGrant
      prologuePeers prologueTicks
  obtain ⟨localFit, localInside⟩ := callerFrame_inside stack
  have text : CallerText binary base original (Fragment.header.run original) :=
    initialText.after rights (fun i hi => header_preserves ctx localFit
      (textOutsideScratch i hi) (fun h => textOutsideStack i hi (localInside _ h)))
  have copyImage : CopyText layout (Callee.copyHeader.target binary base) (Fragment.header.run original) :=
    copyLoaded.preserved (fun i => header_preserves ctx localFit (copyOutsideScratch i)
      (fun h => copyOutsideStack i (localInside _ h)))
  obtain ⟨child, linkAst, final, out, events, jal, ran, stable, finalFrame, finalRights⟩ :=
    linked_copy_from_site (segment := .header) platform viewed text checked rights metadata site
      (by rwa [sp]) (header_copy_registers original) ctx record.region recordCtx observeRecord
      observeScratch copy copyImage copyPlatform linkPeer copyPeers copyTicks
  have ready : HeaderReady original out challenge :=
    (header_copy_feeds_mask (binary := binary) (base := base)
      (peers := copyPeers) ran record ctx stack recordCtx recordStack
    observeRecord observeScratch).1
  exact ⟨before, asts, child, linkAst, final, out, events, started, jal, ran, ready,
    stable, finalFrame, finalRights⟩

end Discv5.SendWhoareyou.RISCV64
