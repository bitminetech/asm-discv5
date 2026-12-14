import ImportedProofs.Discv5SendWhoareyouRISCV64.MaskRun
import ImportedProofs.Discv5SendWhoareyouRISCV64.SendStage

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64
open Crypto.ChaCha20 (atByte)
open Crypto.ARM64.Imported (read8_of_cell)
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (writesAddress read64_of_bytes)

def packetHeader (s : CPU) : Region := slice (scratch s) 6776 24

theorem packet_header_valid {s : CPU} (ctx : (scratch s).Valid) :
    (packetHeader s).Valid ∧ ∀ a, (packetHeader s).Contains a → (scratch s).Contains a :=
  slice_within ctx (by change _ ≤ 65536; decide) (by decide)

theorem iv_preserves {original s : CPU} {a : Addr}
    (scratchPointer : s.reg 26#5 = original.reg 10#5)
    (ctx : (scratch original).Valid) (outside : ¬(packetHeader original).Contains a) :
    (Fragment.iv.run s).mem.read8 a = s.mem.read8 a := by
  apply read8_of_cell
  apply Fragment.frame
  intro access inside
  rw [iv_data, scratchPointer] at inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  have header := (packet_header_valid ctx).1
  have at16 : (packetHeader original).base + 16#64 = original.reg 10#5 + 6792#64 := by
    change original.reg 10#5 + 6776#64 + 16#64 = _
    rw [BitVec.add_assoc]
    rfl
  have at0 : (packetHeader original).base + 0#64 = original.reg 10#5 + 6776#64 := by
    rw [BitVec.add_zero]
    rfl
  have at8 : (packetHeader original).base + 8#64 = original.reg 10#5 + 6784#64 := by
    change original.reg 10#5 + 6776#64 + 8#64 = _
    rw [BitVec.add_assoc]
    rfl
  rcases inside with rfl | rfl | rfl
  · intro hit
    rw [← at16] at hit
    exact outside (region_double header 16 (by change _ ≤ 24; decide) hit)
  · intro hit
    rw [← at0] at hit
    exact outside (region_double header 0 (by change _ ≤ 24; decide) hit)
  · intro hit
    rw [← at8] at hit
    exact outside (region_double header 8 (by change _ ≤ 24; decide) hit)

theorem packet_header_apart {s : CPU} (ctx : (scratch s).Valid) {a : Addr}
    (off bytes : Nat) (fit : off + bytes ≤ (scratch s).size) (nonzero : 0 < bytes)
    (disjoint : off + bytes ≤ 6776 ∨ 6800 ≤ off)
    (hit : (slice (scratch s) off bytes).Contains a) :
    ¬(packetHeader s).Contains a := by
  have start := slice_base ctx fit nonzero
  have hdr := slice_base ctx (offset := 6776) (bytes := 24) (by change _ ≤ 65536; decide) (by decide)
  intro clash
  change (slice (scratch s) 6776 24).base.toNat ≤ a.toNat ∧
    a.toNat < (slice (scratch s) 6776 24).base.toNat + 24 at clash
  change (slice (scratch s) off bytes).base.toNat ≤ a.toNat ∧
    a.toNat < (slice (scratch s) off bytes).base.toNat + bytes at hit
  rw [start] at hit
  rw [hdr] at clash
  omega

theorem iv_keeps_masked {original s : CPU} {challenge : Challenge}
    (scratchPointer : s.reg 26#5 = original.reg 10#5)
    (ctx : (scratch original).Valid)
    (masked : ∀ (i : Nat) (hi : i < challenge.maskedHeader.size),
      s.mem.read8 (atByte ((CopySegment.masked.source original).base) i) =
        challenge.maskedHeader[i].toBitVec) :
    ∀ (i : Nat) (hi : i < challenge.maskedHeader.size),
      (Fragment.iv.run s).mem.read8 (atByte ((CopySegment.masked.source original).base) i) =
        challenge.maskedHeader[i].toBitVec := by
  intro i hi
  have hlen : challenge.maskedHeader.size = 47 := by
    unfold Challenge.maskedHeader
    rw [Crypto.Reference.aes128CtrXor_size]
    exact header_size challenge
  have bytes : i < 47 := by rwa [hlen] at hi
  have good := slice_within ctx (offset := 11120) (bytes := 47)
    (by change _ ≤ 65536; decide) (by decide)
  have notHeader := packet_header_apart ctx 11120 47 (by change _ ≤ 65536; decide)
    (by decide) (.inr (by decide)) (region_byte good.1 bytes)
  exact (iv_preserves scratchPointer ctx notHeader).trans (masked i hi)

private theorem scratch_spans_apart {s : CPU} (ctx : (scratch s).Valid)
    {x y xSize ySize : Nat} (xFit : x + xSize ≤ (scratch s).size)
    (yFit : y + ySize ≤ (scratch s).size) (xPositive : 0 < xSize) (yPositive : 0 < ySize)
    (separate : x + xSize ≤ y ∨ y + ySize ≤ x) :
    (slice (scratch s) x xSize).Disjoint (slice (scratch s) y ySize) := by
  intro a left right
  have xBase := slice_base ctx xFit xPositive
  have yBase := slice_base ctx yFit yPositive
  change (slice (scratch s) x xSize).base.toNat ≤ a.toNat ∧
    a.toNat < (slice (scratch s) x xSize).base.toNat + xSize at left
  change (slice (scratch s) y ySize).base.toNat ≤ a.toNat ∧
    a.toNat < (slice (scratch s) y ySize).base.toNat + ySize at right
  rw [xBase] at left
  rw [yBase] at right
  omega

open LeanRV64D Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

attribute [local irreducible] Fragment.run Arm64.Memory.read64 Arm64.Memory.read8

set_option maxHeartbeats 3500000 in
theorem copies_build_packet {binary : Binary} {base : Addr} {original current ivOut out : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {ivChild ivDone maskChild maskDone : RegisterMachine}
    {ivPeers maskPeers : List (Option (PeerWrite layout ordinary))} {challenge : Challenge}
    {ivTrace maskTrace : List Discv5.Copy.RISCV64.Access}
    (ivRan : CopyRun binary base .iv original (Fragment.iv.run current)
      ivChild ivDone ivOut ivPeers ivTrace)
    (maskRan : CopyRun binary base .masked original (Fragment.masked.run ivOut)
      maskChild maskDone out maskPeers maskTrace)
    (scratchPointer : current.reg 26#5 = original.reg 10#5)
    (recordPointer : current.reg 9#5 = original.reg 11#5)
    (ctx : (scratch original).Valid) (rec : (challengeSlot original).Valid)
    (apart : (challengeSlot original).Disjoint (scratch original))
    (seeScratch : ∀ a, (scratch original).Contains a → layout.observed a)
    (seeRecord : ∀ a, (challengeSlot original).Contains a → layout.observed a)
    (endpoint : ∀ i : Fin 32, current.mem.read8 (atByte (original.reg 11#5 + 32#64) i.val) =
      Discv5.SendPacket.endpointBytes challenge.destination challenge.padding i)
    (udp : challenge.destination.wellFormed)
    (iv : ∀ i : Fin 16, current.mem.read8 (atByte (original.reg 11#5 + 72#64) i.val) =
      challenge.iv[i].toBitVec)
    (mask : ∀ (i : Nat) (hi : i < challenge.maskedHeader.size),
      current.mem.read8 (atByte ((CopySegment.masked.source original).base) i) =
        challenge.maskedHeader[i].toBitVec) :
    PacketReady (Fragment.send.run out) (original.reg 10#5) (original.reg 11#5) challenge := by
  have memMask := (masked_arguments ivOut).2.2.2.2
  obtain ⟨_, sendScratch, sendTarget, sendMem⟩ := send_arguments out
  have saved26 := (maskRan.saved 26 (by decide)).trans
    ((masked_keeps (by decide) (by decide)).trans ((ivRan.saved 26 (by decide)).trans
      ((iv_keeps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans scratchPointer)))
  have saved9 : out.reg 9#5 = original.reg 11#5 := (maskRan.saved 9 (by decide)).trans
    ((masked_keeps (by decide) (by decide)).trans ((ivRan.saved 9 (by decide)).trans
      ((iv_keeps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans recordPointer)))
  obtain ⟨_, ivFit, _, _, ivInside⟩ := CopySegment.iv.geometry ctx rec apart
  obtain ⟨msrcFit, _, _, _, maskInside⟩ := CopySegment.masked.geometry ctx rec apart
  have hdr := packet_header_valid ctx
  have keepRecord (a : Addr) (hit : (challengeSlot original).Contains a) :
      out.mem.read8 a = current.mem.read8 a := by
    have outside : ¬(scratch original).Contains a := apart a hit
    have h := maskRan.preserved a (seeRecord a hit) (fun h => outside (maskInside a h))
    rw [memMask] at h
    exact h.trans ((ivRan.preserved a (seeRecord a hit) (fun h => outside (ivInside a h))).trans
      (iv_preserves scratchPointer ctx (fun h => outside (hdr.2 a h))))
  have hlen : challenge.maskedHeader.size = 47 := by
    rw [Challenge.maskedHeader, Crypto.Reference.aes128CtrXor_size]
    exact header_size challenge
  have packetBase : original.reg 10#5 + 6776#64 + 24#64 = (CopySegment.iv.target original).base := by
    rw [BitVec.add_assoc]
    rfl
  have maskedBase : (CopySegment.iv.target original).base + 16#64 =
      (CopySegment.masked.target original).base := by
    change original.reg 10#5 + 6800#64 + 16#64 = original.reg 10#5 + 6816#64
    rw [BitVec.add_assoc]
    rfl
  refine ⟨sendScratch.trans saved26, by rw [sendTarget, saved9], udp, ?_, ?_, ?_⟩
  · intro i
    rw [sendMem]
    have endpointRegion := slice_within rec (offset := 32) (bytes := 32)
      (by change _ ≤ 136; decide) (by decide)
    exact (keepRecord _ (endpointRegion.2 _ (region_byte endpointRegion.1 i.isLt))).trans (endpoint i)
  · rw [sendMem]
    have count := (packet_words current).2.2
    rw [scratchPointer] at count
    apply Eq.trans _ count
    apply read64_of_bytes
    intro i
    have countAt : original.reg 10#5 + 6776#64 + 16#64 + BitVec.ofNat 64 i.val =
        (slice (scratch original) 6792 8).base + BitVec.ofNat 64 i.val := by
      rw [BitVec.add_assoc (original.reg 10#5)]
      congr 2
    rw [countAt]
    have countFit := slice_within ctx (offset := 6792) (bytes := 8)
      (by change _ ≤ 65536; decide) (by decide)
    have hit := region_byte countFit.1 i.isLt
    have seen := seeScratch _ (countFit.2 _ hit)
    have apartIV := scratch_spans_apart ctx (x := 6792) (xSize := 8) (y := 6800) (ySize := 16)
      (by change _ ≤ 65536; decide) (by change _ ≤ 65536; decide) (by decide) (by decide)
      (.inl (by decide))
    have apartMask := scratch_spans_apart ctx (x := 6792) (xSize := 8) (y := 6816) (ySize := 47)
      (by change _ ≤ 65536; decide) (by change _ ≤ 65536; decide) (by decide) (by decide)
      (.inl (by decide))
    exact (maskRan.preserved _ seen (apartMask _ hit)).trans
      ((congrArg (fun m : Arm64.Memory => m.read8 _) memMask).trans
        (ivRan.preserved _ seen (apartIV _ hit)))
  · rw [sendMem, packetBase]
    apply packet_payload_of_copies challenge out _
    · intro i
      have hit := region_byte ivFit i.isLt
      have apartMask := scratch_spans_apart ctx (x := 6800) (xSize := 16) (y := 6816) (ySize := 47)
        (by change _ ≤ 65536; decide) (by change _ ≤ 65536; decide) (by decide) (by decide)
        (.inl (by decide))
      have same := maskRan.preserved _ (seeScratch _ (ivInside _ hit)) (apartMask _ hit)
      rw [memMask] at same
      have inputIn := slice_within rec (offset := 72) (bytes := 16)
        (by change _ ≤ 136; decide) (by decide)
      have sourceIn := inputIn.2 _ (region_byte inputIn.1 i.isLt)
      have kept := iv_preserves scratchPointer ctx (a := atByte (original.reg 11#5 + 72#64) i.val)
        (fun h => apart _ sourceIn (hdr.2 _ h))
      exact same.trans ((ivRan.copied i.val i.isLt).trans (kept.trans (iv i)))
    · intro i hi
      rw [maskedBase]
      have small : i < 47 := by rwa [hlen] at hi
      have apartIV := scratch_spans_apart ctx (x := 11120) (xSize := 47) (y := 6800) (ySize := 16)
        (by change _ ≤ 65536; decide) (by change _ ≤ 65536; decide) (by decide) (by decide)
        (.inr (by decide))
      have src := region_byte msrcFit small
      have srcI := (slice_within ctx (offset := 11120) (bytes := 47)
        (by change _ ≤ 65536; decide) (by decide)).2 _ src
      have same := ivRan.preserved _ (seeScratch _ srcI) (apartIV _ src)
      have localKeep := iv_keeps_masked scratchPointer ctx mask i hi
      have copied := maskRan.copied i small
      rw [memMask] at copied
      exact copied.trans (same.trans localKeep)

end Discv5.SendWhoareyou.RISCV64
