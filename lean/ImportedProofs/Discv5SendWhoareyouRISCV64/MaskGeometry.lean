import ImportedProofs.Discv5SendWhoareyouRISCV64.MaskEntry

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64
open Crypto.AES128CTR.RISCV64
open Crypto.HMACSHA256 (stackRegion)
open Discv5.Baseline (Region)

private def cryptoRegion (r : Region) : Crypto.Baseline.Region := ⟨r.base, r.size⟩

theorem mask_stack_slice {original s : CPU}
    (sp : s.reg 2#5 = original.reg 2#5 - 112#64) :
    wrapperAllocation s = cryptoRegion (slice (privateStack original) 0 1488) ∧
      wrapperFrameRegion s = cryptoRegion (slice (privateStack original) 672 816) := by
  unfold wrapperAllocation wrapperFrameRegion stackRegion cryptoRegion slice privateStack
  rw [sp, BitVec.sub_sub, BitVec.sub_sub]
  constructor
  · rw [show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero]
    rfl
  · have addr : original.reg 2#5 - 928#64 = original.reg 2#5 - 1600#64 + 672#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    exact congrArg (fun a => (⟨a, 816⟩ : Crypto.Baseline.Region)) addr

private theorem align8_add (p : Addr) (k : Nat) (base : p.toNat % 8 = 0)
    (offset : k % 8 = 0) (small : k < 2^64) :
    (p + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, base, offset]

set_option maxHeartbeats 3500000 in
theorem mask_geometry {original s : CPU} {base : Addr} {challenge : Challenge}
    (encoded : MaskEncoding s challenge)
    (sp : s.reg 2#5 = original.reg 2#5 - 112#64)
    (out : s.reg 13#5 = (maskListRegion original).base)
    (input : s.reg 12#5 = (headerListRegion original).base)
    (key : s.reg 10#5 = original.reg 11#5)
    (counter : s.reg 11#5 = original.reg 11#5 + 72#64)
    (offset : s.mem.read64 (s.reg 12#5 + 8#64) = 24#64)
    (stackBound : 1600 ≤ (original.reg 2#5).toNat)
    (stackAligned : (original.reg 2#5).toNat % 16 = 0)
    (scratchAligned : (original.reg 10#5).toNat % 8 = 0)
    (recordAligned : (original.reg 11#5).toNat % 8 = 0)
    (ctx : (scratch original).Valid) (record : (challengeSlot original).Valid)
    (stack : (privateStack original).Valid)
    (stackCtx : (privateStack original).Disjoint (scratch original))
    (stackRecord : (privateStack original).Disjoint (challengeSlot original))
    (recordCtx : (challengeSlot original).Disjoint (scratch original))
    (constValid : (constantRegion base).Valid)
    (stackConst : ∀ a, (privateStack original).Contains a → ¬(constantRegion base).Contains a)
    (constAligned : (constantRegion base).base.toNat % 8 = 2)
    (scratchConst : ∀ a, (scratch original).Contains a → ¬(constantRegion base).Contains a)
    (constRead : ∀ a, (constantRegion base).Contains a → s.mem.canRead a 1 = true)
    (scratchRead : ∀ a, (scratch original).Contains a → s.mem.canRead a 1 = true)
    (scratchWrite : ∀ a, (scratch original).Contains a → s.mem.canWrite a 1 = true)
    (recordRead : ∀ a, (challengeSlot original).Contains a → s.mem.canRead a 1 = true)
    (stackRead : ∀ a, (privateStack original).Contains a → s.mem.canRead a 1 = true)
    (stackWrite : ∀ a, (privateStack original).Contains a → s.mem.canWrite a 1 = true) :
    WrapperCallRegions base s 72 72 := by
  obtain ⟨allocation, localFrame⟩ := mask_stack_slice sp
  have spValue : (s.reg 2#5).toNat = (original.reg 2#5).toNat - 112 := by
    have within : (112#64 : Addr) ≤ original.reg 2#5 :=
      BitVec.le_def.mpr (by change 112 ≤ _; omega)
    rw [sp, BitVec.toNat_sub_of_le within]
    rfl
  have align : (s.reg 2#5).toNat % 16 = 0 := by
    rw [spValue]
    omega
  have below : 1488 ≤ (s.reg 2#5).toNat := by omega
  have available : 816 ≤ (s.reg 2#5).toNat := by omega
  have inputRegion : wrapperInputRegion s 72 = cryptoRegion (headerListRegion original) := by
    unfold wrapperInputRegion cryptoRegion
    rw [input]
    rfl
  have outputRegion : wrapperOutputRegion s 72 = cryptoRegion (maskListRegion original) := by
    unfold wrapperOutputRegion cryptoRegion
    rw [out]
    rfl
  have keyRegion : expandInputRegion s = cryptoRegion (slice (challengeSlot original) 0 16) := by
    unfold expandInputRegion cryptoRegion slice
    rw [key, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have counterRegion : ctrCounterRegion s = cryptoRegion (slice (challengeSlot original) 72 16) := by
    unfold ctrCounterRegion cryptoRegion slice
    rw [counter]
    rfl
  have headerBounds := slice_within ctx (offset := 11016) (bytes := 72)
    (by change _ ≤ 65536; decide) (by decide)
  have maskBounds := slice_within ctx (offset := 11096) (bytes := 72)
    (by change _ ≤ 65536; decide) (by decide)
  have keyBounds := slice_within record (offset := 0) (bytes := 16)
    (by change _ ≤ 136; decide) (by decide)
  have counterBounds := slice_within record (offset := 72) (bytes := 16)
    (by change _ ≤ 136; decide) (by decide)
  have frameBounds := slice_within stack (offset := 672) (bytes := 816)
    (by change _ ≤ 1600; decide) (by decide)
  have allocBounds := slice_within stack (offset := 0) (bytes := 1488)
    (by change _ ≤ 1600; decide) (by decide)
  have headerAl : (s.reg 12#5).toNat % 8 = 0 := by
    rw [input]
    exact align8_add _ 11016 scratchAligned (by decide) (by decide)
  have maskAl : (s.reg 13#5).toNat % 8 = 0 := by
    rw [out]
    exact align8_add _ 11096 scratchAligned (by decide) (by decide)
  have sourceAl : (wrapperSource s).toNat % 8 = 0 := by
    rw [wrapperSource, offset, BitVec.add_comm]
    exact align8_add _ 24 headerAl (by decide) (by decide)
  have contains {r : Region} {a : Addr} :
      (cryptoRegion r).Contains a → r.Contains a := fun h => h
  have allocationInside (a : Addr) (h : (wrapperAllocation s).Contains a) :
      (privateStack original).Contains a :=
    allocBounds.2 a (contains (allocation ▸ h))
  have frameInside (a : Addr) (h : (wrapperFrameRegion s).Contains a) :
      (privateStack original).Contains a :=
    frameBounds.2 a (contains (localFrame ▸ h))
  have inputInside (a : Addr) (h : (wrapperInputRegion s 72).Contains a) :
      (scratch original).Contains a :=
    headerBounds.2 a (contains (inputRegion ▸ h))
  have outputInside (a : Addr) (h : (wrapperOutputRegion s 72).Contains a) :
      (scratch original).Contains a :=
    maskBounds.2 a (contains (outputRegion ▸ h))
  have keyInside (a : Addr) (h : (expandInputRegion s).Contains a) :
      (challengeSlot original).Contains a :=
    keyBounds.2 a (contains (keyRegion ▸ h))
  have counterInside (a : Addr) (h : (ctrCounterRegion s).Contains a) :
      (challengeSlot original).Contains a :=
    counterBounds.2 a (contains (counterRegion ▸ h))
  have sep := (scratch_loans original ctx).2.2.2.1
  refine ⟨⟨?_, ?_, by decide, by decide, headerAl, maskAl, align, available,
    ?_, ?_, fun a h => scratchRead a (inputInside a h),
    fun a h => scratchRead a (outputInside a h),
    fun a h => stackRead a (frameInside a h), fun a h => stackWrite a (frameInside a h)⟩,
    ⟨below, align, fun a h => stackRead a (allocationInside a h),
      fun a h => stackWrite a (allocationInside a h), ?_, by rw [key]; exact recordAligned,
      fun a h => recordRead a (keyInside a h), constValid, constAligned, constRead⟩,
    ⟨?_, fun a h => recordRead a (counterInside a h), sourceAl, ?_⟩, ?_,
    fun a h => scratchWrite a (outputInside a h),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inputRegion]; exact headerBounds.1
  · rw [outputRegion]; exact maskBounds.1
  · exact fun a h => stackCtx a (frameInside a h.1) (inputInside a h.2)
  · exact fun a h => stackCtx a (frameInside a h.1) (outputInside a h.2)
  · rw [keyRegion]; exact keyBounds.1
  · rw [counterRegion]; exact counterBounds.1
  · rw [offset, encoded.count]; decide
  · rw [encoded.capacity]; decide
  · exact fun a h => stackCtx a (allocationInside a h.1) (inputInside a h.2)
  · exact fun a h => stackCtx a (allocationInside a h.1) (outputInside a h.2)
  · exact fun a h => stackRecord a (allocationInside a h.1) (keyInside a h.2)
  · exact fun a h => stackRecord a (allocationInside a h.1) (counterInside a h.2)
  · exact fun a h => stackConst a (allocationInside a h.1) h.2
  · exact fun a h => scratchConst a (outputInside a h.1) h.2
  · rw [inputRegion, outputRegion]
    exact fun a h => sep a (contains h.1) (contains h.2)
  · exact fun a h => recordCtx a (counterInside a h.1) (outputInside a h.2)

theorem mask_frame_limits {s : CPU} {base : Addr} {a : Addr}
    (regions : WrapperCallRegions base s 72 72)
    (outsideStack : ¬(wrapperAllocation s).Contains a)
    (outsideResult : ¬(wrapperOutputRegion s 72).Contains a) :
    OutsideWrapperIO s a ∧
      104 ≤ (a - Crypto.Poly1305.RISCV64.savedBase s).toNat ∧
      47 ≤ (a - wrapperTarget s).toNat := by
  let R := wrapperOutputRegion s 72
  have validStack := Crypto.HMACSHA256.stackRegion_valid (s.reg 2#5) 1488 regions.expand.available
  have table := allocation_outside_slice s validStack a outsideStack 672 704 (by decide)
  rw [wrapper_table_base] at table
  have outside (off size : Nat) (fit : off + size ≤ 72) :
      size ≤ (a - (Crypto.HMACSHA256.regionSlice R off size).base).toNat := by
    apply Crypto.ARM64.Imported.caller_outside_delta
      (Crypto.HMACSHA256.regionSlice R off size)
    · exact Crypto.HMACSHA256.regionSlice_valid R off size regions.entry.outputValid fit
    · exact fun h => outsideResult
        (Crypto.HMACSHA256.regionSlice_inside R off size regions.entry.outputValid fit a h)
  exact ⟨⟨table, wrapper_work_limit s validStack a outsideStack, outside 8 16 (by decide)⟩,
    wrapper_saved_limit s validStack a outsideStack, outside 24 47 (by decide)⟩

theorem mask_keeps_challenge {original maskedIn maskedOut : CPU}
    {challenge : Challenge} {observed : Addr → Prop}
    (sp : maskedIn.reg 2#5 = original.reg 2#5 - 112#64)
    (dst : maskedIn.reg 13#5 = (maskListRegion original).base)
    (stack : (privateStack original).Valid) (ctx : (scratch original).Valid)
    (record : (challengeSlot original).Valid)
    (apart : (challengeSlot original).Disjoint (privateStack original))
    (recordCtx : (challengeSlot original).Disjoint (scratch original))
    (seen : ∀ a, (challengeSlot original).Contains a → observed a)
    (kept : ∀ a, observed a → ¬(wrapperAllocation maskedIn).Contains a →
      ¬(wrapperOutputRegion maskedIn 72).Contains a →
      maskedOut.mem.read8 a = maskedIn.mem.read8 a)
    (endpoint : ∀ i : Fin 32, maskedIn.mem.read8 (Crypto.ChaCha20.atByte
        (original.reg 11#5 + 32#64) i.val) =
      Discv5.SendPacket.endpointBytes challenge.destination challenge.padding i)
    (iv : ∀ i : Fin 16, maskedIn.mem.read8 (Crypto.ChaCha20.atByte
        (original.reg 11#5 + 72#64) i.val) = challenge.iv[i].toBitVec) :
    (∀ i : Fin 32, maskedOut.mem.read8 (Crypto.ChaCha20.atByte
      (original.reg 11#5 + 32#64) i.val) =
        Discv5.SendPacket.endpointBytes challenge.destination challenge.padding i) ∧
    (∀ i : Fin 16, maskedOut.mem.read8 (Crypto.ChaCha20.atByte
      (original.reg 11#5 + 72#64) i.val) = challenge.iv[i].toBitVec) := by
  have stackSpace := slice_within stack (offset := 0) (bytes := 1488)
    (by change _ ≤ 1600; decide) (by decide)
  have maskSpace := slice_within ctx (offset := 11096) (bytes := 72)
    (by change _ ≤ 65536; decide) (by decide)
  have alloc := (mask_stack_slice sp).1
  have out : wrapperOutputRegion maskedIn 72 = cryptoRegion (maskListRegion original) := by
    unfold wrapperOutputRegion cryptoRegion
    rw [dst]
    rfl
  have same (a : Addr) (inside : (challengeSlot original).Contains a) :
      maskedOut.mem.read8 a = maskedIn.mem.read8 a := by
    apply kept a (seen a inside)
    · intro hit
      rw [alloc] at hit
      exact apart a inside (stackSpace.2 a hit)
    · intro hit
      rw [out] at hit
      exact recordCtx a inside (maskSpace.2 a hit)
  have ep := slice_within record (offset := 32) (bytes := 32) (by change _ ≤ 136; decide) (by decide)
  have counter := slice_within record (offset := 72) (bytes := 16)
    (by change _ ≤ 136; decide) (by decide)
  exact ⟨fun i => (same _ (ep.2 _ (region_byte ep.1 i.isLt))).trans (endpoint i),
    fun i => (same _ (counter.2 _ (region_byte counter.1 i.isLt))).trans (iv i)⟩

end Discv5.SendWhoareyou.RISCV64
