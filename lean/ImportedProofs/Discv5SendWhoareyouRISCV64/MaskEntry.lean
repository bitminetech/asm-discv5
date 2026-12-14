import ImportedProofs.Discv5SendWhoareyouRISCV64.CopyBridge
import ImportedProofs.Discv5SendWhoareyouRISCV64.MaskStage

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (maskingKey)

open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (writesAddress)
open Crypto.ARM64.Imported (read8_of_cell)

theorem region_double {a : Addr} {r : Region} (fit : r.Valid)
    (offset : Nat) (inRange : offset + 8 ≤ r.size)
    (written : writesAddress a (.write (r.base + BitVec.ofNat 64 offset) .double)) :
    r.Contains a := by
  obtain ⟨i, count, rfl⟩ := written
  change i < 8 at count
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change r.base.toNat + r.size ≤ 2^64 at fit
  change r.base.toNat ≤ (r.base + BitVec.ofNat 64 (offset + i)).toNat ∧
    (r.base + BitVec.ofNat 64 (offset + i)).toNat < r.base.toNat + r.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show offset + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + (offset + i) < 2^64 by omega)]
  exact ⟨by omega, by omega⟩

def callerFrame (s : CPU) : Region := ⟨s.reg 2#5 - 112#64, 112⟩

theorem callerFrame_slice (s : CPU) :
    callerFrame s = slice (privateStack s) 1488 112 := by
  have address : s.reg 2#5 - 112#64 = s.reg 2#5 - 1600#64 + 1488#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact congrArg (fun a => (⟨a, 112⟩ : Region)) address

theorem callerFrame_inside {s : CPU} (valid : (privateStack s).Valid) :
    (callerFrame s).Valid ∧ ∀ a, (callerFrame s).Contains a → (privateStack s).Contains a := by
  rw [callerFrame_slice]
  exact slice_within valid (by change _ ≤ 1600; decide) (by decide)

set_option maxHeartbeats 1500000 in
theorem header_preserves {s : CPU} {a : Addr}
    (ctx : (scratch s).Valid) (stack : (callerFrame s).Valid)
    (outsideScratch : ¬(scratch s).Contains a) (outsideStack : ¬(callerFrame s).Contains a) :
    (Fragment.header.run s).mem.read8 a = s.mem.read8 a := by
  apply read8_of_cell
  apply Fragment.frame
  intro access member
  rw [header_data] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun hit => outsideStack (region_double stack 0 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 8 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 16 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 24 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 32 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 40 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 48 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 56 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 64 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 72 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 80 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 88 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideStack (region_double stack 96 (by change _ ≤ 112; decide) hit)
  · exact fun hit => outsideScratch (region_double ctx 11032 (by change _ ≤ 65536; decide) hit)
  · exact fun hit => outsideScratch (region_double ctx 11016 (by change _ ≤ 65536; decide) hit)
  · exact fun hit => outsideScratch (region_double ctx 11024 (by change _ ≤ 65536; decide) hit)
  · exact fun hit => outsideScratch (region_double ctx 11112 (by change _ ≤ 65536; decide) hit)
  · exact fun hit => outsideScratch (region_double ctx 11096 (by change _ ≤ 65536; decide) hit)
  · exact fun hit => outsideScratch (region_double ctx 11104 (by change _ ≤ 65536; decide) hit)

structure HeaderReady (original current : CPU) (challenge : Challenge) : Prop where
  record : current.reg 9#5 = original.reg 11#5
  work : current.reg 18#5 = (headerListRegion original).base
  destination : current.reg 19#5 = (maskListRegion original).base
  count : current.mem.read64 ((headerListRegion original).base + 16#64) = 47#64
  capacity : current.mem.read64 ((headerListRegion original).base + 80#64) = 72#64
  offset : current.mem.read64 ((headerListRegion original).base + 8#64) = 24#64
  key : ∀ i : Fin 16, current.mem.read8 (atByte (original.reg 11#5) i.val) =
    (maskingKey challenge.peer)[i].toBitVec
  iv : ∀ i : Fin 16, current.mem.read8 (atByte (original.reg 11#5 + 72#64) i.val) =
    challenge.iv[i].toBitVec
  input : ∀ (i : Nat) (hi : i < (maskInput challenge).size),
    current.mem.read8 (atByte ((headerListRegion original).base + 24#64) i) =
    (maskInput challenge)[i].toBitVec
  endpoint : ∀ i : Fin 32, current.mem.read8 (atByte (original.reg 11#5 + 32#64) i.val) =
    Discv5.SendPacket.endpointBytes challenge.destination challenge.padding i
  udp : challenge.destination.wellFormed


set_option maxHeartbeats 2500000 in
theorem header_ready {original result : CPU} {challenge : Challenge}
    (record : ChallengeLoan original challenge)
    (ctx : (scratch original).Valid) (stack : (callerFrame original).Valid)
    (recordOutsideScratch : (challengeSlot original).Disjoint (scratch original))
    (recordOutsideStack : (challengeSlot original).Disjoint (callerFrame original))
    (kept : ∀ r ∈ ([9, 18, 19] : List Reg),
      result.reg r = (Fragment.header.run original).reg r)
    (copied : ∀ i < 47, result.mem.read8
        ((CopySegment.header.target original).base + BitVec.ofNat 64 i) =
      (Fragment.header.run original).mem.read8
        ((CopySegment.header.source original).base + BitVec.ofNat 64 i))
    (frame : ∀ a, ((scratch original).Contains a ∨ (challengeSlot original).Contains a) →
      ¬(CopySegment.header.target original).Contains a →
      result.mem.read8 a = (Fragment.header.run original).mem.read8 a) :
    HeaderReady original result challenge := by
  obtain ⟨_, _, _, peer, work, dst, _, _, _⟩ := header_arguments original
  obtain ⟨_, offset, count, capacity, _, _⟩ := header_words original
  have ⟨_, _, _, _, targetIn⟩ := CopySegment.header.geometry ctx record.region recordOutsideScratch
  have preserved (a : Addr) (inside : (challengeSlot original).Contains a) :
      (Fragment.header.run original).mem.read8 a = original.mem.read8 a :=
    header_preserves ctx stack (recordOutsideScratch a inside) (recordOutsideStack a inside)
  have unchanged (a : Addr) (inside : (challengeSlot original).Contains a) :
      result.mem.read8 a = original.mem.read8 a :=
    (frame a (.inr inside) (fun hit => recordOutsideScratch a inside (targetIn a hit))).trans
      (preserved a inside)
  have recordByte (off size : Nat) (within : off + size ≤ (challengeSlot original).size)
      (nonnull : 0 < size) (i : Nat) (hi : i < size) :
      (challengeSlot original).Contains ((challengeSlot original).base +
        BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    have span := slice_within record.region within nonnull
    exact span.2 _ (region_byte span.1 hi)
  have word (off : Nat) (outside : off + 8 ≤ 24 ∨ 71 ≤ off)
      (within : 11016 + (off + 8) ≤ (scratch original).size) :
      result.mem.read64 ((headerListRegion original).base + BitVec.ofNat 64 off) =
        (Fragment.header.run original).mem.read64 ((headerListRegion original).base +
          BitVec.ofNat 64 off) := by
    apply Discv5.Reseed.RISCV64.read64_of_bytes
    intro i
    have ip := i.isLt
    have byteFit : 11016 + (off + i.val) + 1 ≤ (scratch original).size := by omega
    have span := slice_within ctx byteFit (by decide : 0 < 1)
    have inCtx : (scratch original).Contains
        ((headerListRegion original).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) := by
      change (scratch original).Contains
        ((scratch original).base + BitVec.ofNat 64 11016 + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val)
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact span.2 _ (by
        have h := region_byte span.1 (i := 0) (by decide : 0 < 1)
        change (slice (scratch original) (11016 + (off + i.val)) 1).Contains
          ((slice (scratch original) (11016 + (off + i.val)) 1).base + 0#64) at h
        rw [BitVec.add_zero] at h
        exact h)
    apply frame _ (.inl inCtx)
    change ¬(slice (scratch original) 11040 47).Contains
      ((scratch original).base + BitVec.ofNat 64 11016 + BitVec.ofNat 64 off +
        BitVec.ofNat 64 i.val)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    intro hit
    have targetBase := slice_base ctx (offset := 11040) (bytes := 47)
      (by change _ ≤ 65536; decide) (by decide)
    have byteBase := slice_base ctx (offset := 11016 + (off + i.val)) (bytes := 1)
      (by omega) (by decide)
    change (slice (scratch original) 11040 47).base.toNat ≤
      (slice (scratch original) (11016 + (off + i.val)) 1).base.toNat ∧
      (slice (scratch original) (11016 + (off + i.val)) 1).base.toNat <
        (slice (scratch original) 11040 47).base.toNat + 47 at hit
    rw [targetBase, byteBase] at hit
    omega
  refine ⟨(kept 9 (by decide)).trans peer, (kept 18 (by decide)).trans work,
    (kept 19 (by decide)).trans ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, record.target⟩
  · change (Fragment.header.run original).reg 19#5 = (maskListRegion original).base
    rw [dst, BitVec.add_assoc]
    rfl
  · exact (word 16 (by decide) (by change _ ≤ 65536; decide)).trans count
  · exact (word 80 (by decide) (by change _ ≤ 65536; decide)).trans capacity
  · exact (word 8 (by decide) (by change _ ≤ 65536; decide)).trans offset
  · intro i
    have inside := recordByte 0 16 (by change _ ≤ 136; decide) (by decide) i.val i.isLt
    have address : (challengeSlot original).base + BitVec.ofNat 64 0 = original.reg 11#5 := by
      change original.reg 11#5 + 0#64 = _
      rw [BitVec.add_zero]
    rw [address] at inside
    exact (unchanged _ inside).trans (record.key i)
  · intro i
    exact (unchanged _ (recordByte 72 16 (by change _ ≤ 136; decide) (by decide) i.val i.isLt)).trans
      (record.iv i)
  · intro i hi
    have size : challenge.headerBytes.toArray.size = 47 := by
      rw [List.size_toArray, header_size]
    have within : i < 47 := by simpa only [maskInput, ByteArray.size, size] using hi
    have header : (headerListRegion original).base + 24#64 =
        (CopySegment.header.target original).base := by
      change original.reg 10#5 + 11016#64 + 24#64 = original.reg 10#5 + 11040#64
      rw [BitVec.add_assoc]
      rfl
    change result.mem.read8 ((headerListRegion original).base + 24#64 + BitVec.ofNat 64 i) = _
    rw [header, copied i within]
    have inside := recordByte 88 47 (by change _ ≤ 136; decide) (by decide) i within
    exact (preserved _ inside).trans (record.header i (by rwa [size]))
  · intro i
    exact (unchanged _ (recordByte 32 32 (by change _ ≤ 136; decide) (by decide) i.val i.isLt)).trans
      (record.endpoint i)

theorem HeaderReady.encoding {original current : CPU} {challenge : Challenge}
    (h : HeaderReady original current challenge) :
    MaskEncoding (Fragment.mask.run current) challenge := by
  obtain ⟨_, key, iv, source, target, mem⟩ := mask_arguments current
  have targetEq : (maskListRegion original).base = (headerListRegion original).base + 80#64 := by
    change original.reg 10#5 + 11096#64 = original.reg 10#5 + 11016#64 + 80#64
    rw [BitVec.add_assoc]
    rfl
  exact mask_encoding_of_buffers (key.trans h.record) (by rw [iv, h.record])
    (source.trans h.work) (target.trans (h.destination.trans targetEq))
    (by rw [mem]; exact h.count) (by rw [mem]; exact h.capacity) (by rw [mem]; exact h.offset)
    (fun i => by rw [mem]; exact h.key i) (fun i => by rw [mem]; exact h.iv i)
    (fun i hi => by rw [mem]; exact h.input i hi)

theorem Callee.non_link_reg (call : Callee) (binary : Binary) (base : Addr) (s : CPU)
    (r : Reg) (other : r ≠ 1#5) :
    (call.enter binary base s).reg r = s.reg r := by
  change (s.put 1#5 (call.resume base)).reg r = s.reg r
  rw [reg_put]
  by_cases zero : r = 0
  · subst r
    exact (if_pos rfl).trans (reg_zero s).symm
  · rw [if_neg zero, if_neg other]

theorem Callee.mask_encoding (binary : Binary) (base : Addr) {s : CPU} {challenge : Challenge}
    (h : MaskEncoding s challenge) : MaskEncoding (Callee.ctr.enter binary base s) challenge := by
  have unchanged : (Callee.ctr.enter binary base s).mem = s.mem := rfl
  have same (r : Reg) (ne : r ≠ 1#5) := Callee.ctr.non_link_reg binary base s r ne
  obtain ⟨count, capacity, key, counter, input⟩ := h
  constructor
  · unfold Crypto.AES128CTR.RISCV64.wrapperInputCount
    rw [unchanged, same 12#5 (by decide)]
    exact count
  · unfold Crypto.AES128CTR.RISCV64.wrapperOutputCapacity
    rw [unchanged, same 13#5 (by decide)]
    exact capacity
  · intro i
    rw [unchanged, same 10#5 (by decide)]
    exact key i
  · intro i
    rw [unchanged, same 11#5 (by decide)]
    exact counter i
  · intro i hi
    unfold Crypto.AES128CTR.RISCV64.wrapperSource
    rw [unchanged, same 12#5 (by decide)]
    exact input i hi

end Discv5.SendWhoareyou.RISCV64
