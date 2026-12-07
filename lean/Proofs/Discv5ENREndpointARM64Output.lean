import Proofs.Discv5ENREndpointARM64Run

namespace Discv5.ENREndpoint.ARM64

open Arm64
open Discv5.Zero.ARM64 (Within)
open Discv5.Copy.ARM64 (readBytes read_written writeBytes_outside)
open Discv5.Bucket.ARM64 (read64_write64 write64_bytes wordBytes)

set_option linter.unusedSimpArgs false

private theorem lane_disjoint (p : Addr) (rd wr rlen wlen : Nat)
    (rfits : rd + rlen ≤ 32) (wfits : wr + wlen ≤ 32)
    (disjoint : rd + rlen ≤ wr ∨ wr + wlen ≤ rd) :
    ∀ k < rlen, ¬Within (p + BitVec.ofNat 64 wr) wlen
      (p + BitVec.ofNat 64 rd + BitVec.ofNat 64 k) := by
  intro k kr ⟨j, jw, overlap⟩
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at overlap
  have eq := congrArg BitVec.toNat (BitVec.add_right_inj p |>.mp overlap)
  have one : rd + k < 2^64 := by omega
  have two : wr + j < 2^64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt two] at eq
  omega

def word (m : Memory) (p : Addr) (off : Nat) : Addr := m.read64 (p + BitVec.ofNat 64 off)
def put64 (m : Memory) (p : Addr) (off : Nat) (v : Addr) : Memory := m.write64 (p + BitVec.ofNat 64 off) v
def put32 (m : Memory) (p : Addr) (off : Nat) (v : BitVec 32) : Memory := m.write32 (p + BitVec.ofNat 64 off) v

theorem word_own (m : Memory) (p : Addr) (off : Nat) (v : Addr) : word (put64 m p off v) p off = v :=
  read64_write64 _ _ _

theorem word_other (m : Memory) (p : Addr) (rd wr : Nat) (v : Addr)
    (rfit : rd + 8 ≤ 32) (wfit : wr + 8 ≤ 32) (apart : rd + 8 ≤ wr ∨ wr + 8 ≤ rd) :
    word (put64 m p wr v) p rd = word m p rd := by
  unfold word put64
  rw [write64_bytes]
  apply read64_same
  intro i fit
  exact writeBytes_outside _ _ _ _ (lane_disjoint p rd wr 8 8 rfit wfit apart i fit)

theorem word_other32 (m : Memory) (p : Addr) (rd wr : Nat) (v : BitVec 32)
    (rfit : rd + 8 ≤ 32) (wfit : wr + 4 ≤ 32) (apart : rd + 8 ≤ wr ∨ wr + 4 ≤ rd) :
    word (put32 m p wr v) p rd = word m p rd := by
  unfold word put32
  rw [write32_bytes]
  apply read64_same
  intro i fit
  exact writeBytes_outside _ _ _ _ (lane_disjoint p rd wr 8 4 rfit wfit apart i fit)

private def packed32 (bytes : List (BitVec 8)) : BitVec 32 :=
  bytes[3]! ++ bytes[2]! ++ bytes[1]! ++ bytes[0]!

private theorem read32_own (m : Memory) (p : Addr) (v : BitVec 32) :
    (m.write32 p v).read32 p = v := by
  have bytes (n : Memory) : n.read32 p = packed32 (readBytes n p 4) := by
    simp only [Memory.read32, packed32, readBytes, BitVec.add_zero]
    repeat rw [BitVec.add_assoc]
    rfl
  rw [write32_bytes, bytes]
  change packed32 (readBytes (m.writeBytes p (word32Bytes v)) p (word32Bytes v).length) = v
  rw [read_written m p (word32Bytes v) (by change 4 ≤ 2^64; decide)]
  change v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

private theorem split_word (m : Memory) (p : Addr) :
    m.read64 p = m.read32 (p + 4#64) ++ m.read32 p := by
  apply BitVec.eq_of_getLsbD_eq
  intro k fits
  simp only [Memory.read64, Memory.read32, BitVec.getLsbD_append, BitVec.add_assoc]
  repeat' first | rfl | omega | split
  all_goals congr 2 <;> omega

private theorem get_upper {a b : BitVec 32} (whole : a ++ b = 0#64) : a = 0#32 := by
  have h := congrArg (fun v : BitVec 64 => v.extractLsb' 32 32) whole
  change (a ++ b).extractLsb' 32 32 = (0#64).extractLsb' 32 32 at h
  rw [BitVec.extractLsb'_append_eq_left] at h
  exact h

theorem word_low (m : Memory) (p : Addr) (off : Nat) (v : BitVec 32)
    (prior : word m p off = 0#64) :
    word (put32 m p off v) p off = v.zeroExtend 64 := by
  let a := p + BitVec.ofNat 64 off
  have highZero : m.read32 (a + 4#64) = 0#32 :=
    get_upper ((split_word m a).symm.trans prior)
  have highUnchanged : (m.write32 a v).read32 (a + 4#64) = m.read32 (a + 4#64) := by
    rw [write32_bytes]
    apply read32_same
    intro i fits
    apply writeBytes_outside
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (lane_disjoint a 4 0 4 4 (by decide) (by decide) (.inr (by decide)) i fits)
  change (m.write32 a v).read64 a = _
  rw [split_word, highUnchanged, highZero, read32_own]
  apply BitVec.eq_of_getLsbD_eq
  intro k fits
  simp only [BitVec.getLsbD_append, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases low : k < 32
  · simp [low, fits]
  · simp [low, fits, BitVec.getLsbD_of_ge v k (Nat.le_of_not_gt low)]

private theorem clear_chain (m : Memory) (p : Addr) : clear m p =
    put64 (put64 (put64 (put64 m p 0 0) p 8 0) p 16 0) p 24 0 := by
  unfold clear put64
  change _ = (((m.write64 (p + 0#64) 0).write64 (p + 8#64) 0).write64 (p + 16#64) 0).write64 (p + 24#64) 0
  rw [BitVec.add_zero]

private theorem clear_port (m : Memory) (p : Addr) : word (clear m p) p 0 = 0#64 := by
  rw [clear_chain, word_other _ p 0 24 _ (by decide) (by decide) (by decide),
    word_other _ p 0 16 _ (by decide) (by decide) (by decide),
    word_other _ p 0 8 _ (by decide) (by decide) (by decide), word_own] <;> rfl

private theorem clear_family (m : Memory) (p : Addr) : word (clear m p) p 8 = 0#64 := by
  rw [clear_chain, word_other _ p 8 24 _ (by decide) (by decide) (by decide),
    word_other _ p 8 16 _ (by decide) (by decide) (by decide), word_own] <;> rfl

private theorem clear_lo (m : Memory) (p : Addr) : word (clear m p) p 16 = 0#64 := by
  rw [clear_chain, word_other _ p 16 24 _ (by decide) (by decide) (by decide), word_own] <;> rfl

private theorem clear_hi (m : Memory) (p : Addr) : word (clear m p) p 24 = 0#64 := by
  rw [clear_chain, word_own] <;> rfl

private theorem read_words (m : Memory) (p : Addr) :
    readEndpoint m p = ⟨word m p 0, word m p 8, word m p 16, word m p 24⟩ := by
  unfold readEndpoint word
  change _ = (⟨m.read64 (p + 0#64), m.read64 (p + 8#64), m.read64 (p + 16#64), m.read64 (p + 24#64)⟩ : Endpoint)
  rw [BitVec.add_zero]

private theorem decode_cleared (m : Memory) (p : Addr) :
    readEndpoint (clear m p) p = Endpoint.empty := by
  rw [read_words, clear_port, clear_family, clear_lo, clear_hi]
  rfl

private theorem ipv4_chain (m : Memory) (p : Addr) (r : RecordFields) :
    ipv4Write m p r = put32 (put64 (put64 m p 0 r.port4) p 8 4) p 16 r.ip4 := by
  unfold ipv4Write put32 put64
  change _ = ((m.write64 (p + 0#64) r.port4).write64 (p + 8#64) 4).write32 (p + 16#64) r.ip4
  rw [BitVec.add_zero]

private theorem ipv6_chain (m : Memory) (p : Addr) (r : RecordFields) :
    ipv6Write m p r =
      put64 (put64 (put64 (put64 m p 0 (selectedPort6 r)) p 8 6) p 16 r.ip6Low) p 24 r.ip6High := by
  unfold ipv6Write put64
  change _ = (((m.write64 (p + 0#64) (selectedPort6 r)).write64 (p + 8#64) 6).write64
    (p + 16#64) r.ip6Low).write64 (p + 24#64) r.ip6High
  rw [BitVec.add_zero]

private theorem decode_ipv4 (m : Memory) (p : Addr) (r : RecordFields) :
    readEndpoint (ipv4Write (clear m p) p r) p = ⟨r.port4, 4, r.ip4.zeroExtend 64, 0⟩ := by
  rw [read_words, ipv4_chain]
  congr 1
  · rw [word_other32 _ p 0 16 _ (by decide) (by decide) (by decide),
      word_other _ p 0 8 _ (by decide) (by decide) (by decide), word_own]
  · rw [word_other32 _ p 8 16 _ (by decide) (by decide) (by decide), word_own]
  · apply word_low _ _ _ _
    rw [word_other _ p 16 8 _ (by decide) (by decide) (by decide),
      word_other _ p 16 0 _ (by decide) (by decide) (by decide), clear_lo]
  · rw [word_other32 _ p 24 16 _ (by decide) (by decide) (by decide),
      word_other _ p 24 8 _ (by decide) (by decide) (by decide),
      word_other _ p 24 0 _ (by decide) (by decide) (by decide), clear_hi] <;> rfl

private theorem decode_ipv6 (m : Memory) (p : Addr) (r : RecordFields) :
    readEndpoint (ipv6Write m p r) p = ⟨(selectedPort6 r), 6, r.ip6Low, r.ip6High⟩ := by
  rw [read_words, ipv6_chain]
  congr 1
  · rw [word_other _ p 0 24 _ (by decide) (by decide) (by decide),
      word_other _ p 0 16 _ (by decide) (by decide) (by decide),
      word_other _ p 0 8 _ (by decide) (by decide) (by decide), word_own]
  · rw [word_other _ p 8 24 _ (by decide) (by decide) (by decide),
      word_other _ p 8 16 _ (by decide) (by decide) (by decide), word_own]
  · rw [word_other _ p 16 24 _ (by decide) (by decide) (by decide), word_own]
  · exact word_own _ _ _ _

theorem rendered_reference (s : State) :
    readEndpoint (rendered s) (destination s) = (reference (fields s.mem (source s))).2 := by
  unfold rendered reference
  dsimp only
  split
  · exact decode_ipv4 _ _ _
  · split
    · exact decode_ipv6 _ _ _
    · exact decode_cleared _ _

end Discv5.ENREndpoint.ARM64
