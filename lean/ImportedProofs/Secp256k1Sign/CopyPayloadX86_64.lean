import ImportedProofs.Secp256k1Sign.CopyX86_64

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (PayloadPart copySetup copy_setup_effect digestSetup digest_setup_effect)
open Discv5.IDVerify.X86_64 (read8_to_octets)


open X86
open AES128GHASH.RV64 (octets)
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

private theorem separate_windows (base : Val) (start count next length : Nat)
    (disjoint : start + count ≤ next ∨ next + length ≤ start)
    (fit : start + count ≤ 155 ∧ next + length ≤ 155) :
    ∀ i < count, ∀ j < length,
      base + BitVec.ofNat 64 start + BitVec.ofNat 64 i ≠
        base + BitVec.ofNat 64 next + BitVec.ofNat 64 j := by
  intro i hi j hj equal
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at equal
  have sums := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp equal)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at sums
  omega

theorem copied_payload {base : Val} {initial domain challenge ephemeral destination : Cpu} {observed : Val → Prop}
    (ran : CopySequence base initial domain challenge ephemeral destination)
    (live : initial.ms = none)
    (visible : ∀ i < 155, observed (initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i))
    (challengeFrame : ∀ p, observed p → (∀ i < 63, p ≠ initial.regs.get .rsp - 248#64 + 27#64 + BitVec.ofNat 64 i) →
      (∀ i < 8, p ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i) →
      challenge.mem.read p = domain.mem.read p)
    (ephemeralFrame : ∀ p, observed p → (∀ i < 33, p ≠ initial.regs.get .rsp - 248#64 + 90#64 + BitVec.ofNat 64 i) →
      (∀ i < 8, p ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i) →
      ephemeral.mem.read p = challenge.mem.read p)
    (destinationFrame : ∀ p, observed p → (∀ i < 32, p ≠ initial.regs.get .rsp - 248#64 + 123#64 + BitVec.ofNat 64 i) →
      (∀ i < 8, p ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i) →
      destination.mem.read p = ephemeral.mem.read p) :
    let b := initial.regs.get .rsp - 248#64
    octets (byteView destination.mem) b 27 = octets (byteView (execute entry initial).mem)
      (initial.rip - 0x1f8#64) 27 ∧
    octets (byteView destination.mem) (b + 27#64) 63 = octets (byteView domain.mem) (initial.regs.get .rsi) 63 ∧
    octets (byteView destination.mem) (b + 90#64) 33 =
      octets (byteView challenge.mem) (initial.regs.get .rdx) 33 ∧
    octets (byteView destination.mem) (b + 123#64) 32 =
      octets (byteView ephemeral.mem) (initial.regs.get .rcx) 32 := by
  let b := initial.regs.get .rsp - 248#64
  have entered := entry_effect initial live
  obtain ⟨chDst, chSrc, chCount, ephDst, ephSrc, ephCount, dst, src, count, _, _, _⟩ := ran.arguments live
  have domainWrote := ran.domainResult.octets
  rw [entered.payload, entered.domain, entered.count] at domainWrote
  have chWrote := ran.challengeResult.octets
  rw [chDst, chSrc, chCount, (copy_setup_effect .challenge domain ran.domainResult.live).memory] at chWrote
  have ephWrote := ran.ephemeralResult.octets
  rw [ephDst, ephSrc, ephCount, (copy_setup_effect .ephemeral challenge ran.challengeResult.live).memory] at ephWrote
  have dstWrote := ran.destinationResult.octets
  rw [dst, src, count, (copy_setup_effect .destination ephemeral ran.ephemeralResult.live).memory] at dstWrote
  have gap (start len : Nat) (fit : start + len ≤ 155) :
      ∀ i < len, ∀ j < 8, b + BitVec.ofNat 64 start + BitVec.ofNat 64 i ≠ b - 8#64 + BitVec.ofNat 64 j := by
    intro i hi j hj equal
    have address := (BitVec.add_right_inj b).mp (show b + (BitVec.ofNat 64 start + BitVec.ofNat 64 i) =
        b + (-8#64 + BitVec.ofNat 64 j) by simpa only [BitVec.add_assoc, BitVec.sub_eq_add_neg] using equal)
    have top := congrArg BitVec.toNat address
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_neg] at top
    omega
  have kept {left right : Mem} {next length : Nat}
      (frame : ∀ p, observed p → (∀ i < length, p ≠ b + BitVec.ofNat 64 next + BitVec.ofNat 64 i) →
        (∀ i < 8, p ≠ b - 8#64 + BitVec.ofNat 64 i) → left.read p = right.read p)
      (start size : Nat) (apart : start + size ≤ next) (fit : next + length ≤ 155) :
      octets (byteView left) (b + BitVec.ofNat 64 start) size =
        octets (byteView right) (b + BitVec.ofNat 64 start) size := by
    have within : start + size ≤ 155 := by omega
    have inScope (i : Nat) (inside : i < size) : observed (b + BitVec.ofNat 64 start + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact visible (start + i) (by omega)
    exact read8_to_octets (fun i inside => frame _ (inScope i inside)
      (separate_windows b start size next length (.inl apart) ⟨within, fit⟩ i inside) (gap start size within i inside))
  have chKeep := kept (next := 27) (length := 63) challengeFrame 0 27 (by decide) (by decide)
  have ephKeep := kept (next := 90) (length := 33) ephemeralFrame 0 27 (by decide) (by decide)
  have dstKeep := kept (next := 123) (length := 32) destinationFrame 0 27 (by decide) (by decide)
  refine ⟨?_, (kept (next := 123) (length := 32) destinationFrame 27 63 (by decide) (by decide)).trans
      ((kept (next := 90) (length := 33) ephemeralFrame 27 63 (by decide) (by decide)).trans chWrote),
    (kept (next := 123) (length := 32) destinationFrame 90 33 (by decide) (by decide)).trans ephWrote, dstWrote⟩
  simp only [BitVec.add_zero] at chKeep ephKeep dstKeep
  exact dstKeep.trans (ephKeep.trans (chKeep.trans domainWrote))

end Discv5.IDSign.X86_64
