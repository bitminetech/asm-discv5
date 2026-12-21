import ImportedProofs.Discv5ReseedARM64.Payload
import ImportedProofs.Discv5ARM64SHA256Call

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Discv5.ARM64.SHA256 (modelAuthority)

/-- Reseed touches only the key at bytes 112 through 143. This extent also
    covers calls on the staged prefix in Init. -/
def stateRegion (s : State) : Region := ⟨s.readReg64 .x0, 144⟩
def keyRegion (s : State) : Region := ⟨keyAddress s, 32⟩
def entropyRegion (s : State) : Region := ⟨entropyAddress s, 32⟩
def stackRegion (s : State) : Region := ⟨s.sp - 608#64, 608⟩
def saveRegion (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def scratchRegion (s : State) : Region := ⟨privateSP s, 88⟩
def reseedImage (base : Word) : Region := ⟨base, 136⟩

structure Entry (base target : Word) (branch : BitVec 32) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  spAligned : s.sp.toNat % 16 = 0
  stackReserve : 608 ≤ s.sp.toNat
  stateAligned : (s.readReg64 .x0).toNat % 8 = 0
  stateValid : (stateRegion s).Valid
  entropyValid : (entropyRegion s).Valid
  ownCodeValid : (reseedImage base).Valid
  childCodeValid : (callerImage target).Valid
  stateEntropy : (stateRegion s).Disjoint (entropyRegion s)
  stackState : (stackRegion s).Disjoint (stateRegion s)
  stackEntropy : (stackRegion s).Disjoint (entropyRegion s)
  stackCode : (stackRegion s).Disjoint (reseedImage base)
  stackChild : (stackRegion s).Disjoint (callerImage target)
  stateCode : (stateRegion s).Disjoint (reseedImage base)
  stateChild : (stateRegion s).Disjoint (callerImage target)
  codeChild : (reseedImage base).Disjoint (callerImage target)
  keyRead : ∀ addr, (keyRegion s).Contains addr → s.mem.canRead addr 1 = true
  keyWrite : ∀ addr, (keyRegion s).Contains addr → s.mem.canWrite addr 1 = true
  entropyRead : ∀ addr, (entropyRegion s).Contains addr → s.mem.canRead addr 1 = true
  stackRead : ∀ addr, (stackRegion s).Contains addr → s.mem.canRead addr 1 = true
  stackWrite : ∀ addr, (stackRegion s).Contains addr → s.mem.canWrite addr 1 = true
  code : (wrapper base branch).CodeLoaded s.mem
  child : (program target).CodeLoaded s.mem
  relocated : CallRelocation base target branch

theorem stack_address (s : State) (n : Nat) (small : n ≤ s.sp.toNat) :
    (s.sp - BitVec.ofNat 64 n).toNat = s.sp.toNat - n := by
  have h := s.sp.isLt
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  · change (BitVec.ofNat 64 n).toNat ≤ s.sp.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    exact small

theorem key_region_valid {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) : (keyRegion s).Valid := by
  have valid := entry.stateValid
  change (s.readReg64 .x0).toNat + 144 ≤ 2 ^ 64 at valid
  change (s.readReg64 .x0 + 112#64).toNat + 32 ≤ 2 ^ 64
  rw [BitVec.toNat_add]
  change ((s.readReg64 .x0).toNat + 112) % (2 ^ 64) + 32 ≤ 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem key_inside_state {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (addr : Word) (inside : (keyRegion s).Contains addr) :
    (stateRegion s).Contains addr := by
  have valid := entry.stateValid
  change (s.readReg64 .x0).toNat + 144 ≤ 2 ^ 64 at valid
  change (s.readReg64 .x0 + 112#64).toNat ≤ addr.toNat ∧ addr.toNat < (s.readReg64 .x0 + 112#64).toNat + 32 at inside
  rw [BitVec.toNat_add] at inside
  change ((s.readReg64 .x0).toNat + 112) % (2 ^ 64) ≤ addr.toNat ∧
    addr.toNat < ((s.readReg64 .x0).toNat + 112) % (2 ^ 64) + 32 at inside
  rw [Nat.mod_eq_of_lt (by omega)] at inside
  change (s.readReg64 .x0).toNat ≤ addr.toNat ∧ addr.toNat < (s.readReg64 .x0).toNat + 144
  omega

theorem stack_valid {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) : (stackRegion s).Valid := by
  have h := s.sp.isLt
  have reserve := entry.stackReserve
  change (s.sp - 608#64).toNat + 608 ≤ 2 ^ 64
  rw [stack_address s 608 reserve]
  omega

theorem local_stack_in {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (n len : Nat) (start : n ≤ 608) (fit : len ≤ n)
    (addr : Word) (inside : (Region.mk (s.sp - BitVec.ofNat 64 n) len).Contains addr) :
    (stackRegion s).Contains addr := by
  have reserve := entry.stackReserve
  have smallN : n ≤ s.sp.toNat := by omega
  change (s.sp - BitVec.ofNat 64 n).toNat ≤ addr.toNat ∧ addr.toNat < (s.sp - BitVec.ofNat 64 n).toNat + len at inside
  change (s.sp - 608#64).toNat ≤ addr.toNat ∧ addr.toNat < (s.sp - 608#64).toNat + 608
  rw [stack_address s n smallN] at inside
  rw [stack_address s 608 reserve]
  omega

end Discv5.Reseed.ARM64
