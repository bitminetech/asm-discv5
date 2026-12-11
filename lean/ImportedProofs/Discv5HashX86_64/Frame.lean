import ImportedProofs.Discv5HashX86_64.LinkedSHA
import ImportedProofs.Discv5HashX86_64.LinkedKeccak

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (read64_write64)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

def writableStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 904#64, 904⟩
def callerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def localStack (s : Cpu) : Region := ⟨localBase s, 392⟩
def packedInput (s : Cpu) : Region := ⟨localBase s, 328⟩
def originalInput (s : Cpu) (n : Nat) : Region := ⟨s.regs.get .rdi, n⟩
def digestOutput (s : Cpu) : Region := ⟨s.regs.get .rdx, 32⟩
def wrapperBytes (base : Val) : Region := ⟨base, extent⟩
def shaBytes (base : Val) : Region := Crypto.X86_64.imageRegion base
def keccakBytes (base : Val) : Region := ⟨base, 1984⟩

def scope (s : Cpu) (n : Nat) (base sha keccak : Val) : BorrowScope :=
  ⟨fun p => (originalInput s n).Contains p ∨ (callerLink s).Contains p ∨
      (wrapperBytes base).Contains p ∨ (shaBytes sha).Contains p ∨ (keccakBytes keccak).Contains p,
    fun p => (writableStack s).Contains p ∨ (digestOutput s).Contains p⟩

structure WrapperRegions (base sha keccak : Val) (s : Cpu) (n : Nat) : Prop where
  stackBelow : 904 ≤ (s.regs.get .rsp).toNat
  stackAbove : (callerLink s).Valid
  stackAlign : (s.regs.get .rsp).toNat % 16 = 8
  inputValid : (originalInput s n).Valid
  digestValid : (digestOutput s).Valid
  codeValid : (wrapperBytes base).Valid
  shaValid : (shaBytes sha).Valid
  keccakValid : (keccakBytes keccak).Valid
  separate : ∀ p, (scope s n base sha keccak).exclusive p → ¬(scope s n base sha keccak).shared p
  stackDigest : (writableStack s).Disjoint (digestOutput s)
  canonicalData : ∀ p, (scope s n base sha keccak).protected p → canonical p = true

theorem local_nat (s : Cpu) (below : 904 ≤ (s.regs.get .rsp).toNat) :
    (localBase s).toNat = (s.regs.get .rsp).toNat - 392 := by
  exact BitVec.toNat_sub_of_le (by change 392 ≤ (s.regs.get .rsp).toNat; omega)

theorem stack_nat (s : Cpu) (below : 904 ≤ (s.regs.get .rsp).toNat) :
    (writableStack s).base.toNat = (s.regs.get .rsp).toNat - 904 := by
  exact BitVec.toNat_sub_of_le below

theorem local_valid (s : Cpu) (below : 904 ≤ (s.regs.get .rsp).toNat) : (localStack s).Valid := by
  show (localBase s).toNat + 392 ≤ 2^64
  rw [local_nat s below]
  have := (s.regs.get .rsp).isLt
  omega

theorem packed_valid (s : Cpu) (below : 904 ≤ (s.regs.get .rsp).toNat) : (packedInput s).Valid := by
  show (localBase s).toNat + 328 ≤ 2^64
  rw [local_nat s below]
  have := (s.regs.get .rsp).isLt
  omega

theorem stack_valid (s : Cpu) (below : 904 ≤ (s.regs.get .rsp).toNat) : (writableStack s).Valid := by
  show (writableStack s).base.toNat + 904 ≤ 2^64
  rw [stack_nat s below]
  have := (s.regs.get .rsp).isLt
  omega

theorem locals_inside {s : Cpu} (below : 904 ≤ (s.regs.get .rsp).toNat) {p : Val}
    (inside : (localStack s).Contains p) : (writableStack s).Contains p := by
  change (localBase s).toNat ≤ p.toNat ∧ p.toNat < (localBase s).toNat + 392 at inside
  change (writableStack s).base.toNat ≤ p.toNat ∧ p.toNat < (writableStack s).base.toNat + 904
  rw [stack_nat s below, local_nat s below] at *
  omega

theorem packed_inside {s : Cpu} (below : 904 ≤ (s.regs.get .rsp).toNat) {p : Val}
    (inside : (packedInput s).Contains p) : (writableStack s).Contains p :=
  locals_inside below ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (by change (localBase s).toNat + 328 ≤ (localBase s).toNat + 392; omega)⟩

theorem external_local {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) {p : Val}
    (shared : (scope s n base sha keccak).shared p) : 392 ≤ (p - localBase s).toNat :=
  caller_outside_delta _ (local_valid s regions.stackBelow) p
    (fun hit => regions.separate p (.inl (locals_inside regions.stackBelow hit)) shared)

theorem child_stack_nat (s : Cpu) (below : 904 ≤ (s.regs.get .rsp).toNat) :
    (localBase s - 8#64).toNat = (s.regs.get .rsp).toNat - 400 := by
  rw [BitVec.toNat_sub_of_le (by change 8 ≤ (localBase s).toNat; rw [local_nat s below]; omega),
    local_nat s below]
  rfl

theorem child_stack_aligned (s : Cpu) (below : 904 ≤ (s.regs.get .rsp).toNat)
    (align : (s.regs.get .rsp).toNat % 16 = 8) :
    (localBase s - 8#64).toNat % 16 = 8 := by
  rw [child_stack_nat s below]
  omega

theorem packed_aligned (s : Cpu) (below : 904 ≤ (s.regs.get .rsp).toNat)
    (align : (s.regs.get .rsp).toNat % 16 = 8) : (localBase s).toNat % 8 = 0 := by
  rw [local_nat s below]
  omega

theorem childFrame (s : Cpu) (below : 904 ≤ (s.regs.get .rsp).toNat)
    {depth : Nat} (max : depth ≤ 504) :
    let region : Region := ⟨localBase s - 8#64 - BitVec.ofNat 64 depth, depth+8⟩
    region.Valid ∧
    (∀ p, region.Contains p → (writableStack s).Contains p) ∧ region.Disjoint (packedInput s) := by
  let region : Region := ⟨localBase s - 8#64 - BitVec.ofNat 64 depth, depth+8⟩
  have rv : region.base.toNat = (s.regs.get .rsp).toNat - 400 - depth := by
    change (localBase s - 8#64 - BitVec.ofNat 64 depth).toNat = _
    rw [BitVec.toNat_sub_of_le, child_stack_nat s below, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change (BitVec.ofNat 64 depth).toNat ≤ (localBase s - 8#64).toNat
    rw [child_stack_nat s below, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · change region.base.toNat + (depth+8) ≤ 2^64
    rw [rv]
    have := (s.regs.get .rsp).isLt
    omega
  · intro p inside
    change region.base.toNat ≤ p.toNat ∧ p.toNat < region.base.toNat + (depth+8) at inside
    change (writableStack s).base.toNat ≤ p.toNat ∧ p.toNat < (writableStack s).base.toNat + 904
    rw [rv] at inside
    rw [stack_nat s below]
    omega
  · rintro p ⟨inner, args⟩
    change region.base.toNat ≤ p.toNat ∧ p.toNat < region.base.toNat + (depth+8) at inner
    change (localBase s).toNat ≤ p.toNat ∧ p.toNat < (localBase s).toNat + 328 at args
    rw [rv] at inner
    rw [local_nat s below] at args
    omega

end Discv5.Hash.X86_64
