import ImportedProofs.Secp256k1Sign.WhoEmptyStackRISCV64
import ImportedProofs.Secp256k1Sign.WhoArrivalRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

open Discv5.OnWhoareyou.Empty (input)
open Discv5.RequestFind.RISCV64 (OwnedPhysical)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

theorem fits : ∀ r ∈ savedRegs, r.2 < 13 := by decide +kernel

theorem retained (a : Addr) (off : a.toNat < 917504 ∨ 917608 ≤ a.toNat) :
    (toLookup .linuxNode cpu).mem.read8 a = cpu.mem.read8 a := by
  obtain ⟨_,_,_,_,_,_,mem⟩ := entry_shape .linuxNode cpu
  rw [mem]
  exact preserved a off savedRegs cpu.mem fits

theorem low (q : Addr) (h : held (input .riscv64) q ∨ (input .riscv64).layout.actions.Contains q) :
    q.toNat < 526336 := by
  change ((65536 ≤ q.toNat ∧ q.toNat < 65536 + 245392) ∨
    (393216 ≤ q.toNat ∧ q.toNat < 393216 + 65536)) ∨
    (524288 ≤ q.toNat ∧ q.toNat < 524288 + 2048) at h
  omega

variable {m : RegisterMachine}

theorem AtLookup.free (h : AtLookup m) (q : Addr)
    (off : q.toNat < 917392 ∨ 917504 ≤ q.toNat) : ¬OwnedPhysical placement m q := by
  rintro ⟨a, hit, eq⟩
  change q = a at eq
  subst a
  have := h.stackRange q hit
  omega

theorem arrived (state : VirtualState flat m (toLookup .linuxNode cpu))
    (sys : SystemRegistersAgree entered m) (ram : RAMFrame ordinary entered m) : AtLookup m := by
  obtain ⟨pc,ra,sp,_,arg,arg2,_⟩ := entry_shape .linuxNode cpu
  exact atLookup state sys ram pc ra sp arg arg2 fun a _ off => retained a off

theorem opening (state : VirtualState flat m (toLookup .linuxNode cpu)) (h : AtLookup m) :
    Opening flat placement .linuxNode cpu m (input .riscv64) := by
  refine ⟨⟨state,rfl,h.lookup,h.contextValue,h.search⟩,(Empty.conditions _).space.valid,
    Empty.valid _,?_,?_,?_,?_,?_⟩
  · intro q hit
    have := low q hit
    exact ⟨outside q (.inl (by omega)),show q.toNat < 4194304 by omega,h.free q (.inl (by omega))⟩
  · intro q hit
    have := low q hit
    exact sameInput q (by omega)
  · exact context_word _ fun a lo => retained a (.inl lo)
  · intro j found
    rw [Empty.miss] at found
    contradiction
  · intro q hit
    have range : q.toNat < 4194304 ∧ (q.toNat < 917392 ∨ 917504 ≤ q.toNat) := by
      rcases hit with ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩
      · change (917504#64 + BitVec.ofNat 64 b).toNat < 4194304 ∧
          ((917504#64 + BitVec.ofNat 64 b).toNat < 917392 ∨ 917504 ≤ (917504#64 + BitVec.ofNat 64 b).toNat)
        simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
        omega
      · change (393224#64 + BitVec.ofNat 64 b).toNat < 4194304 ∧
          ((393224#64 + BitVec.ofNat 64 b).toNat < 917392 ∨ 917504 ≤ (393224#64 + BitVec.ofNat 64 b).toNat)
        simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
        omega
    exact ⟨range.1,h.free q range.2⟩

end Discv5.OnWhoareyou.RISCV64.Example
