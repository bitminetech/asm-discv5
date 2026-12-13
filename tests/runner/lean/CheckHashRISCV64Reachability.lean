import Requirements.Discv5HashRISCV64

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Requirements)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement Entry)

open private gpr from Models.RISCV64SailRegisters

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

theorem projected_machine_privilege {layout : TranslatedMemory} {s : CPU} {native : RegisterMachine}
    (view : VirtualState layout native s) :
    ∃ candidate, VirtualState layout candidate s ∧ candidate.regs.get? .cur_privilege = some .Machine := by
  refine ⟨put native .cur_privilege .Machine, ⟨⟨?_, ?_⟩, view.ram⟩, read_put _ _ _⟩
  · exact (read_put_other _ _ _ _ (by decide)).trans view.regs.pc
  · intro g
    have distinctIndex : ∀ i : Nat, i < 32 → (gpr (BitVec.ofNat 5 i)).val ≠ .cur_privilege := by
      intro i hi
      interval_cases i <;> decide
    have distinct : (gpr g).val ≠ .cur_privilege := by
      simpa using distinctIndex g.toNat g.isLt
    rw [readGpr,read_put_other _ _ _ _ distinct]
    exact view.regs.gprs g

theorem repaired_copy_user {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {s : CPU} {native candidate : RegisterMachine} (platform : PeerPlatform layout ordinary native s)
    (sys : SystemRegistersAgree native candidate) :
    candidate.regs.get? .cur_privilege = some .User :=
  (platform.native candidate sys).user

theorem keccak_loader_at_call {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entry candidate : RegisterMachine} {s : CPU}
    (platform : PeerPlatform layout ordinary entry s)
    (sys : SystemRegistersAgree entry candidate) (frame : RAMFrame ordinary entry candidate) :
    PeerPlatform layout ordinary candidate s :=
  ⟨fun m stable => platform.native m (sys.trans stable), platform.ownsOrdinary,
   fun m cpu stable rights kept view =>
     platform.ram m cpu (sys.trans stable) rights (frame.trans kept) view⟩

theorem digest_loan_from_loader {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s : CPU} {native : RegisterMachine}
    (slots : ∀ u ∈ saveLocations, s.mem.canRead (wrapperFrame s + BitVec.ofNat 64 u.2) 8 = true)
    (sha : s.reg 13 = 0 →
      SHAAccess (destination linked .sha) (loanBefore linked .sha s) ∧
      OuterRaw linked s (shaFootprint (loanBefore linked .sha s)) ∧
      ∀ j < Crypto.RISCV64.image.size,
        ¬(wrapperStack s).Contains (destination linked .sha + BitVec.ofNat 64 j))
    (keccak : s.reg 13 ≠ 0 →
      ∃ authority, KeccakAccess (destination linked .keccak) s (loanBefore linked .keccak s) authority ∧
        OuterRaw linked s (keccakFootprintFor (destination linked .keccak) (loanBefore linked .keccak s)) ∧
        (∀ j < 0x620, ¬(wrapperStack s).Contains (destination linked .keccak + BitVec.ofNat 64 j)) ∧
        ∀ child, ∀ ready : DigestReady linked s child,
          ∀ actual : KeccakAccess (destination linked .keccak) s child authority,
            PeerPlatform layout ordinary native (actual.caller ready.message).view) :
    RawDigestLoans layout ordinary linked s native := by
  refine ⟨slots, sha, fun selected => ?_⟩
  obtain ⟨authority, access, outer, apart, loader⟩ := keccak selected
  exact ⟨authority, access, outer, apart, fun child _ ready _ sys frame actual =>
    keccak_loader_at_call (loader child ready actual) sys frame⟩

#print axioms projected_machine_privilege
#print axioms repaired_copy_user
#print axioms digest_loan_from_loader

end Discv5.Hash.RISCV64
