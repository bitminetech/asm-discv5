import ImportedProofs.Secp256k1Sign.WhoUserBoardRISCV64

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

-- The supplier's scalar translation proof specialized to U-mode with satp.MODE = Bare.
theorem translate (s : RegisterMachine) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ())
    (bare : Board s) :
    (translateAddr (.Virtaddr a) access).run s = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s := by
  have hStatus := bare.status
  have hMprv : _get_Mstatus_MPRV 42949672960#64 = 0#1 := rfl
  have hPriv := bare.user
  have hMode := mode bare
  simp only [EStateM.run] at hMode
  rcases scalar with rfl | rfl | rfl <;>
    simp [translateAddr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, hStatus, hPriv, effectivePrivilege, hMprv, hMode,
      is_shadow_stack_access, bits_of_virtaddr, init_ext_ptw,
      show (Privilege.User == .Machine) = false from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]


theorem regionOf {a : Addr} {n : Nat} (within : Within a n) :
    matching_pma_region [region] (.Physaddr a) n = some region := by
  obtain ⟨positive, upper⟩ := within
  have sum : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have inside : range_subset a (BitVec.ofNat 64 n) 0#64 0x1000000#64 = true := by
    simp [range_subset, zopz0zIzJ_u, Sail.BitVec.toNatInt, sum]
    omega
  have width : Sail.get_slice_int 64 (n : Int) 0 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    exact Nat.mod_mod_of_dvd n (by decide : 2 ^ 64 ∣ 2 ^ 65)
  simp [matching_pma_region, matching_pma_region_bits_range, bits_of_physaddr,
    zero_extend, Sail.BitVec.zeroExtend, to_bits, region, width, inside]

theorem attributes {s : RegisterMachine} {a : Addr} {n : Nat} {x : MemoryAccessType mem_payload}
    (b : Board s) (span : Within a n) (aligned : a.toNat % n = 0) (access : Scalar x) :
    (pmaCheck (.Physaddr a) n x .PBMT_PMA false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  apply pma_aligned s a n x _ _ b.pma (regionOf span) (scalarAligned_paddr _ _ aligned)
  rcases access with rfl | rfl | rfl
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl⟩)

end Discv5.RISCV64.UserRAM
