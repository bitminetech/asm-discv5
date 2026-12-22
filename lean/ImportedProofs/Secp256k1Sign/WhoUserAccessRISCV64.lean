import ImportedProofs.Secp256k1Sign.WhoUserProtectionRISCV64

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/- Adapted from the pinned supplier's Models.RISCV64SailMemoryPlatform.
   These reductions run the same scalar memory paths at User privilege. -/
/-- Attributes of an ordinary physical RAM access on this Sail machine.
    These are the upstream checks that precede any byte-memory operation. -/
structure UserAccess (s : RegisterMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop where
  inRange : a.toNat + n ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s
  protection : (pmpCheck (.Physaddr a) n access .User).run s = .ok none s

theorem user_pma (s : RegisterMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (ram : UserAccess s a n access) :
    (check_pma_with_pmp_priority access .PBMT_PMA .User (.Physaddr a) n false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  have attrs := ram.attributes
  simp only [EStateM.run] at attrs
  simp [check_pma_with_pmp_priority, EStateM.run, bind, EStateM.bind, pure,
    EStateM.pure, attrs]

private theorem addInt_zero (a : Addr) : Sail.BitVec.addInt a 0 = a := by
  change a + (0 : Addr) = a
  exact BitVec.add_zero a

theorem checked_mem_read_user (m : Memory) (s : RegisterMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (ram : UserAccess s a n access)
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (mapped : m.allPerm (·.isSome) a n = true) :
    (checked_mem_read access .PBMT_PMA .User (.Physaddr a) n false false false false).run s =
      .ok (.Ok (readValue m a n, ())) s := by
  have pma := user_pma s a n access ram
  have pmp := ram.protection
  have rd := read_ram_plain m s a n agree ram.inRange mapped
  simp only [EStateM.run] at pma pmp ordinary rd
  simp [checked_mem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, ordinary, rd, Functions.split_misaligned,
    Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
    read_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
    default_meta]
  have fullWidth : (8 * (n : Int)).toNat = 8 * n := by omega
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', fullWidth, zeros,
    BitVec.zeroExtend]
  have sliceWidth : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n :=
    by omega
  rw [sliceWidth]
  simp

theorem mem_read_user (m : Memory) (s : RegisterMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (bare : Board s) (ram : UserAccess s a n access)
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (mapped : m.allPerm (·.isSome) a n = true) :
    (mem_read access .PBMT_PMA (.Physaddr a) n false false false).run s =
      .ok (.Ok (readValue m a n)) s := by
  have hStatus := bare.status
  have hMprv : _get_Mstatus_MPRV 42949672960#64 = 0#1 := rfl
  have hPriv := bare.user
  have read := checked_mem_read_user m s a n access positive ram ordinary agree mapped
  simp only [EStateM.run] at read
  simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hMprv, hPriv, read]

private theorem extractForStore (n : Nat) (v : BitVec (8 * n)) (hn : 0 < n) :
    (Sail.BitVec.extractLsb v (8 * (n : Int) - 1).toNat (0 * (n : Int)).toNat).setWidth (8 * n) =
      v := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  have sliceWidth : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n :=
    by omega
  rw [sliceWidth]
  simp

theorem checked_mem_write_user (s : RegisterMachine) (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (positive : 0 < n) (ram : UserAccess s a n (.Store .Data))
    (ordinary : (within_mmio_writable (.Physaddr a) n).run s = .ok false s) :
    (checked_mem_write (.Physaddr a) n v (.Store .Data) .PBMT_PMA .User () false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes a v)) := by
  have pma := user_pma s a n (.Store .Data) ram
  have pmp := ram.protection
  have wr := write_ram_plain s a n v
  simp only [EStateM.run] at pma pmp ordinary wr
  simp [checked_mem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, ordinary, Functions.split_misaligned,
    Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
    write_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
    extractForStore n v positive, wr]

theorem mem_write_value_user (s : RegisterMachine) (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (positive : 0 < n) (bare : Board s) (ram : UserAccess s a n (.Store .Data))
    (ordinary : (within_mmio_writable (.Physaddr a) n).run s = .ok false s) :
    (mem_write_value (.Physaddr a) n v (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes a v)) := by
  have hStatus := bare.status
  have hMprv : _get_Mstatus_MPRV 42949672960#64 = 0#1 := rfl
  have hPriv := bare.user
  have write := checked_mem_write_user s a n v positive ram ordinary
  simp only [EStateM.run] at write
  simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hMprv, hPriv, write]

theorem mem_write_ea_user (s : RegisterMachine) (a : Addr) (n : Nat) (bare : Board s)
    (ram : UserAccess s a n (.Store .Data)) :
    (mem_write_ea (.Physaddr a) n (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok ()) s := by
  have hStatus := bare.status
  have hMprv : _get_Mstatus_MPRV 42949672960#64 = 0#1 := rfl
  have hPriv := bare.user
  have pma := user_pma s a n (.Store .Data) ram
  have pmp := ram.protection
  simp only [EStateM.run] at pma pmp
  simp [mem_write_ea, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, Functions.split_misaligned, Functions.bits_of_physaddr,
    Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
    untilFuelM, untilFuelM.go, PreSail.assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl, write_ram_ea,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, hStatus, hMprv, hPriv]


theorem accessGrant {s : RegisterMachine} {a : Addr} {n : Nat} {x : MemoryAccessType mem_payload}
    (b : Board s) (span : Within a n) (aligned : a.toNat % n = 0) (access : Scalar x) :
    UserAccess s a n x :=
  ⟨Nat.le_trans span.2 (by decide), attributes b span aligned access, protection b span access⟩

theorem devices {s : RegisterMachine} {a : Addr} {n : Nat}
    (b : Board s) (span : Within a n) :
    (within_mmio_readable (.Physaddr a) n).run s = .ok false s ∧
    (within_mmio_writable (.Physaddr a) n).run s = .ok false s := by
  have bound := span.2
  exact ordinary_mmio _ _ _ b.htif (by omega) (by omega)

end Discv5.RISCV64.UserRAM
