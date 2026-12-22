import ImportedProofs.Discv5SendWhoareyouRISCV64.UserSchedule
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentOpenCall
import Proofs.AES128CTR.RISCV64WrapperGeometry

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Reference (AES128Key)
open Crypto.ChaCha20 (atByte)
open Crypto.AES128CTR.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Discv5.Reseed.RISCV64
open Discv5.MessageDecrypt.RISCV64 (noLogicalOutsideWrite)
open Discv5.SendWhoareyou.RISCV64 (ctr_schedule_in_user_mode)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

private theorem schedule_native {base : Addr} {P : Addr → Prop} {s out : CPU}
    {events : List (List Access)} (run : CtrNativeRun base s events out) (tick : Nat) :
    CtrScheduledRun base (noLogicalOutsideWrite P) tick s events out := by
  induction run generalizing tick with
  | nil => exact .nil _ _
  | step fetched allowed _ later => exact .step fetched allowed (later (tick + 1))

private theorem native_readonly {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events out) (p : Addr)
    (unwritable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step q t routine op tail _ allowed _ ih =>
    have same := op.permissions q p
    have unchanged : (((op.step q).mem.perm p).w && !((op.step q).mem.perm p).x) = false := by
      rw [same]
      exact unwritable
    exact (ih unchanged).trans (op.protected_cell q p allowed unwritable)

/-- The exact pinned CTR wrapper, replayed in the caller's Linux User address
space. Arbitrary admitted physical peer writes are allowed between retirements. -/
theorem ctr_wrapper_success_linux {base : Addr} {s initial : CPU} {key : AES128Key}
    {input : ByteArray} {inputExtent outputExtent : Nat}
    (regions : WrapperCallRegions base s inputExtent outputExtent)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0) (link : (s.reg 1#5).toNat % 2 = 0)
    (capacity : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (count : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ j : Fin 16, s.mem.read8 (atByte (s.reg 10#5) j.val) = key[j].toBitVec)
    (encodedInput : ∀ j (inside : j < input.size),
      s.mem.read8 (atByte (wrapperSource s) j) = input[j].toBitVec)
    (code : CtrCodeLoaded base s.mem) (executable : CodeExecutable base s)
    (literals : CtrLiteralsLoaded base s.mem)
    {scope : BorrowScope} {P : Addr → Prop}
    (permissions : ScopedPermissions scope s.mem) (codeHeld : ∀ p, codeBytes base p → P p)
    (fetch : ∀ r : CtrRoutine, ∀ pc op,
      r.decode (pc - r.address base).toNat = some op → initial.mem.canExec pc 4 = true)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (observed : ∀ p, layout.observed p → P p)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m) (tick : Nat) :
    ∃ out, CtrScheduledRun base (noLogicalOutsideWrite P) tick s (wrapperSuccessEvents s) out ∧
      (wrapperSuccessEvents s).length ≤ 55 + expandBudget + wrapperXorBudget s ∧
      WrapperSuccessResult s out key input ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r) ∧
      (∀ p, ¬ scope.exclusive p → out.mem.cells p = s.mem.cells p) ∧
      (∀ group ∈ wrapperSuccessEvents s, ∀ a ∈ group, CallAccess scope (memoryEvent a)) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = (wrapperSuccessEvents s).length →
        ∃ final asts, Discv5.SendWhoareyou.RISCV64.ObservedPath layout ordinary initial m peers asts final
          (wrapperSuccessEvents s) ∧
          VirtualState layout final out ∧ SystemRegistersAgree m final ∧
          RAMFrame ordinary m final ∧ NativeEffects m final ∧ SamePermission initial out := by
  obtain ⟨native, bound, result⟩ := wrapper_success_of_regions base s key input regions
    pc aligned link capacity count encodedKey encodedInput code executable literals
  have path : CtrScheduledRun base (noLogicalOutsideWrite P) tick s (wrapperSuccessEvents s)
      (executeCtrSuccess s) := schedule_native native tick
  refine ⟨executeCtrSuccess s, path, bound, result, native.keeps_platform_register code, ?_,
    native.borrowed_accesses permissions, ?_⟩
  · intro p outside
    apply native_readonly native p
    apply Bool.eq_false_iff.mpr
    intro h
    exact outside (permissions.write p h)
  intro peers ticks
  exact ctr_schedule_in_user_mode path code codeHeld (fun _ _ _ => rfl) fetch observed platform
    view system rights metadata peers ticks

end Discv5.PacketDecode.RISCV64
