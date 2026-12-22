import ImportedProofs.Discv5SendWhoareyouRISCV64.UserSchedule
import Proofs.AES128CTR.RISCV64WrapperContract

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64
open Crypto.Baseline
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Crypto.Keccak256 (byteLength)
open Crypto.Reference (AES128Key)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 6800000

/-- The executable virtual image contains the padding for Sail's four-byte
instruction read at the last compressed instruction of each exact routine. -/
def CtrUserFetchGrants (base : Addr) (s : CPU) : Prop :=
  ∀ r : CtrRoutine, s.mem.canExec (r.address base) (byteLength r.bytes + 2) = true

private theorem executable_at {base : Addr} {s : CPU} (code : CtrUserFetchGrants base s)
    (r : CtrRoutine) (pc : Addr) (op : Crypto.AES128CTR.RISCV64.Op)
    (decoded : r.decode (pc - r.address base).toNat = some op) :
    s.mem.canExec pc 4 = true := by
  have positive := ctr_decoded_width decoded
  have fits := r.decode_extent decoded
  let off := (pc - r.address base).toNat
  have atPC : pc = r.address base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  rw [atPC, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp (code r) _ (by dsimp only [off] at *; omega)

/-- The success path of the pinned arithmetic CTR wrapper executes at the
admitted Linux virtual addresses. The lower wrapper theorems are in the
pinned equal theorem's closure and depend on the native CPU and permissions.
The platform parameters below apply only to the actual User-mode Sail path. -/
theorem ctr_success_in_user_mode {base : Addr} {s initial : CPU} {inputExtent outputExtent : Nat}
    {key : AES128Key} {input : ByteArray}
    (regions : WrapperCallRegions base s inputExtent outputExtent)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0)
    (link : (s.reg 1#5).toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (length : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec)
    (encodedInput : ∀ (i : Nat) (hi : i < input.size), s.mem.read8 (atByte (wrapperSource s) i) = input[i].toBitVec)
    (code : CtrCodeLoaded base s.mem) (executable : CodeExecutable base s)
    (literals : CtrLiteralsLoaded base s.mem)
    (permissions : ScopedPermissions (wrapperScope base s inputExtent outputExtent) s.mem)
    {liveBytes : Addr → Prop}
    (covers : ∀ a, (wrapperScope base s inputExtent outputExtent).protected a → liveBytes a)
    (schedule : MemorySchedule liveBytes) (tick : Nat)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (fetchGrants : CtrUserFetchGrants base s)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (seen : ∀ a, layout.observed a → liveBytes a)
    (platform : PeerPlatform layout ordinary entered initial) (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = (wrapperSuccessEvents s).length) :
    ∃ final asts out,
      ObservedPath layout ordinary initial m peers asts final (wrapperSuccessEvents s) ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧
      RAMFrame ordinary m final ∧ SamePermission initial out ∧
      BorrowAgreement liveBytes (executeCtrSuccess s) out ∧
      WrapperSuccessResult s (executeCtrSuccess s) key input ∧
      (wrapperSuccessEvents s).length ≤ 55 + expandBudget + wrapperXorBudget s ∧
      ∀ e ∈ wrapperSuccessEvents s, ∀ a ∈ e,
        CallAccess (wrapperScope base s inputExtent outputExtent) (memoryEvent a) := by
  have access := wrapper_success_access_of_regions base s regions key pc aligned room encodedKey literals
  obtain ⟨native, bound, correct⟩ := wrapper_success_replay_of_regions base s key input regions.entry regions.expand
    regions.capacity regions.outputWrite pc aligned link room length encodedKey encodedInput access regions.xor code executable
  have held : ∀ p, codeBytes base p → liveBytes p :=
    fun p h => covers p (.inl (.inr (.inr (.inr (.inl h)))))
  have grants := native.borrowed_accesses permissions
  obtain ⟨out, scheduled, agrees⟩ := native.scheduled schedule tick (BorrowAgreement.refl _ _)
    (fun e present a found j inside => covers _ (within_scope (grants e present a found) j inside))
    (fun r i inside => held _ ⟨r, i, by omega, rfl⟩)
  have initialFetch : CtrUserFetchGrants base initial := by
    intro r
    have same := ctr_same_exec rights (r.address base) (byteLength r.bytes + 2)
    exact same.symm.trans (fetchGrants r)
  obtain ⟨final, asts, retired, state, stable, frame, _, keepsRights⟩ :=
    ctr_schedule_in_user_mode scheduled code held scheduleRights (executable_at initialFetch) seen platform
      view system rights metadata peers ticks
  exact ⟨final, asts, out, retired, state, stable, frame, keepsRights, agrees, correct, bound, grants⟩

end Discv5.SendWhoareyou.RISCV64
