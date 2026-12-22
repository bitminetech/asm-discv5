import ImportedProofs.Discv5ReseedRISCV64.LinuxMemory
import ImportedProofs.Secp256k1Sign.WhoUserAccessRISCV64

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open Discv5.ENREndpoint.RISCV64 (writeRAM OrdinaryWrite)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite)

theorem stores (s : RegisterMachine) {a : Addr} {n : Nat}
    (span : Within a n) (bytes : BitVec (8 * n)) :
    putByteList s (storeBytes a bytes) = writeRAM s a n bytes := by
  let item := fun i : Nat => ((a + BitVec.ofNat 64 i).toNat, (bytes >>> (8 * i)).setWidth 8)
  have same : storeBytes a bytes = (List.range n).map item := by
    apply List.ext_getElem
    · simp [storeBytes]
    · intro i h₁ h₂
      have bound : i < n := by simpa using h₂
      have limit := span.2
      simp only [storeBytes, List.getElem_ofFn, List.getElem_map, List.getElem_range, item,
        BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
        Nat.mod_eq_of_lt (show a.toNat + i < 2^64 by omega)]
      rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  rw [same]
  unfold writeRAM
  generalize List.range n = xs
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons]
    exact ih { s with mem := s.mem.insert (item i).1 (item i).2 }

theorem unmasked {s : RegisterMachine} (b : Board s) (a : Addr) (x : MemoryAccessType mem_payload)
    (data : x = .Load .Data ∨ x = .Store .Data) :
    (transform_effective_address (.Virtaddr a) x).run s = .ok (.Virtaddr a) s := by
  have hMode := mode b
  simp only [EStateM.run] at hMode
  have pmm : get_pmm .User s = .ok .PMM_Disabled s := by
    simp [get_pmm, read_senvcfg, currentlyEnabled, hartSupports, bind, EStateM.bind,
      LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, b.misa, b.menv, b.senv, show _get_Misa_S 9223372036856090925#64 = 1#1 from rfl]
    rfl
  have clear : pm_transform_PA (.Virtaddr a) 0 = .Virtaddr a := by
    simp [pm_transform_PA, Functions.xlen, zero_extend, Sail.BitVec.zeroExtend,
      Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb']
  have applies : is_pmm_applicable x .User s = .ok true s := by
    rcases data with rfl | rfl <;>
      simp [is_pmm_applicable, bind, EStateM.bind, LeanRV64D.readReg, PreSail.readReg, get,
        MonadState.get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, b.status] <;> decide +kernel
  rcases data with rfl | rfl <;>
    simp [transform_effective_address, EStateM.run, bind, EStateM.bind, LeanRV64D.readReg,
      PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, b.status, b.user, b.menv, b.senv, b.misa, hMode,
      effectivePrivilege, show _get_Mstatus_MPRV 42949672960#64 = 0#1 from rfl,
      get_pmlen, applies, pmm, clear,
      show (SATPMode.Bare == .Bare) = true from rfl]

theorem write {s : RegisterMachine} {a : Addr} {n : Nat}
    (b : Board s) (span : Within a n) (aligned : a.toNat % n = 0) :
    OrdinaryWrite s a a n := by
  have ram := accessGrant (x := .Store .Data) b span aligned (.inr (.inl rfl))
  refine ⟨translate _ _ _ (.inr (.inl rfl)) b, mem_write_ea_user _ _ _ b ram, ?_,
    unmasked b a _ (.inr rfl), ⟨_,b.status,rfl⟩, b.user, ⟨_,mode b⟩⟩
  intro bytes
  rw [mem_write_value_user _ _ _ _ span.1 b ram (devices b span).2, stores s span]

theorem byteWrite {s : RegisterMachine} {a : Addr} (b : Board s) (span : Within a 1) :
    OrdinaryByteWrite s a a := by
  have w := write b span (Nat.mod_one _)
  refine ⟨w.trans, w.permit, ?_, w.unmasked, LinuxRAM.read_byte_single_page _ _, w.mstatus, w.user, w.translationMode⟩
  intro byte
  rw [w.data]
  simp [writeRAM, Discv5.StoreBE.RISCV64.patchRAM, List.range_succ, Nat.mod_eq_of_lt a.isLt]

end Discv5.RISCV64.UserRAM
