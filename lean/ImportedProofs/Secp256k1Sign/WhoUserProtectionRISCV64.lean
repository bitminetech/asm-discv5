import ImportedProofs.Secp256k1Sign.WhoUserTranslationRISCV64

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

-- Adapt the pinned scalar board's register lemmas for an active TOR entry.
private theorem readRegister_run (s : RegisterMachine) (r : Register) (v : RegisterType r)
    (h : s.regs.get? r = some v) :
    (LeanRV64D.readReg r).run s = .ok v s := by
  simp [PreSail.readReg, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, h]

private theorem readAddress (s : RegisterMachine) (i : Nat) (bound : i < 64)
    (cfg : s.regs.get? Register.pmpcfg_n = some (.replicate 64 15))
    (adrs : s.regs.get? Register.pmpaddr_n = some (.replicate 64 0x400000)) :
    pmpReadAddrReg i s = .ok 0x400000 s := by
  have cfgRead := readRegister_run s Register.pmpcfg_n _ cfg
  have adrRead := readRegister_run s Register.pmpaddr_n _ adrs
  simp only [EStateM.run] at cfgRead adrRead
  simp [pmpReadAddrReg, bind, EStateM.bind, pure, EStateM.pure, cfgRead, adrRead,
    sys_pmp_grain, GetElem?.getElem!, decidableGetElem?, bound]
  rfl


private theorem matchFirst (a : Addr) (n : Nat) (span : Within a n) :
    pmpMatchAddr (.Physaddr a) (to_bits (l := 64) n) 15 0x400000 0 = pure .PMP_Match := by
  obtain ⟨positive, upper⟩ := span
  have width : (to_bits (l := 64) n).toNat = n := by
    simp [to_bits, Sail.get_slice_int, BitVec.extractLsb', Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show n < 2^65 by omega)]
    omega
  change pure (pmpRangeMatch 0 16777216 a.toNat (to_bits (l := 64) n).toNat) = _
  rw [width]
  congr 1
  unfold pmpRangeMatch
  split_ifs <;> first | rfl | (rename_i h; simp at h; omega)

private theorem getReplicate {α : Type} {n : Nat} (v : α) (i : Fin n) :
    (Vector.replicate n v).get i = v := Vector.getElem_replicate i.isLt

theorem protection {s : RegisterMachine} {a : Addr} {n : Nat} {access : MemoryAccessType mem_payload}
    (b : Board s) (span : Within a n) (scalar : Scalar access) :
    (pmpCheck (.Physaddr a) n access .User).run s = .ok none s := by
  have cfgRead := readRegister_run s Register.pmpcfg_n _ b.config
  have addrRead (i : Nat) (h : i < 64) := readAddress s i h b.config b.addresses
  have match_first : pmpMatchAddr (.Physaddr a) (to_bits (l := 64) n)
      15#8 4194304#64 (zeros (n := 64)) s = .ok .PMP_Match s := by
    have res := congrFun (matchFirst a n span) s
    exact res
  have hasRights : pmpCheckRWX 15#8 access s = .ok true s := by
    rcases scalar with rfl | rfl | rfl <;> rfl
  simp only [EStateM.run] at cfgRead
  simp [pmpCheck, sys_pmp_count, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, ForIn.forIn, ForIn'.forIn', IntRange.forIn',
    IntRange.forIn'.loop, Membership.mem, cfgRead, addrRead, match_first, hasRights,
    getReplicate, GetElem?.getElem!, GetElem?.getElem?,
    decidableGetElem?, GetElem.getElem,
    show (Privilege.User == .Machine) = false from rfl]
  rfl

end Discv5.RISCV64.UserRAM
