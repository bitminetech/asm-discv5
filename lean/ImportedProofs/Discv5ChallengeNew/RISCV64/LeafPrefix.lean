import ImportedProofs.Discv5ChallengeNew.RISCV64.CallSchedule
import ImportedProofs.Discv5ChallengeNew.RISCV64.StoreSchedule
import Proofs.Discv5NodeAddRISCV64ScalarRetirement

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Encoding Site)
open Discv5.RISCV64.LinuxRAM (put run_read run_next_pc run_tick)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite applyPeer applyPeer_sys UserDecodeProfile
  ScheduledCopyPath copy_system_stable)

private theorem fetched_decode {m : RegisterMachine} {e : Encoding} {i : instruction}
    (decoded : e.decode.run m = .ok i m) :
    decodeFetched m e.fetchResult = some (e.width, .ok i m) := by
  cases e <;> simp only [Encoding.decode, Encoding.fetchResult, Encoding.width, decodeFetched] at decoded ⊢
  all_goals exact congrArg (fun result => some (_, result)) decoded

theorem scalar_from_leaf {m out : RegisterMachine} {pc : Addr} {width : Nat} {i : instruction}
    (atPC : m.regs.get? .PC = some pc)
    (ran : (Discv5.NodeAdd.RISCV64.retireScalar width (executeSupported i)).run m = .ok true out) :
    (retireScalar width i).run m = .ok true out := by
  obtain ⟨exec, next, operation, nextPC, rfl⟩ :=
    Discv5.NodeAdd.RISCV64.successful_scalar_retirement atPC ran
  have current : (get_arch_pc ()).run m = .ok pc m := run_read m .PC pc atPC
  simp only [retireScalar, run_bind, current, run_next_pc, operation, run_tick _ _ nextPC, run_pure]

set_option maxHeartbeats 3500000 in
private theorem copy_retirement {m out : RegisterMachine} {pc : Addr}
    {site : Site} (member : site ∈ Discv5.Copy.RISCV64.sites)
    (atPC : m.regs.get? .PC = some pc)
    (ran : (Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    (retireScalar site.encoding.width site.instr).run m = .ok true out := by
  simp only [Discv5.Copy.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ran | exact scalar_from_leaf atPC ran

set_option maxHeartbeats 3500000 in
private theorem store_retirement {m out : RegisterMachine} {pc : Addr}
    {site : Site} (member : site ∈ Discv5.StoreBE.RISCV64.sites)
    (atPC : m.regs.get? .PC = some pc)
    (ran : (Discv5.StoreBE.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    (retireScalar site.encoding.width site.instr).run m = .ok true out := by
  simp only [Discv5.StoreBE.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ran | exact scalar_from_leaf atPC ran

theorem copy_schedule_is_prefix {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base stop : Addr} {initial m final : RegisterMachine} {peers events}
    (run : ScheduledCopyPath layout ordinary base m peers events final)
    (profile : ∀ n, SystemRegistersAgree initial n → UserDecodeProfile n)
    (system : SystemRegistersAgree initial m)
    (continueAt : ∀ site ∈ Discv5.Copy.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop) :
    ∃ instructions, NativePrefix layout ordinary stop m peers instructions final := by
  induction run with
  | nil => exact ⟨[], .done _⟩
  | @cons m n final peer peers event tail one _ ih =>
    cases one with
    | next site belongs pc fetched decoded retired kept last =>
      cases last
      have stable := system.trans (applyPeer_sys m peer)
      have zca := run_currentlyEnabled_zca _ (profile _ stable).misa
      have scalar := copy_retirement belongs pc retired
      have step := stepScalar_of_fetch fetched (fetched_decode decoded) zca scalar
      have running : m.regs.get? .PC ≠ some stop := fun finished =>
        continueAt site belongs (Option.some.inj (pc.symm.trans (show (applyPeer m peer).regs.get? .PC = some stop from
          by cases peer <;> exact finished)))
      obtain ⟨instructions, remaining⟩ := ih (stable.trans (copy_system_stable kept))
      exact ⟨_, .retire running step remaining⟩

private theorem store_system_stable {m t : RegisterMachine}
    (kept : Discv5.StoreBE.RISCV64.Kept m t) : SystemRegistersAgree m t := by
  intro r outside
  apply kept.protectedRegisters
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

theorem store_schedule_is_prefix {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base stop : Addr} {initial m final : RegisterMachine} {peers events}
    (run : ScheduledStore layout ordinary base m peers events final)
    (profile : ∀ n, SystemRegistersAgree initial n → UserDecodeProfile n)
    (system : SystemRegistersAgree initial m)
    (continueAt : ∀ site ∈ Discv5.StoreBE.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop) :
    ∃ instructions, NativePrefix layout ordinary stop m peers instructions final := by
  induction run with
  | done => exact ⟨[], .done _⟩
  | @more m n final peer peers event tail one _ ih =>
    cases one with
    | next site belongs pc fetched decoded retired kept last =>
      cases last
      have stable := system.trans (applyPeer_sys m peer)
      have zca := run_currentlyEnabled_zca _ (profile _ stable).misa
      have scalar := store_retirement belongs pc retired
      have step := stepScalar_of_fetch fetched (fetched_decode decoded) zca scalar
      have running : m.regs.get? .PC ≠ some stop := fun finished =>
        continueAt site belongs (Option.some.inj (pc.symm.trans (show (applyPeer m peer).regs.get? .PC = some stop from
          by cases peer <;> exact finished)))
      obtain ⟨instructions, remaining⟩ := ih (stable.trans (store_system_stable kept))
      exact ⟨_, .retire running step remaining⟩

end Discv5.ChallengeNew.RISCV64
