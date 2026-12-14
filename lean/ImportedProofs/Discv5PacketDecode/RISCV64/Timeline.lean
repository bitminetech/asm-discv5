import ImportedProofs.Discv5ChallengeNew.RISCV64.ScopedPrefix
import ImportedProofs.Discv5PacketDecode.RISCV64.LoadBECall
import Proofs.Discv5NodeAddRISCV64ScalarRetirement

namespace Discv5.PacketDecode.RISCV64

open Discv5.ChallengeNew.RISCV64 (NativePrefix ScopedPrefix)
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

abbrev Timeline (layout : TranslatedMemory) (ordinary : Addr → Prop) :=
  Nat → Option (PeerWrite layout ordinary)

/-- Consume one choice of interference immediately before each retirement. -/
def ticks (plan : Timeline layout ordinary) (start : Nat) : Nat → List (Option (PeerWrite layout ordinary))
  | 0 => []
  | n + 1 => plan start :: ticks plan (start + 1) n

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
  {plan : Timeline layout ordinary} {start : Nat} {stop : Addr}
  {n out : RegisterMachine} {code more : List instruction}

@[simp] theorem ticks_length (plan : Timeline layout ordinary) (start count : Nat) :
    (ticks plan start count).length = count := by
  induction count generalizing start <;> simp [ticks, *]

theorem ticks_append (plan : Timeline layout ordinary) (start x y : Nat) :
    ticks plan start (x + y) = ticks plan start x ++ ticks plan (start + x) y := by
  induction x generalizing start with
  | zero => simp [ticks]
  | succ x ih =>
    rw [Nat.succ_add, ticks, ticks, ih, List.cons_append, show start + 1 + x = start + (x + 1) by omega]

def ExecutionAt (plan : Timeline layout ordinary) (stop : Addr) (start : Nat)
    (m : RegisterMachine) (code : List instruction) (out : RegisterMachine) :=
  ScopedPrefix layout ordinary stop m (ticks plan start code.length) code out

theorem ExecutionAt.append (first : ExecutionAt plan stop start m code n)
    (second : ExecutionAt plan stop (start + code.length) n more out) :
    ExecutionAt plan stop start m (code ++ more) out := by
  unfold ExecutionAt
  rw [List.length_append, ticks_append]
  exact ScopedPrefix.append first second

def Actual (plan : Timeline layout ordinary) (stop : Addr) (start : Nat)
    (m : RegisterMachine) (code : List instruction) (out : RegisterMachine) :=
  NativePrefix layout ordinary stop m (ticks plan start code.length) code out

theorem Actual.maximal (first : Actual plan stop start m code n)
    (halt : n.regs.get? .PC = some stop) (second : Actual plan stop start m more out)
    (shorter : code.length ≤ more.length) : code = more ∧ n = out := by
  unfold Actual at first second
  have parts := ticks_append plan start code.length (more.length - code.length)
  rw [Nat.add_sub_of_le shorter] at parts
  rw [parts] at second
  obtain ⟨rest, total, after⟩ := first.extend second
  generalize ticks plan (start + code.length) (more.length - code.length) = remaining at after
  cases after with
  | done => exact ⟨by simpa using total.symm, rfl⟩
  | retire running _ _ => exact False.elim (running halt)

theorem Actual.unique (first : Actual plan stop start m code n)
    (left : n.regs.get? .PC = some stop) (second : Actual plan stop start m more out)
    (right : out.regs.get? .PC = some stop) : code = more ∧ n = out := by
  rcases Nat.le_total code.length more.length with h | h
  · exact first.maximal left second h
  · obtain ⟨hc, hn⟩ := second.maximal right first h
    exact ⟨hc.symm, hn.symm⟩

end Discv5.PacketDecode.RISCV64
