import Proofs.Discv5DeriveKeysRISCV64CopyScalar

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission
  NativeEffects applyPeer applyPeer_sys applyPeer_frame applyPeer_view applyPeer_effects
  frame_widen nativeObservation nativeCopyObservation fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}
  {m n out : RegisterMachine} {tick : Nat}

variable {w : World} {env : w.Environment} {xs ys : List (List Access)}

open Discv5.Imported.Secp256k1ECDH.RISCV64 (instructions)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

variable {log : Log} {c : Invocation layout} {secret : ByteArray}
  {piece : Piece} {ev : List Discv5.Copy.RISCV64.Access}

variable {l : Resources layout s} {k : Resources layout t}
  {a b : CPU}

/-- The unannotated execution model. Stopping at the caller's first return
is independent of the virtual proof path or its reported access log. -/
inductive Physical (env : w.Environment) : Nat → RegisterMachine → Nat → RegisterMachine → Prop where
  | nil {tick m} : Physical env tick m 0 m
  | cons {tick m n ast steps out} (before : m.regs.get? .PC ≠ some (w.initial.reg 1))
      (retired : stepScalar.run (applyPeer m (env tick)) = .ok (some ast) n)
      (remaining : Physical env (tick + 1) n steps out) :
      Physical env tick m (steps + 1) out

variable {i j : Nat}

theorem Physical.append (start : Physical env tick m i n)
    (finish : Physical env (tick + i) n j out) : Physical env tick m (i + j) out := by
  induction start with
  | nil => simpa only [Nat.zero_add] using finish
  | @cons tick m n ast steps last before retired rest ih =>
    rw [Nat.succ_add]
    exact .cons before retired (ih (by rwa [show tick + 1 + steps = tick + (steps + 1) by omega]))

theorem Physical.unique (one : Physical env tick m i n)
    (two : Physical env tick m j out) (first : n.regs.get? .PC = some (w.initial.reg 1))
    (last : out.regs.get? .PC = some (w.initial.reg 1)) : i = j ∧ n = out := by
  induction one generalizing j with
  | nil =>
    cases two with
    | nil => exact ⟨rfl, rfl⟩
    | cons before => exact (before first).elim
  | cons before retired _ ih =>
    cases two with
    | nil => exact (before last).elim
    | cons _ other rest =>
      have same := (EStateM.Result.ok.inj (retired.symm.trans other)).2
      cases same
      obtain ⟨steps, final⟩ := ih rest first
      exact ⟨congrArg Nat.succ steps, final⟩

open Discv5.Reseed.RISCV64 (ScheduledCopyPath)

private theorem copy_retirement {event : Discv5.Copy.RISCV64.Access}
    (path : Discv5.Copy.RISCV64.Retires base m [event] n)
    (sys : SystemRegistersAgree w.entered m) :
    m.regs.get? .PC = some event.pc ∧ SystemRegistersAgree m n ∧
    ∃ ast, stepScalar.run m = .ok (some ast) n := by
  cases path with
  | next site member pc fetched decoded retired kept rest =>
    cases rest
    refine ⟨pc, ?_, site.instr, replay_copy_step member
      (run_currentlyEnabled_zca m (w.platform.native m sys).misa) fetched decoded retired⟩
    intro r system
    apply kept.protectedRegisters
    cases r <;> first | rfl | exact False.elim (system.1 rfl) |
      exact False.elim (system.2.1 rfl) | cases system.2.2

theorem copy_physical {peers : List (Option (PeerWrite w.memory w.ordinary))}
    (path : ScheduledCopyPath w.memory w.ordinary base m peers ev n)
    (sys : SystemRegistersAgree w.entered m)
    (schedule : peers = window env tick ev.length)
    (before : ∀ e ∈ ev, e.pc ≠ w.initial.reg 1) :
    Physical env tick m ev.length n := by
  induction path generalizing tick with
  | nil => exact .nil
  | @cons m next last peer peers event tail one rest ih =>
    simp only [window, List.length_cons, List.range'_succ, List.map_cons, List.cons.injEq] at schedule
    obtain ⟨rfl, remaining⟩ := schedule
    have stable := sys.trans (applyPeer_sys m (env tick))
    obtain ⟨pc, kept, ast, retired⟩ := copy_retirement (w := w) one stable
    refine .cons ?_ retired (ih (stable.trans kept) remaining (fun e hit =>
      before e (List.mem_cons_of_mem _ hit)))
    have equal : (applyPeer m (env tick)).regs = m.regs := by cases env tick <;> rfl
    rw [equal] at pc
    exact fun eq => before event List.mem_cons_self (Option.some.inj (pc.symm.trans eq))

theorem Run.physical {log : Log} (path : Run env tick m log n) :
    Physical env tick m log.steps n := by
  induction path with
  | nil => exact .nil
  | step _ before _ ran _ _ => exact .cons before ran .nil
  | move sys path before _ _ => exact copy_physical path sys rfl before
  | append _ _ ih jh => exact ih.append jh


end Discv5.DeriveKeys.RISCV64
