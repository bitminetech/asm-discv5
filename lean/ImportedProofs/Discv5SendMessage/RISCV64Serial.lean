import ImportedProofs.Discv5RandomRISCV64.Whole
import Proofs.Discv5NodeAddRISCV64ScalarRetirement

namespace Discv5.SendMessage.RISCV64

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

private theorem scalar_from_leaf {m out : RegisterMachine} {pc : Addr} {width : Nat} {i : instruction}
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

open Discv5.Random.RISCV64 (ScheduledSegment ScheduledLocal)
open Discv5.Reseed.RISCV64 (ObservedPeerSHAPath)
open Discv5.Hash.RISCV64 (LinkedImage)
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {m n t : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))}

/-- The same scalar retirement relation covers local code and both children.
    No projection of final memory or returned registers occurs in this relation. -/
inductive Scheduled (layout : TranslatedMemory) (ordinary : Addr → Prop) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) → RegisterMachine → Prop where
  | done (s) : Scheduled layout ordinary s [] s
  | next {s u t peer tail op}
      (retired : stepScalar.run (applyPeer s peer) = .ok (some op) u)
      (rest : Scheduled layout ordinary u tail t) :
      Scheduled layout ordinary s (peer :: tail) t

theorem Scheduled.append {tail} (first : Scheduled layout ordinary m peers n)
    (last : Scheduled layout ordinary n tail t) :
    Scheduled layout ordinary m (peers ++ tail) t := by
  induction first with
  | done => exact last
  | next step _ ih => exact .next step (ih last)

theorem Scheduled.unique (left : Scheduled layout ordinary m peers n)
    (right : Scheduled layout ordinary m peers t) : n = t := by
  induction left with
  | done => cases right; rfl
  | next retired _ ih =>
    cases right with
    | next other rest =>
      rw [retired] at other
      cases other
      exact ih rest

private theorem copy_steps {base : Addr} {initial : RegisterMachine} {events}
    (run : ScheduledCopyPath layout ordinary base m peers events n)
    (profile : ∀ u, SystemRegistersAgree initial u → UserDecodeProfile u)
    (system : SystemRegistersAgree initial m) : Scheduled layout ordinary m peers n := by
  induction run with
  | nil => exact .done _
  | @cons m n final peer peers event tail one _ ih =>
    cases one with
    | next site belongs pc fetched decoded retired kept last =>
      cases last
      have stable := system.trans (applyPeer_sys m peer)
      have zca := run_currentlyEnabled_zca _ (profile _ stable).misa
      have scalar := copy_retirement belongs pc retired
      have step := stepScalar_of_fetch fetched (fetched_decode decoded) zca scalar
      exact .next step (ih (stable.trans (copy_system_stable kept)))

private theorem wrapper_steps {base code events}
    (path : ScheduledLocal layout ordinary linked base m peers code events n) :
    Scheduled layout ordinary m peers n := by
  induction path with
  | nil => exact .done _
  | cons _ _ _ _ step _ _ _ ih => exact .next step ih

private theorem sha_steps {base code events}
    (path : ObservedPeerSHAPath layout ordinary base m peers code events n) :
    Scheduled layout ordinary m peers n := by
  induction path with
  | nil => exact .done _
  | cons _ _ _ _ _ _ _ step _ _ _ ih => exact .next step ih

theorem scheduled_steps (segment : ScheduledSegment layout ordinary linked m peers n) :
    Scheduled layout ordinary m peers n := by
  induction segment with
  | wrapper path => exact wrapper_steps path
  | single _ _ path =>
    cases path with
    | cons retired _ rest =>
      cases rest
      exact .next retired (.done _)
  | sha path => exact sha_steps path
  | copy profile path => exact copy_steps path profile (fun _ _ => rfl)
  | append _ _ left right => exact left.append right

end Discv5.SendMessage.RISCV64
