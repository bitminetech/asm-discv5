import Proofs.Discv5DeriveKeysRISCV64ExtractPublic

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.RISCV64
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256 (ExpandPublic)

structure PairedRun (c : ExpandInvocation base) (v : CPU)
    (events : List (List Crypto.RISCV64.Access)) : Prop where
  run : ProgramExecution base c.state events v
  result : ExpandResult c.buffers c.state v c.prk c.info c.length (fun _ => True)

theorem paired {other : Address} {c : ExpandInvocation base} {d : ExpandInvocation other}
    (eq : base = other)
    (same : ExpandPublic c.buffers d.buffers c.prk c.info d.prk d.info c.length d.length)
    (sp : c.state.reg 2 = d.state.reg 2)
    (link : c.state.reg 1 = d.state.reg 1) :
    ∃ x y events, PairedRun c x events ∧ PairedRun d y events := by
  subst other
  have pub : c.Public d := ⟨same, sp, link⟩
  obtain ⟨x, y, trace, first, second, ok, good, _, _⟩ := ExpandInvocation.executions_agree_with_return pub
  exact ⟨x, y, trace, ⟨first, ok⟩, ⟨second, good⟩⟩

variable {t : CPU} {other : ByteArray}

theorem ExpandSite.public (l : ExpandSite layout s u secret) (k : ExpandSite layout t v other)
    (p : Public s t) :
    ExpandPublic (expansion u) (expansion v)
      (keyList (inputs s) secret) (context (inputs s))
      (keyList (inputs t) other) (context (inputs t)) 32 32 := by
  have place : expansion u = expansion v := by
    rw [l.placement, k.placement, p.workspace]
    simp only [expansion, expandBuffers, l.stack, k.stack, p.frame]
  rw [place]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · exact (prk_size _ _).trans (prk_size _ _).symm
  · exact (info_size _ _).trans (info_size _ _).symm

theorem Success.expand_pair {l : Resources layout s} {k : Resources layout t}
    (one : Success l u) (two : Success k v) (p : Public s t) :
    ∃ x y events, PairedRun ((one.expandReady.dispatch l.geometry layout).invocation l.geometry l.grants l.hash l.expandLink) x events ∧
      PairedRun ((two.expandReady.dispatch k.geometry layout).invocation k.geometry k.grants k.hash k.expandLink) y events := by
  have first := one.expandReady.dispatch l.geometry layout
  have second := two.expandReady.dispatch k.geometry layout
  apply paired (p.hashBase layout) (first.public second p)
  · exact first.stack.trans (p.frame.trans second.stack.symm)
  · exact first.link.trans ((show Setup.expand.link s = Setup.expand.link t by
      unfold Setup.link; rw [p.pc]).trans second.link.symm)

end Discv5.DeriveKeys.RISCV64
