import Proofs.Discv5DeriveKeysX86_64ExtractPublic

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

open Crypto.HKDFSHA256.X86_64
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256 (ExpandPublic)

structure PairedRun (c : ExpandInvocation base) (v : Cpu)
    (events : List Crypto.X86_64.Event) : Prop where
  run : LinkedExecution base c.authority c.state events v
  result : ExpandResult c.buffers c.state v c.prk c.info c.length (fun _ => True)

theorem paired {other : Address} {c : ExpandInvocation base} {d : ExpandInvocation other}
    (eq : base = other)
    (same : ExpandPublic c.buffers d.buffers c.prk c.info d.prk d.info c.length d.length)
    (sp : c.state.regs.get .rsp = d.state.regs.get .rsp)
    (link : c.state.mem.readSize .q (c.state.regs.get .rsp) = d.state.mem.readSize .q (d.state.regs.get .rsp)) :
    ∃ x y events, PairedRun c x events ∧ PairedRun d y events := by
  subst other
  have pub : c.Public d := ⟨same, sp, link⟩
  obtain ⟨x, y, trace, first, second, ok, good⟩ := ExpandInvocation.executions_agree pub
  exact ⟨x, y, trace, ⟨first, ok⟩, ⟨second, good⟩⟩

variable {t : Cpu} {other : ByteArray} {b : Authority}

theorem ExpandSite.public (l : ExpandSite layout s u secret) (k : ExpandSite layout t v other)
    (p : Public s t) :
    ExpandPublic (expansion u) (expansion v)
      (keyList (inputs s) secret) (context (inputs s))
      (keyList (inputs t) other) (context (inputs t)) 32 32 := by
  have place : expansion u = expansion v := by
    rw [l.placement, k.placement, p.workspace]
    simp only [expansion, expandBuffers, Crypto.HKDFSHA256.X86_64.expandBuffersWith, l.stack, k.stack, p.frame]
  rw [place]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · exact (prk_size _ _).trans (prk_size _ _).symm
  · exact (info_size _ _).trans (info_size _ _).symm

theorem Success.expand_pair {l : Resources layout s a} {k : Resources layout t b}
    (one : Success l u) (two : Success k v) (p : Public s t) :
    ∃ x y events, PairedRun ((one.expandReady.dispatch l.geometry layout).invocation l.geometry l.grants l.hash l.expandLink) x events ∧
      PairedRun ((two.expandReady.dispatch k.geometry layout).invocation k.geometry k.grants k.hash k.expandLink) y events := by
  have first := one.expandReady.dispatch l.geometry layout
  have second := two.expandReady.dispatch k.geometry layout
  apply paired (p.hashBase layout) (first.public second p)
  · exact first.stack.trans ((congrArg (· - 8#64) p.frame).trans second.stack.symm)
  · exact first.link.trans ((show Setup.expand.link s = Setup.expand.link t by
      unfold Setup.link; rw [p.pc]).trans second.link.symm)

end Discv5.DeriveKeys.X86_64
