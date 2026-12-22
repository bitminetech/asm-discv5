import ImportedProofs.Secp256k1Sign.WhoExpandARM64

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.ARM64
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256 (ExpandPublic)

theorem bounded_pair {other : Address} {c : ExpandInvocation base} {d : ExpandInvocation other}
    (eq : base = other)
    (same : ExpandPublic c.buffers d.buffers c.prk c.info d.prk d.info c.length d.length)
    (sp : c.state.sp = d.state.sp)
    (link : c.state.readReg64 .lr = d.state.readReg64 .lr) :
    ∃ x y events, Expansion c x events ∧ Expansion d y events := by
  subst other
  have pub : c.Public d := ⟨same, sp, link⟩
  obtain ⟨x, y, trace, first, second, ok, good, count⟩ := ExpandInvocation.bounded_results pub
  have right := count
  rw [same.prkCount, same.infoCount] at right
  exact ⟨x, y, trace, ⟨first.native_execution ok.live, count, ok⟩, ⟨second.native_execution good.live, right, good⟩⟩

variable {t : State}

theorem Success.bounded_pair {l : Resources layout s} {k : Resources layout t}
    (one : Success l u) (two : Success k v) (p : Public s t) :
    ∃ x y events, Expansion ((one.expandReady.dispatch l.geometry layout).invocation l.geometry l.grants l.hash) x events ∧
      Expansion ((two.expandReady.dispatch k.geometry layout).invocation k.geometry k.grants k.hash) y events := by
  have first := one.expandReady.dispatch l.geometry layout
  have second := two.expandReady.dispatch k.geometry layout
  apply Discv5.DeriveKeys.ARM64.bounded_pair (p.hashBase layout) (first.public second p)
  · exact first.stack.trans (p.frame.trans second.stack.symm)
  · exact first.link.trans ((show Setup.expand.link s = Setup.expand.link t by
      unfold Setup.link; rw [p.pc]).trans second.link.symm)

end Discv5.DeriveKeys.ARM64
