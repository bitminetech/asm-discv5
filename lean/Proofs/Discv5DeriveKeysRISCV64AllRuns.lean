import Proofs.Discv5DeriveKeysRISCV64Result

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

variable {steps count : Nat} {left right : LinkLayout}

/-- A certificate attaches a concrete access log to the uninstrumented
first-return execution. The caller need not supply a certificate. -/
def Invocation.Recorded (c : Invocation layout) (env : c.Environment) (tick steps : Nat)
    (out : RegisterMachine) (log : Log) : Prop :=
  Run env tick c.world.entered log out ∧ log.steps = steps ∧
    ∃ u, ∃ seq : Sequence c.wrapper.toResources u, log = seq.report ∧ Live c.world out u

theorem Invocation.complete (c : Invocation layout) (env : c.Environment) (tick : Nat) :
    ∃ steps out, c.Scheduled env tick steps out ∧ ∃ log, c.Recorded env tick steps out log := by
  obtain ⟨u, seq, out, run, live⟩ := c.realize env tick
  exact ⟨_, _, ⟨run.physical, live.view.regs.pc.trans (congrArg some seq.completed.pc)⟩,
    _, run, rfl, u, seq, rfl, live⟩

theorem Invocation.every (c : Invocation layout) {env : c.Environment}
    (run : c.Scheduled env tick steps out) :
    ∃ log, c.Recorded env tick steps out log := by
  obtain ⟨_, _, path, certified⟩ := c.complete env tick
  obtain ⟨rfl, rfl⟩ := path.1.unique run.1 path.2 run.2
  exact certified

theorem Invocation.returns (c : Invocation layout) {env : c.Environment}
    (run : c.Scheduled env tick steps out) :
    ∃ u, Completed c.cpu u ∧ Live c.world out u := by
  obtain ⟨_, _, _, u, seq, _, live⟩ := c.every run
  exact ⟨u, seq.completed, live⟩

theorem Invocation.bound (c : Invocation layout) {env : c.Environment}
    (run : c.Scheduled env tick steps out) : steps ≤ limit := by
  obtain ⟨log, _, rfl, _, seq, rfl, _⟩ := c.every run
  exact seq.bound

theorem Invocation.public (c d : Invocation layout) {e : c.Environment} {f : d.Environment}
    {i j : Nat} {first second : Log} (one : c.Recorded e i steps m first)
    (two : d.Recorded f j count n second) (pub : Public c.cpu d.cpu) : first = second := by
  obtain ⟨_, _, _, path, rfl, _⟩ := one
  obtain ⟨_, _, _, other, rfl, _⟩ := two
  exact path.report_public other pub


end Discv5.DeriveKeys.RISCV64
