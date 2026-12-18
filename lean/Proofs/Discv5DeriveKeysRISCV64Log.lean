import Proofs.Discv5DeriveKeysRISCV64World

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

structure Log where
  steps : Nat
  events : List Access

def Log.join (a b : Log) : Log := ⟨a.steps + b.steps, a.events ++ b.events⟩

def Log.block (s : CPU) (code : List Site) : Log :=
  ⟨code.length, wrapperObservations s code⟩

def Log.branch (edge : Edge) (layout : LinkLayout) (base : Addr) : Log :=
  ⟨1, edge.fetches layout base⟩

def Log.child (xs : List (List Access)) : Log :=
  ⟨xs.length, xs.flatMap (List.flatMap nativeObservation)⟩

def Log.copy (xs : List Discv5.Copy.RISCV64.Access) : Log :=
  ⟨xs.length, xs.flatMap nativeCopyObservation⟩

def window (env : w.Environment) (tick count : Nat) :=
  (List.range' tick count).map env

theorem window_length (env : w.Environment) (tick count : Nat) :
    (window env tick count).length = count := by simp [window]

open Discv5.Imported.Secp256k1ECDH.RISCV64 (KeyOp)
open Discv5.Imported.Secp256k1PublicKey.RISCV64 (callerInstruction)
open Crypto.HMACSHA256.RISCV64 (ProgramStep)

/-- Each reported instruction is tied to the corresponding projected prestate.
Copy uses its separate Sail fetch and retirement path. -/
inductive Report : CPU → instruction → List Access → Prop where
  | wrapper {s site op layout base} (atSite : VirtualLocalAt layout base s site op) :
      Report s site.instr (fetchGranules s.pc site.encoding.width ++ op.accesses s)
  | jump {s : CPU} {edge : Edge} {layout : LinkLayout} {base : Addr}
      (pc : s.pc = base + BitVec.ofNat 64 (edge.site layout).offset)
      (bits : instructionBits s.mem s.pc = (edge.site layout).encoding.fetchResult) :
      Report s (edge.site layout).instr (edge.fetches layout base)
  | key {s : CPU} {ast : instruction} (op : KeyOp)
      (decoded : callerInstruction (op.width, ast) = some op) :
      Report s ast ((op.accesses s).flatMap nativeObservation)
  | digest {s t : CPU} {base : Addr} {ast : instruction} {event : List Access}
      (step : ProgramStep base s event t) :
      Report s ast (event.flatMap nativeObservation)

inductive Run (env : w.Environment) : Nat → RegisterMachine → Log → RegisterMachine → Prop where
  | nil (tick m) : Run env tick m ⟨0, []⟩ m
  | step {tick m n s ast events}
      (pre : VirtualState w.memory (applyPeer m (env tick)) s)
      (before : m.regs.get? .PC ≠ some (w.initial.reg 1))
      (observations : Report s ast events)
      (ran : stepScalar.run (applyPeer m (env tick)) = .ok (some ast) n)
      (safe : ∀ a ∈ events, a.Within w.memory.observed)
      (effects : NativeEffects (applyPeer m (env tick)) n) :
      Run env tick m ⟨1, events⟩ n
  | move {tick m n base events}
      (system : SystemRegistersAgree w.entered m)
      (path : Discv5.Reseed.RISCV64.ScheduledCopyPath w.memory w.ordinary base m
        (window env tick events.length) events n)
      (before : ∀ e ∈ events, e.pc ≠ w.initial.reg 1)
      (seen : ∀ a ∈ (Log.copy events).events, a.Within w.memory.observed)
      (effects : NativeEffects m n) :
      Run env tick m (.copy events) n
  | append {tick m n out one two}
      (left : Run env tick m one n) (right : Run env (tick + one.steps) n two out) :
      Run env tick m (one.join two) out

theorem Run.safe {log : Log} (path : Run env tick m log n) :
    ∀ a ∈ log.events, a.Within w.memory.observed := by
  induction path with
  | nil => simp
  | step _ _ _ _ safe _ => exact safe
  | move _ _ _ seen _ => exact seen
  | append _ _ ih jh =>
    intro a hit
    exact (List.mem_append.mp hit).elim (ih a) (jh a)

theorem Run.effects {log : Log} (path : Run env tick m log n) : NativeEffects m n := by
  induction path with
  | nil => exact .refl _
  | step _ _ _ _ _ effects => exact (applyPeer_effects _ _).trans effects
  | move _ _ _ _ effects => exact effects
  | append _ _ ih jh => exact ih.trans jh


end Discv5.DeriveKeys.RISCV64
