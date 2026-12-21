import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.InitChildrenRISCV64
import ImportedProofs.Secp256k1Sign.InitCostRISCV64
import ImportedProofs.Secp256k1Sign.InitInstalledRISCV64
import ImportedProofs.Secp256k1Sign.InitReportRISCV64
import ImportedProofs.Secp256k1Sign.InitNativePairRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (NativeEffects WrapperFetchPermission)
open Discv5.Baseline (Address)
open Crypto.Baseline (BorrowScope EnvironmentAccess DataRace)

set_option maxRecDepth 58000
set_option maxHeartbeats 5300000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

structure Parameters where
  frame : Frame
  plan : LeafPlan frame
  table : TablePlan plan
  label : SeedLabel
  common : CommonRAM table label

/-- The configuration belongs to each execution. The loader fixes the image,
frame addresses and child placements for both runs. -/
structure Invocation (p : Parameters) where
  config : Config
  boot : Boot p.table p.label config
  hardware : Hardware boot

variable {p : Parameters}

abbrev Invocation.cpu (a : Invocation p) := a.boot.cpu

structure ResultState where
  journey : Journey
  children : ChildTrace
  calls : Callees
  machine : RegisterMachine

def ResultState.out (z : ResultState) := returned (z.journey .exit)

def Ran (a : Invocation p) (z : ResultState) :=
  Followed a.boot z.journey z.children z.calls ∧
    Trail a.boot (history z.journey a.config) z.calls z.out z.machine

def Agrees (a : Invocation p) (z : ResultState) :=
  Effect a.config (z.out.reg 10) (resultBytes a.cpu a.cpu) (resultBytes a.cpu z.out)

def Returns (a : Invocation p) (z : ResultState) :=
  WrapperReturnABI a.cpu z.out ∧
    z.out.mem = (z.journey .exit).mem

structure PublicCall (a b : Invocation p) : Prop where
  config : Public a.config b.config
  prior : Agree (resultBytes a.cpu a.cpu) (resultBytes b.cpu b.cpu)

def SameOutput (a b : Invocation p) (u v : ResultState) :=
  u.out.reg 10 = v.out.reg 10 ∧
    Agree (resultBytes a.cpu u.out) (resultBytes b.cpu v.out)

abbrev Transcript := List Block × List Access × ChildTrace × Callees

def transcript (a : Invocation p) (z : ResultState) : Transcript :=
  (path (route a.config),observations p.plan.link z.journey a.config,z.children,z.calls)

def Fetches (a : Invocation p) (z : ResultState) :=
  ∀ b ∈ path (route a.config), ∀ op ∈ block p.plan.link (cap4 a.config) (cap6 a.config) b,
    let pc := p.frame.base + BitVec.ofNat 64 op.offset
    pc.toNat % 2 = 0 ∧ WrapperFetchPermission {z.journey b with pc := pc} ∧
      instructionBits (z.journey b).mem pc = op.encoding.fetchResult

def Safe (a : Invocation p) (z : ResultState) :=
  Fetches a z ∧
    ChildrenSafe p.table p.label a.config z.calls ∧
    Preserved p.plan.ordinary a.boot.native z.machine ∧
    ∀ e ∈ observations p.plan.link z.journey a.config, e.Within p.plan.layout.observed

def Bounded (a : Invocation p) (z : ResultState) :=
  ∃ n, Charge p.plan p.label a.config z.children n ∧
    charged p.plan.link a.config n ≤ instructionBudget p.plan a.config

def Concurrent (a : Invocation p) (z : ResultState) :=
  ∀ e ∈ observations p.plan.link z.journey a.config, e.Within p.plan.layout.observed

def NoOS (a : Invocation p) (z : ResultState) :=
  NativeEffects a.boot.native z.machine

def initRequirements : Discv5.Baseline.Requirements where
  image := archiveBytes
  reference := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Agrees a z
  abi := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Returns a z
  memorySafety := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Safe a z
  termination := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Bounded a z
  concurrency := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Safe a z ∧ Concurrent a z
  publicTrace := ∀ p (a b : Invocation p), PublicCall a b →
    ∃ u v, Ran a u ∧ Ran b v ∧ transcript a u = transcript b v
  disclosure := ∀ p (a b : Invocation p), PublicCall a b →
    ∃ u v, Ran a u ∧ Ran b v ∧ Agrees a u ∧ Agrees b v ∧ SameOutput a b u v
  timing := ∀ p (a b : Invocation p) (cost : Transcript → Nat), PublicCall a b →
    ∃ u v, Ran a u ∧ Ran b v ∧ cost (transcript a u) = cost (transcript b v)
  effects := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Agrees a z ∧ NoOS a z

end Discv5.Init.RISCV64

namespace RISCV64.discv5_init

abbrev requirements := Discv5.Init.RISCV64.initRequirements

end RISCV64.discv5_init
