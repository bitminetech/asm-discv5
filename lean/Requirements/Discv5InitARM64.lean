import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.InitChildrenARM64
import ImportedProofs.Secp256k1Sign.InitCostARM64
import ImportedProofs.Secp256k1Sign.InitInstalledARM64
import ImportedProofs.Secp256k1Sign.InitReportARM64
import ImportedProofs.Secp256k1Sign.InitScopeARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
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

/-- The configuration belongs to each execution. The loader fixes the image,
frame addresses and child placements for both runs. -/
structure Invocation (p : Parameters) where
  config : Config
  cpu : State
  access : Resources p.table p.label cpu config
  text : TextLoans p.table p.label cpu config
  scope : BorrowScope
  rights : FrameRights scope p.frame
  code : Installed p.plan.link p.frame.base cpu

variable {p : Parameters}

structure ResultState where
  journey : Journey
  children : ChildTrace

def ResultState.out (z : ResultState) := returned (z.journey .exit)

def Ran (a : Invocation p) (z : ResultState) :=
  Recorded p.table p.label a.cpu a.config z.journey z.children

def Agrees (a : Invocation p) (z : ResultState) :=
  Effect a.config (z.out.readReg64 .x0) (resultBytes a.cpu a.cpu) (resultBytes a.cpu z.out)

def Returns (a : Invocation p) (z : ResultState) :=
  RecordBuild.ARM64.Returned a.cpu z.out ∧
    z.out.mem = (z.journey .exit).mem

structure PublicCall (a b : Invocation p) : Prop where
  config : Public a.config b.config
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr
  prior : Agree (resultBytes a.cpu a.cpu) (resultBytes b.cpu b.cpu)

def SameOutput (a b : Invocation p) (u v : ResultState) :=
  u.out.readReg64 .x0 = v.out.readReg64 .x0 ∧
    Agree (resultBytes a.cpu u.out) (resultBytes b.cpu v.out)

abbrev Transcript := List Block × List InstructionObservation × ChildTrace

def transcript (a : Invocation p) (z : ResultState) : Transcript :=
  (path (route a.config),observations p.plan.link z.journey a.config,z.children)

def Fetches (a : Invocation p) (z : ResultState) :=
  ∀ b ∈ path (route a.config), ∀ n op, (n,op) ∈ located p.plan.link b →
    let pc := p.frame.base + BitVec.ofNat 64 n
    pc.toNat % 4 = 0 ∧ (z.journey b).mem.canExec pc 4 = true ∧
      Arm64.decode ((z.journey b).mem.read32 pc) = some op

def Safe (a : Invocation p) (z : ResultState) :=
  Fetches a z ∧
    ChildrenSafe p.table p.label a.cpu a.config (z.journey .exit) z.children ∧
    RecordChange.ARM64.Protected a.scope (localEvents p.plan.link z.journey a.config)

def Bounded (a : Invocation p) (z : ResultState) :=
  charged p.plan.link a.config z.children ≤ instructionBudget p.plan a.cpu a.config

def Concurrent (a : Invocation p) (z : ResultState) :=
  ∀ e ∈ localEvents p.plan.link z.journey a.config,
    ∀ peer, EnvironmentAccess a.scope peer → ¬DataRace e peer

def NoOS (a : Invocation p) (z : ResultState) :=
  ∀ e ∈ localEvents p.plan.link z.journey a.config, (∀ q, ¬e.releases q) ∧ (∀ q, ¬e.changesProtection q)

def initRequirements : Discv5.Baseline.Requirements where
  image := archiveBytes false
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

end Discv5.Init.ARM64

namespace ARM64.discv5_init

abbrev requirements := Discv5.Init.ARM64.initRequirements

end ARM64.discv5_init
