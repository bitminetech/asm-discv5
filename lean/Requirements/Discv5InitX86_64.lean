import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.InitChildrenX86_64
import ImportedProofs.Secp256k1Sign.InitCostX86_64
import ImportedProofs.Secp256k1Sign.InitInstalledX86_64
import ImportedProofs.Secp256k1Sign.InitReportX86_64
import ImportedProofs.Secp256k1Sign.InitScopeX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeCanonicalX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (Event)
open Discv5.RecordChange.X86_64 (accessScope Accessible)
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
  cpu : Cpu
  access : Resources p.table p.label cpu config
  text : TextLoans p.table p.label cpu config
  grants : Copy.X86_64.Grants
  rights : FrameRights (accessScope grants) p.frame
  code : Installed p.plan.link grants.executable p.frame.base cpu

variable {p : Parameters}

structure ResultState where
  journey : Journey
  children : ChildTrace

def ResultState.out (z : ResultState) := returned (z.journey .exit)

def Ran (a : Invocation p) (z : ResultState) :=
  Recorded p.table p.label a.cpu a.config z.journey z.children

def Agrees (a : Invocation p) (z : ResultState) :=
  Effect a.config (z.out.regs.rax) (resultBytes a.cpu a.cpu) (resultBytes a.cpu z.out)

def Returns (a : Invocation p) (z : ResultState) :=
  IDVerify.X86_64.CallerABI.Returned a.cpu (z.journey .exit) z.out ∧
    z.out.mem = (z.journey .exit).mem

structure PublicCall (a b : Invocation p) : Prop where
  config : Public a.config b.config
  prior : Agree (resultBytes a.cpu a.cpu) (resultBytes b.cpu b.cpu)

def SameOutput (a b : Invocation p) (u v : ResultState) :=
  u.out.regs.rax = v.out.regs.rax ∧
    Agree (resultBytes a.cpu u.out) (resultBytes b.cpu v.out)

abbrev Transcript := List Block × List Event × ChildTrace

def transcript (a : Invocation p) (z : ResultState) : Transcript :=
  (path (route a.config),observations p.plan.link z.journey a.config,z.children)

def Fetches (a : Invocation p) (z : ResultState) :=
  ∀ b ∈ path (route a.config), ∀ n op, (n,op) ∈ located p.plan.link b →
    let pc := p.frame.base + BitVec.ofNat 64 n
    (∀ k < op.len, let q := pc + BitVec.ofNat 64 k
      canonical q = true ∧ a.grants.executable q) ∧
      decodeChunk (readInstruction (z.journey b).mem pc op.len) = some op

def Safe (a : Invocation p) (z : ResultState) :=
  Fetches a z ∧
    ChildrenSafe p.table p.label a.cpu a.config (z.journey .exit) z.children ∧
    Accessible a.grants (localEvents p.plan.link z.journey a.config) ∧
    RecordChange.X86_64.Protected (accessScope a.grants) (localEvents p.plan.link z.journey a.config)

def Bounded (a : Invocation p) (z : ResultState) :=
  charged p.plan.link a.config z.children ≤ instructionBudget p.plan a.cpu a.config

def Concurrent (a : Invocation p) (z : ResultState) :=
  ∀ e ∈ localEvents p.plan.link z.journey a.config,
    ∀ peer, EnvironmentAccess (accessScope a.grants) peer → ¬DataRace e peer

def NoOS (a : Invocation p) (z : ResultState) :=
  ∀ e ∈ localEvents p.plan.link z.journey a.config, (∀ q, ¬e.releases q) ∧ (∀ q, ¬e.changesProtection q)

def initRequirements : Discv5.Baseline.Requirements where
  image := archiveBytes false false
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

end Discv5.Init.X86_64

namespace X86_64.discv5_init

abbrev requirements := Discv5.Init.X86_64.initRequirements

end X86_64.discv5_init
