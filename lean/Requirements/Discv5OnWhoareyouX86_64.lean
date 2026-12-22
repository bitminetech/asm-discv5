import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.WhoJourneyFetchX86_64
import ImportedProofs.Secp256k1Sign.WhoJourneyCostX86_64
import ImportedProofs.Secp256k1Sign.WhoJourneySafetyX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.RecordBuild.X86_64 (reported)
open Discv5.Baseline (Address)
open Crypto.Baseline (BorrowScope DataRace EnvironmentAccess)
set_option maxRecDepth 54000
set_option maxHeartbeats 5500000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

/-- Shared loader choices for two runs. -/
structure Parameters where
  link : LinkLayout
  plan : HandshakePlan
  code : Address → Prop

/-- Each run has its own input, entry state, schedule and resource grants. -/
structure Invocation (p : Parameters) where
  cpu : Cpu
  owner : KeyOwner
  input : Input
  schedule : CallSchedule p.plan
  resources : Resources p.link p.plan owner cpu input p.code
  text : TextAccess p.link cpu input p.code
  scope : BorrowScope
  rights : FrameRights scope cpu input
  exec : Address → Prop
  image : Installed p.link exec cpu.rip cpu
  loan : ∀ q, textByte cpu q → owner.scope.protected q ∧ ¬owner.key.writable q

variable {p : Parameters}

structure SamePublic (a b : Invocation p) : Prop where
  inputs : Public a.input b.input
  pc : a.cpu.rip = b.cpu.rip
  sp : a.cpu.regs.rsp = b.cpu.regs.rsp

def Ran (a : Invocation p) (z : Journey) :=
  Performed p.link p.plan a.owner a.cpu a.input p.code z

def Agrees (a : Invocation p) (z : Journey) :=
  Correct a.input (scanLoan a.input.layout p.code) (byteView (leaveSite p.link (z.returnSite p.link a.input)).mem)

def Returns (a : Invocation p) (z : Journey) :=
  IDVerify.X86_64.CallerABI.Returned a.cpu (z.returnSite p.link a.input) (leaveSite p.link (z.returnSite p.link a.input))

noncomputable def trace (a : Invocation p) (z : Journey) :=
  z.observations p.link a.cpu a.input

def Released (a b : Invocation p) (u v : Journey) :=
  u.releases v p.link a.input b.input p.code

def accesses (a : Invocation p) (z : Journey) :=
  (z.localEvents p.link a.cpu a.input).flatten.map reported

def Safe (a : Invocation p) (z : Journey) :=
  Fetches p.link a.exec a.cpu a.input z ∧
    z.children p.link p.plan a.owner a.cpu a.input p.code ∧
    RecordChange.X86_64.Protected a.scope (accesses a z)

def Bounded (a : Invocation p) (z : Journey) :=
  z.budget p.link p.plan a.cpu a.input p.code

def Concurrent (a : Invocation p) (z : Journey) :=
  ∀ e ∈ accesses a z, ∀ peer, EnvironmentAccess a.scope peer → ¬DataRace e peer

def NoOS (a : Invocation p) (z : Journey) :=
  ∀ e ∈ accesses a z, (∀ q, ¬e.releases q) ∧ (∀ q, ¬e.changesProtection q)

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes false
  reference := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Agrees a z
  abi := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Returns a z
  memorySafety := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Safe a z
  termination := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Bounded a z
  concurrency := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Safe a z ∧ Concurrent a z
  publicTrace := ∀ p (a b : Invocation p), SamePublic a b →
    ∃ u v, Ran a u ∧ Ran b v ∧ trace a u = trace b v
  disclosure := ∀ p (a b : Invocation p), SamePublic a b →
    ∃ u v, Ran a u ∧ Ran b v ∧ Agrees a u ∧ Agrees b v ∧ Released a b u v
  timing := ∀ p (a b : Invocation p) (cost : _ → Nat), SamePublic a b →
    ∃ u v, Ran a u ∧ Ran b v ∧ cost (trace a u) = cost (trace b v)
  effects := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Agrees a z ∧ NoOS a z

end Discv5.OnWhoareyou.X86_64

namespace X86_64.discv5_on_whoareyou

abbrev requirements := Discv5.OnWhoareyou.X86_64.requirements

end X86_64.discv5_on_whoareyou
