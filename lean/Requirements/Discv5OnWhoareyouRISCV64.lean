import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.WhoJourneyFetchRISCV64
import ImportedProofs.Secp256k1Sign.WhoJourneyCostRISCV64
import ImportedProofs.Secp256k1Sign.WhoJourneySafetyRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite NativeEffects)
open Discv5.RecordChange.RISCV64 (WrapperReturnABI)
set_option maxRecDepth 54000
set_option maxHeartbeats 5500000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

/-- Shared loader choices for two runs. -/
structure Parameters where
  layout : TranslatedMemory
  ordinary : Addr → Prop
  plan : HandshakePlan
  code : Addr → Prop

/-- Each run has its own input, entry state, schedule and resource grants. -/
structure Invocation (p : Parameters) where
  runtime : Runtime p.layout p.ordinary
  input : Input
  schedule : CallSchedule p.plan
  resources : Resources runtime p.plan input p.code

variable {p : Parameters}

structure SamePublic (a b : Invocation p) : Prop where
  inputs : Public a.input b.input
  common : Common a.runtime b.runtime

def Ran (a : Invocation p) (z : Journey) :=
  Performed a.runtime p.plan a.input p.code z

def Agrees (a : Invocation p) (z : Journey) :=
  ReturnedBytes a.input p.code (z.out a.runtime p.plan a.input)

def Returns (a : Invocation p) (z : Journey) :=
  WrapperReturnABI a.runtime.initial (z.out a.runtime p.plan a.input)

noncomputable def trace (a : Invocation p) (z : Journey) :=
  z.observations a.runtime p.plan a.input

def Released (a b : Invocation p) (u v : Journey) :=
  u.releases v p.plan a.input b.input p.code

def Safe (a : Invocation p) (z : Journey) :=
  Fetches a.runtime (path (route a.input)) (z.localEvents a.runtime p.plan a.input) ∧
    z.children a.runtime p.plan a.input p.code ∧
    InScope p.layout (z.localEvents a.runtime p.plan a.input)

def Bounded (a : Invocation p) (z : Journey) :=
  z.budget a.runtime p.plan a.input p.code

def Concurrent (a : Invocation p) (z : Journey) :=
  ∀ peer : PeerWrite p.layout p.ordinary, ∀ e ∈ (z.localEvents a.runtime p.plan a.input).flatten,
    e.Within (fun q => p.layout.backing q ≠ peer.physical)

def NoOS (a : Invocation p) (z : Journey) :=
  ∃ n, Running a.runtime n (z.out a.runtime p.plan a.input) ∧ NativeEffects a.runtime.entered n

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes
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

end Discv5.OnWhoareyou.RISCV64

namespace RISCV64.discv5_on_whoareyou

abbrev requirements := Discv5.OnWhoareyou.RISCV64.requirements

end RISCV64.discv5_on_whoareyou
