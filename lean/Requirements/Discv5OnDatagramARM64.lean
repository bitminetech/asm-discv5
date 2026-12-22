import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.DatagramJointARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope DataRace EnvironmentAccess)

set_option maxRecDepth 54000
set_option maxHeartbeats 5500000

structure Parameters where
  buffers : Buffers
  link : LinkLayout
  decoder : Decoder

structure Invocation (p : Parameters) where
  input : Input
  cpu : Arm64.State
  ticket : Ticket p.link p.decoder p.buffers input cpu
  scope : BorrowScope
  rights : FrameRights scope cpu p.buffers

variable {p : Parameters}

def SamePublic (a b : Invocation p) := Comparable a.ticket b.ticket

abbrev Suffix := List InstructionObservation

def Ran (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  z.through.ran z.child z.final rest

def Returns (a : Invocation p) (z : Journey a.ticket) :=
  RecordBuild.ARM64.Returned a.cpu z.final

def MovesBounded (a : Invocation p) (z : Journey a.ticket) :=
  z.xs.length ≤ 164 ∧ z.ys.length ≤ 5 * a.input.packet.size + 4

def accesses (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  (z.through.localEvents ++ rest).map observedAccessEvent

def Safe (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  Checks z.through ∧ Agrees z.through z.child z.final ∧
  RecordChange.ARM64.Protected a.scope (accesses a z rest)

def Bounded (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  MovesBounded a z ∧ Checks z.through ∧
  z.through.blocks ++ afterCall (route a.input).destination = path (route a.input) ∧
  localSteps p.link (route a.input) ≤ 61 ∧
  (accesses a z rest).length ≤ 61 ∧
  Agrees z.through z.child z.final

def Concurrent (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  ∀ e ∈ accesses a z rest, ∀ peer, EnvironmentAccess a.scope peer → ¬DataRace e peer

def Effects (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  Agrees z.through z.child z.final ∧
  ∀ e ∈ accesses a z rest, (∀ q, ¬e.releases q) ∧ (∀ q, ¬e.changesProtection q)

def Together (a b : Invocation p) (u : Journey a.ticket) (v : Journey b.ticket) (rest : Suffix) :=
  Ran a u rest ∧ Ran b v rest ∧ Twin u v ∧
  u.through.trace rest = v.through.trace rest ∧
  Agrees u.through u.child u.final ∧ Agrees v.through v.child v.final

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes false false
  reference := ∀ p (a : Invocation p), ∃ z rest, Ran a z rest ∧ Agrees z.through z.child z.final
  abi := ∀ p (a : Invocation p), ∃ z rest, Ran a z rest ∧ Returns a z
  memorySafety := ∀ p (a : Invocation p), ∃ z rest, Ran a z rest ∧ Safe a z rest
  termination := ∀ p (a : Invocation p), ∃ z rest, Ran a z rest ∧ Bounded a z rest
  concurrency := ∀ p (a : Invocation p), ∃ z rest, Ran a z rest ∧ Safe a z rest ∧ Concurrent a z rest
  publicTrace := ∀ p (a b : Invocation p), SamePublic a b → ∃ u v rest, Together a b u v rest
  disclosure := ∀ p (a b : Invocation p), SamePublic a b →
    ∃ u v rest, Together a b u v rest ∧ u.child.map ChildTrace.handler = v.child.map ChildTrace.handler
  timing := ∀ p (a b : Invocation p) (cost : _ → Nat), SamePublic a b →
    ∃ u v rest, Together a b u v rest ∧ cost (u.through.trace rest) = cost (v.through.trace rest)
  effects := ∀ p (a : Invocation p), ∃ z rest, Ran a z rest ∧ Effects a z rest

end Discv5.OnDatagram.ARM64

namespace ARM64.discv5_on_datagram

abbrev requirements := Discv5.OnDatagram.ARM64.requirements

end ARM64.discv5_on_datagram
