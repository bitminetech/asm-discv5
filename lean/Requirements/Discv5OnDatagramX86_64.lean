import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.DatagramJointX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.Baseline (Authority)
open Discv5.RecordBuild.X86_64 (reported)
open Discv5.IDVerify.X86_64.CallerABI (Returned)
open Crypto.Baseline (BorrowScope DataRace EnvironmentAccess)

set_option maxRecDepth 54000
set_option maxHeartbeats 5500000

structure Parameters where
  buffers : Buffers
  link : LinkLayout
  decoder : PacketDecode.X86_64.Program

structure Invocation (p : Parameters) where
  input : Input
  cpu : X86.Cpu
  authority : Authority
  first : Copy.X86_64.Grants
  second : Copy.X86_64.Grants
  ticket : Ticket authority p.link p.decoder p.buffers input first second cpu
  scope : BorrowScope
  rights : FrameRights scope cpu p.buffers

variable {p : Parameters}

def SamePublic (a b : Invocation p) := Comparable a.ticket b.ticket

abbrev Suffix := List Crypto.X86_64.Event

def Ran (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  z.through.ran z.child z.final rest

def Returns (a : Invocation p) (z : Journey a.ticket) :=
  ∃ before, Returned a.cpu before z.final ∧ z.final.mem = before.mem

def MovesBounded (a : Invocation p) (z : Journey a.ticket) :=
  z.xs.length = 36 ∧ z.ys.length = a.input.packet.size + 4

def accesses (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  (z.through.localEvents ++ rest).map reported

def Safe (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  Checks z.through ∧ Agrees z.through z.child z.final ∧
  RecordChange.X86_64.Protected a.scope (accesses a z rest)

def Bounded (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  MovesBounded a z ∧ Checks z.through ∧
  z.through.blocks ++ afterCall (route a.input).destination = path (route a.input) ∧
  localSteps p.link (route a.input) ≤ 56 ∧
  (accesses a z rest).length ≤ 56 ∧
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
  image := archiveBytes false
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

end Discv5.OnDatagram.X86_64

namespace X86_64.discv5_on_datagram

abbrev requirements := Discv5.OnDatagram.X86_64.requirements

end X86_64.discv5_on_datagram
