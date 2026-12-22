import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.DatagramEffectsRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite VirtualState)
open Discv5.RecordChange.RISCV64 (WrapperReturnABI)

set_option maxRecDepth 54000
set_option maxHeartbeats 5500000

structure Parameters where
  buffers : Buffers
  layout : TranslatedMemory
  ordinary : Addr → Prop
  moves : Copy.RISCV64.Placement
  place : Bucket.RISCV64.Placement
  decoder : Decoder

structure Invocation (p : Parameters) where
  input : Input
  runtime : Runtime p.layout p.ordinary
  ticket : Ticket runtime p.moves p.decoder p.place p.buffers input

variable {p : Parameters}

def SamePublic (a b : Invocation p) := Comparable a.ticket b.ticket

abbrev Suffix := List Access

def Ran (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  z.through.ran z.child z.out z.final rest

def Returns (a : Invocation p) (z : Journey a.ticket) :=
  WrapperReturnABI a.runtime.initial z.final ∧ VirtualState p.layout z.out z.final

def MovesBounded (a : Invocation p) (z : Journey a.ticket) :=
  z.xs.length = 226 ∧ z.ys.length = 7 * a.input.packet.size + 2

noncomputable def accesses (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  z.through.localEvents ++ rest

def Safe (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  Checks z.through ∧ Agrees z.through z.child z.final ∧
  contained p.layout (accesses a z rest)

def Bounded (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  MovesBounded a z ∧ Checks z.through ∧
  z.through.blocks ++ afterCall (route a.input).destination = path (route a.input) ∧
  localSteps a.runtime.link (route a.input) ≤ 77 ∧
  Logged z.through z.child z.out z.final rest ∧
  Agrees z.through z.child z.final

def Concurrent (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  ∀ peer : PeerWrite p.layout p.ordinary, ∀ e ∈ accesses a z rest,
    e.Within (fun q => p.layout.backing q ≠ peer.physical)

def Effects (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) :=
  Agrees z.through z.child z.final ∧
  Logged z.through z.child z.out z.final rest ∧ DirectEffects z.through z.child z.out

def Together (a b : Invocation p) (u : Journey a.ticket) (v : Journey b.ticket) (rest : Suffix) :=
  Ran a u rest ∧ Ran b v rest ∧ Twin u v ∧
  u.through.trace rest = v.through.trace rest ∧
  Agrees u.through u.child u.final ∧ Agrees v.through v.child v.final

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes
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

end Discv5.OnDatagram.RISCV64

namespace RISCV64.discv5_on_datagram

abbrev requirements := Discv5.OnDatagram.RISCV64.requirements

end RISCV64.discv5_on_datagram
