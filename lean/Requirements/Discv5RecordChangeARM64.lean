import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.RecordChangeFollowingARM64

namespace Discv5.RecordChange.ARM64

open Discv5.Baseline (Address)
open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

/-- Public call parameters fixed by the loader and the enclosing step. -/
structure Parameters where
  link : LinkLayout
  build : Address
  input : Input
  request : Request
  buffer : Address
  actual : Nat
  capacity : Nat
  used : Nat

/-- The caller supplies a validated event and an initialized state. The loader
supplies stable text and loans for the exact nested calls. Each invocation
has its own private key, scratch contents, stack and permitted schedule. -/
structure Invocation (p : Parameters) where
  cpu : State
  secret : Vector UInt8 32
  scalar : Fn
  nonzero : scalar.val ≠ 0
  aligned : (rootPtr cpu).toNat % 8 = 0
  extent : p.capacity = p.actual
  cursor : p.used % 8 = 0
  live : Address → Prop
  keep : Address → Prop
  ticket : Ticket p.link p.build cpu p.input p.request secret scalar live keep p.buffer p.actual p.capacity p.used
  setter : SetterAssets cpu p.input p.request secret live keep
  text : TextLoans ticket
  rights : FrameRights ticket.provision.scope (addresses cpu)
  separate : ∀ q, ticket.provision.scope.shared q → ¬ticket.provision.scope.exclusive q

variable {p : Parameters}

structure ResultState where
  last : State
  states : Journey State
  children : ChildTrace

def Ran (a : Invocation p) (z : ResultState) :=
  Transaction a.ticket z.last z.states z.children

def Agrees (a : Invocation p) (z : ResultState) :=
  Effect p.input p.request a.secret a.scalar a.cpu.mem (returnedState z.last).mem
    (rootPtr a.cpu) p.buffer p.capacity p.used

def Returns (a : Invocation p) (z : ResultState) :=
  SafeExit a.cpu z.last p.input p.request a.secret

def steps (a : Invocation p) := path p.request.endpoint (route p.input p.request a.secret)

abbrev Trace := List Block × List (List InstructionObservation) × ChildTrace

def trace (a : Invocation p) (z : ResultState) : Trace :=
  (steps a,observations z.states.atBlock (steps a),z.children)

def Public (a b : Invocation p) :=
  SameCall a.cpu b.cpu ∧ (addresses a.cpu).back = (addresses b.cpu).back ∧
    Release p.input p.request a.secret b.secret

def SameOutput (a b : Invocation p) (u v : ResultState) :=
  RecordChange.reference p.input a.scalar p.request.writes p.used =
    RecordChange.reference p.input b.scalar p.request.writes p.used ∧
  ∀ bytes, wire p.input p.request.writes a.secret = some bytes →
    (∀ j < 8, window (returnedState u.last).mem.read8 (p.buffer + 16) j =
      window (returnedState v.last).mem.read8 (p.buffer + 16) j) ∧
    ∀ j < EmitRecord.length bytes.size,
      window (returnedState u.last).mem.read8 (p.buffer + BitVec.ofNat 64 (24 + p.used)) j =
        window (returnedState v.last).mem.read8 (p.buffer + BitVec.ofNat 64 (24 + p.used)) j

def Fetches (a : Invocation p) (z : ResultState) :=
  ∀ b ∈ steps a, ∀ j op, (j,op) ∈ located b →
    let s := z.states.atBlock b
    let ip := a.cpu.pc + BitVec.ofNat 64 j
    ip.toNat % 4 = 0 ∧ s.mem.canExec ip 4 = true ∧ Arm64.decode (s.mem.read32 ip) = some op

def Safe (a : Invocation p) (z : ResultState) :=
  Fetches a z ∧ ChildrenSafe a.ticket z.last z.children ∧
    Protected a.ticket.provision.scope (localEvents p.input p.request a.secret z.states)

def Bounded (a : Invocation p) (z : ResultState) :=
  charged p.input p.request a.secret z.children ≤ 17290 + signingBound p.link p.build a.cpu p.input p.request

def Concurrent (a : Invocation p) (z : ResultState) :=
  ∀ e ∈ localEvents p.input p.request a.secret z.states,
    ∀ peer, Crypto.Baseline.EnvironmentAccess a.ticket.provision.scope peer → ¬Crypto.Baseline.DataRace e peer

def NoOS (a : Invocation p) (z : ResultState) :=
  ∀ e ∈ localEvents p.input p.request a.secret z.states, (∀ q, ¬e.releases q) ∧ (∀ q, ¬e.changesProtection q)

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes false
  reference := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Agrees a z
  abi := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Returns a z
  memorySafety := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Safe a z
  termination := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Bounded a z
  concurrency := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Safe a z ∧ Concurrent a z
  publicTrace := ∀ p (a b : Invocation p), Public a b →
    ∃ u v, Ran a u ∧ Ran b v ∧ trace a u = trace b v
  disclosure := ∀ p (a b : Invocation p), Public a b →
    ∃ u v, Ran a u ∧ Ran b v ∧ Agrees a u ∧ Agrees b v ∧ SameOutput a b u v
  timing := ∀ p (a b : Invocation p) (cost : Trace → Nat), Public a b →
    ∃ u v, Ran a u ∧ Ran b v ∧ cost (trace a u) = cost (trace b v)
  effects := ∀ p (a : Invocation p), ∃ z, Ran a z ∧ Agrees a z ∧ NoOS a z

end Discv5.RecordChange.ARM64

namespace ARM64.discv5_record_change

abbrev requirements := Discv5.RecordChange.ARM64.requirements

end ARM64.discv5_record_change
