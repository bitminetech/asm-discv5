import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.RecordChangeFollowingX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open X86
open Crypto.X86_64 (byteView)
open Discv5.IDSign.X86_64 (decodeChunk)

set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

/-- Public call parameters fixed by the loader and the enclosing step. -/
structure Parameters where
  link : LinkLayout
  build : Address
  emit : EmitRecord.X86_64.Grants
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
  cpu : Cpu
  secret : Vector UInt8 32
  scalar : Fn
  nonzero : scalar.val ≠ 0
  aligned : (rootPtr cpu).toNat % 8 = 0
  extent : p.capacity = p.actual
  cursor : p.used % 8 = 0
  copy : Copy.X86_64.Grants
  live : Address → Prop
  keep : Address → Prop
  ticket : Ticket p.link p.build copy p.emit cpu p.input p.request secret scalar live keep p.buffer p.actual p.capacity p.used
  setter : SetterAssets copy cpu p.input p.request secret live keep
  text : TextLoans ticket
  rights : FrameRights ticket.provision.scope (addresses cpu)
  separate : ∀ q, ticket.provision.scope.shared q → ¬ticket.provision.scope.exclusive q
  grants : FrameRights (accessScope copy) (addresses cpu)
  executable : ticket.provision.exec = copy.executable

variable {p : Parameters}

structure ResultState where
  last : Cpu
  states : Journey Cpu
  children : ChildTrace

def Ran (a : Invocation p) (z : ResultState) :=
  Transaction a.ticket z.last z.states z.children

def Agrees (a : Invocation p) (z : ResultState) :=
  Effect p.input p.request a.secret a.scalar (byteView a.cpu.mem) (byteView (returnedState z.last).mem)
    (rootPtr a.cpu) p.buffer p.capacity p.used

def Returns (a : Invocation p) (z : ResultState) :=
  SafeExit a.cpu z.last

def steps (a : Invocation p) := path p.request.endpoint (route p.input p.request a.secret)

abbrev Trace := List Block × List (List Crypto.X86_64.Event) × ChildTrace

def trace (a : Invocation p) (z : ResultState) : Trace :=
  (steps a,observations z.states.atBlock (steps a),z.children)

def Public (a b : Invocation p) :=
  SameCall a.cpu b.cpu ∧ (addresses a.cpu).back = (addresses b.cpu).back ∧
    Release p.input p.request a.secret b.secret

def SameOutput (a b : Invocation p) (u v : ResultState) :=
  RecordChange.reference p.input a.scalar p.request.writes p.used =
    RecordChange.reference p.input b.scalar p.request.writes p.used ∧
  ∀ bytes, wire p.input p.request.writes a.secret = some bytes →
    (∀ j < 8, window (returnedState u.last).mem.read (p.buffer + 16) j =
      window (returnedState v.last).mem.read (p.buffer + 16) j) ∧
    ∀ j < EmitRecord.length bytes.size,
      window (returnedState u.last).mem.read (p.buffer + BitVec.ofNat 64 (24 + p.used)) j =
        window (returnedState v.last).mem.read (p.buffer + BitVec.ofNat 64 (24 + p.used)) j

def Fetches (a : Invocation p) (z : ResultState) :=
  ∀ b ∈ steps a, ∀ j op, (j,op) ∈ located b →
    let s := z.states.atBlock b
    let ip := a.cpu.rip + BitVec.ofNat 64 j
    (∀ k < op.len, let q := ip + BitVec.ofNat 64 k
      canonical q = true ∧ a.copy.executable q) ∧ Discv5.IDSign.X86_64.decodeChunk (readInstruction s.mem ip op.len) = some op

def Safe (a : Invocation p) (z : ResultState) :=
  Fetches a z ∧ ChildrenSafe a.ticket z.last z.children ∧
    Accessible a.copy (localEvents p.input p.request a.secret z.states) ∧
    Protected a.ticket.provision.scope (localEvents p.input p.request a.secret z.states)

def Bounded (a : Invocation p) (z : ResultState) :=
  charged p.input p.request a.secret z.children ≤ 16339 + signingBound p.link p.build a.cpu p.input p.request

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

end Discv5.RecordChange.X86_64

namespace X86_64.discv5_record_change

abbrev requirements := Discv5.RecordChange.X86_64.requirements

end X86_64.discv5_record_change
