import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.RecordChangeConfinedRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeCostRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory NativeEffects VirtualState SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

/-- Public call parameters fixed by the loader and the enclosing step. -/
structure Parameters where
  link : LinkLayout
  layout : TranslatedMemory
  copy : Copy.RISCV64.Placement
  bucket : Bucket.RISCV64.Placement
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
  runtime : Runtime p.layout p.copy.ordinary
  secret : Vector UInt8 32
  scalar : Fn
  nonzero : scalar.val ≠ 0
  aligned : (rootPtr runtime.initial).toNat % 8 = 0
  extent : p.capacity = p.actual
  cursor : p.used % 8 = 0
  caller : Caller p.link runtime p.bucket p.input p.request secret scalar p.buffer p.actual p.capacity p.used

variable {p : Parameters}

def Invocation.cpu (a : Invocation p) := a.runtime.initial

structure ResultState where
  last : CPU
  machine : RegisterMachine
  states : Journey CPU
  children : ChildTrace

def Ran (a : Invocation p) (z : ResultState) :=
  Execution p.link a.runtime p.bucket p.input p.request a.secret a.scalar p.buffer p.actual
    p.capacity p.used z.machine z.last z.states z.children

def Agrees (a : Invocation p) (z : ResultState) :=
  Effect p.input p.request a.secret a.scalar a.cpu.mem (returnedState z.last).mem
    (rootPtr a.cpu) p.buffer p.capacity p.used

def Returns (a : Invocation p) (z : ResultState) :=
  SafeExit a.cpu z.last ∧ VirtualState p.layout z.machine (returnedState z.last) ∧
    SystemRegistersAgree a.runtime.entered z.machine

def steps (a : Invocation p) := path p.request.endpoint (route p.input p.request a.secret)

abbrev Trace := List Block × List (List Access) × ChildTrace

def trace (a : Invocation p) (z : ResultState) : Trace :=
  (steps a,observations (addresses a.cpu) z.states.atBlock (steps a),z.children)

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

def Safe (a : Invocation p) (z : ResultState) :=
  CallerCode a.cpu.pc a.cpu ∧ Covered p.layout (localEvents a.runtime p.input p.request a.secret z.states) ∧
    ChildrenSafe a.runtime p.bucket p.input p.request p.actual z.children ∧
    RAMFrame p.copy.ordinary a.runtime.entered z.machine ∧ SamePermission a.cpu (returnedState z.last)

def Bounded (a : Invocation p) (z : ResultState) :=
  ∃ m live keep, ∃ d : Ticket p.link a.runtime p.bucket m p.input p.request a.secret a.scalar live keep
      p.buffer p.actual p.capacity p.used,
    Transaction d z.machine z.last z.states z.children ∧
    ∃ cost, SignCharge p.link d (builderTick p.request.endpoint
        (editedTick z.children.snapshot z.children.setter)) z.children.signing cost ∧
      charged p.input p.request a.secret z.children cost ≤
        50771 + budget p.link (Change.next p.input p.request.writes)

def Concurrent (a : Invocation p) (z : ResultState) :=
  ∀ e ∈ localEvents a.runtime p.input p.request a.secret z.states, e.Within p.layout.observed

def NoOS (a : Invocation p) (z : ResultState) :=
  NativeEffects a.runtime.entered z.machine

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes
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

end Discv5.RecordChange.RISCV64

namespace RISCV64.discv5_record_change

abbrev requirements := Discv5.RecordChange.RISCV64.requirements

end RISCV64.discv5_record_change
