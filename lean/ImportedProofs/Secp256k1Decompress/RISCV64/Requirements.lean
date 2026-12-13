import ImportedProofs.Secp256k1Decompress.RISCV64.WrapperPublic
import ImportedProofs.Secp256k1Decompress.RISCV64.UserReplay
import ImportedProofs.Discv5ReseedRISCV64.Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (AccessEvent CallAccess EnvironmentAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace only_fetch)

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  entry : CallableEntry cpu
  layout : TranslatedMemory
  ordinary : Addr → Prop
  machine : RegisterMachine
  covered : ∀ p, layout.observed p ↔ (scope cpu).protected p
  platform : PeerPlatform layout ordinary machine cpu
  view : VirtualState layout machine cpu

def Environment {base : Addr} (c : Call base) := Nat → Option (PeerWrite c.layout c.ordinary)

def peers {base : Addr} {c : Call base} (env : Environment c) (count : Nat) :=
  (List.range count).map env

def peerAccess {base : Addr} {c : Call base} (env : Environment c) (i : Nat) : AccessEvent where
  reads := fun _ => False
  writes := fun p => ∃ write, env i = some write ∧ c.layout.backing p = write.physical
  releases := fun _ => False
  changesProtection := fun _ => False

theorem peer_permitted {base : Addr} {c : Call base} (env : Environment c) (i : Nat) :
    EnvironmentAccess (scope c.cpu) (peerAccess env i) := by
  refine ⟨fun _ _ h => h, ?_, fun _ _ h => h, fun _ _ h => h⟩
  rintro p held ⟨write, _, overlaps⟩
  exact write.apart p ((c.covered p).mpr held) overlaps

def NativeRun {base : Addr} (c : Call base) (env : Environment c) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final instructions, UserPeerTrace c.layout c.ordinary c.machine (peers env events.length) events instructions final ∧
    VirtualState c.layout final out ∧ SystemRegistersAgree c.machine final ∧
    RAMFrame c.ordinary c.machine final ∧ SamePermission c.cpu out ∧ out.pc = c.cpu.reg 1 ∧
    (∀ step ∈ events, ∀ width, Access.fetch (c.cpu.reg 1) width ∉ step)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun c => scope c.cpu
  accesses e := (e.flatMap nativeObservation).map memoryEvent
  environmentAccess env tick _ := peerAccess env tick
  permittedEnvironment env tick _ := peer_permitted env tick
  result := fun c out => Result c.cpu out
  stepBound _ := stepBound
  scheduled := NativeRun
  costed := fun c env _ events out cost => NativeRun c env events out ∧ cost = events.length
  samePublic := fun s t => SamePublic s.cpu t.cpu

end Discv5.Imported.Secp256k1Decompress.RISCV64

namespace RISCV64.crypto_secp256k1_decompress

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Discv5.Imported.Secp256k1Decompress.RISCV64.specification.requirements

end RISCV64.crypto_secp256k1_decompress
