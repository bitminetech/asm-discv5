import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.RecordSafetyRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.Baseline (BorrowScope Authority)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory SamePermission PeerWrite VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
attribute [local irreducible] reference signature wire

def idle (scope : BorrowScope) : MemorySchedule scope.protected :=
  ⟨fun _ u => u.mem,fun _ _ _ _ => rfl⟩

/-- The two Linux images use the same caller contract. The key, unused state,
stack bytes and peer history are independent in the two executions. -/
structure Invocation (l : LinkLayout) (layout : TranslatedMemory) (p : Placement) (x : Input) where
  cpu : CPU
  entered : RegisterMachine
  key : Vector UInt8 32
  scope : BorrowScope
  authority : Authority
  loaded : ∀ i : Fin (bytes l).length,
    cpu.mem.read8 (linkedAddress l + BitVec.ofNat 64 i.val) = (bytes l)[i.val].toBitVec
  resources : Resources layout p l cpu entered x key (idle scope) authority
  loans : Loans layout p l cpu scope
  exclusive : ∀ i < 2096, scope.exclusive (statePtr cpu + BitVec.ofNat 64 i)
  disjoint : ∀ q, scope.shared q → ¬scope.exclusive q

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input}

structure Invocation.Environment (c : Invocation l layout p x) where
  peers : Policy layout p
  memory : MemorySchedule c.scope.protected
  rights : ∀ n q, SamePermission q (q.write (memory.advance n q))

def Invocation.quiet (c : Invocation l layout p x) : c.Environment :=
  ⟨fun _ => none,idle c.scope,fun _ _ _ => rfl⟩

theorem Invocation.entry (c : Invocation l layout p x) (e : c.Environment) :
    Resources layout p l c.cpu c.entered x c.key e.memory c.authority :=
  {c.resources with boundary := {c.resources.boundary with rights := e.rights}}

def Invocation.Scheduled (c : Invocation l layout p x) (e : c.Environment) (tick : Nat)
    (v : CPU) (out : RegisterMachine) (trace : List Access) :=
  (∃ ts fields more obs, Observed layout p l c.cpu c.entered x c.key e.memory e.peers tick
    v out ts fields more obs ∧ trace = accesses l v ts fields more obs) ∧
  out.regs.get? .PC = some (c.cpu.reg 1) ∧ ∀ n, 0 < n → Access.fetch (c.cpu.reg 1) n ∉ trace

def Invocation.Published (c : Invocation l layout p x) (v : CPU) :=
  PublicationResult c.cpu.mem (exitState v).mem (statePtr c.cpu) ((exitState v).reg 10) x c.key

def layoutRequirements (l : LinkLayout) : Discv5.Baseline.Requirements where
  image := bytes l
  reference := ∀ layout p x (c : Invocation l layout p x) (e : c.Environment) tick,
    ∃ v out trace, c.Scheduled e tick v out trace ∧ c.Published v
  abi := ∀ layout p x (c : Invocation l layout p x) (e : c.Environment) tick,
    ∃ v out trace, c.Scheduled e tick v out trace ∧ VirtualState layout out (exitState v) ∧
      WrapperReturnABI c.cpu (exitState v) ∧ SystemRegistersAgree c.entered out
  memorySafety := ∀ layout p x (c : Invocation l layout p x) (e : c.Environment) tick,
    ∃ v out trace, c.Scheduled e tick v out trace ∧ Covered layout trace ∧ RAMFrame p.ordinary c.entered out ∧
      SamePermission c.cpu (exitState v) ∧ ∀ q, layout.observed q →
        ¬footprint (statePtr c.cpu) (workPtr c.cpu) q → (exitState v).mem.cells q = c.cpu.mem.cells q
  termination := ∀ layout p x (c : Invocation l layout p x) (e : c.Environment) tick,
    ∃ v out trace, c.Scheduled e tick v out trace ∧
      ∃ j last, ReturnPath layout p l c.cpu c.entered x c.key e.peers j v last out ∧
        j + (exitBlock l).length ≤ tick + budget l x
  concurrency := ∀ layout p x (c : Invocation l layout p x) (e : c.Environment) tick,
    ∃ v out trace, c.Scheduled e tick v out trace ∧ ∀ peer : PeerWrite layout p.ordinary,
      ∀ a ∈ trace, a.Within (fun address => layout.backing address ≠ peer.physical)
  publicTrace := ∀ layout p x (a b : Invocation l layout p x) (ea : a.Environment) (eb : b.Environment) ta tb,
    Public a.cpu b.cpu x a.key b.key →
    ∃ v w out next trace, a.Scheduled ea ta v out trace ∧ b.Scheduled eb tb w next trace
  disclosure := ∀ layout p x (c : Invocation l layout p x) (e : c.Environment) tick,
    ∃ v out trace, c.Scheduled e tick v out trace ∧ c.Published v ∧
      ((exitState v).reg 10 ≠ 0 → ∀ j < 2096,
        stateAt (exitState v).mem (statePtr c.cpu) j = stateAt c.cpu.mem (statePtr c.cpu) j)
  timing := ∀ layout p x (a b : Invocation l layout p x) (ea : a.Environment) (eb : b.Environment) ta tb
    (cost : List Access → Nat), Public a.cpu b.cpu x a.key b.key →
    ∃ v w out next left right, a.Scheduled ea ta v out left ∧ b.Scheduled eb tb w next right ∧
      cost left = cost right
  effects := ∀ layout p x (c : Invocation l layout p x) (e : c.Environment) tick,
    ∃ v out trace, c.Scheduled e tick v out trace ∧ NativeEffects c.entered out

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes
  reference := ∀ linked, (layoutRequirements linked).reference
  abi := ∀ linked, (layoutRequirements linked).abi
  memorySafety := ∀ linked, (layoutRequirements linked).memorySafety
  termination := ∀ linked, (layoutRequirements linked).termination
  concurrency := ∀ linked, (layoutRequirements linked).concurrency
  publicTrace := ∀ linked, (layoutRequirements linked).publicTrace
  disclosure := ∀ linked, (layoutRequirements linked).disclosure
  timing := ∀ linked, (layoutRequirements linked).timing
  effects := ∀ linked, (layoutRequirements linked).effects

end Discv5.RecordBuild.RISCV64

namespace RISCV64.discv5_record_build

abbrev requirements := Discv5.RecordBuild.RISCV64.requirements

end RISCV64.discv5_record_build
