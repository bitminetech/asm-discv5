import ImportedProofs.Secp256k1Sign.StepChangeHostARM64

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

structure StepAccess (p : Parameters) (cpu : State) (W : Address → Prop) where
  secret : Vector UInt8 32
  scalar : Fn
  nonzero : scalar.val ≠ 0
  aligned : (rootPtr cpu).toNat % 8 = 0
  extent : p.capacity = p.actual
  cursor : p.used % 8 = 0
  live : Address → Prop
  keep : Address → Prop
  host : StepHost p.link p.build cpu p.input p.request secret scalar live keep p.buffer p.actual p.capacity p.used
  text : ∀ data, TextLoans (host.ticket data)
  rights : FrameRights host.provision.scope (addresses cpu)
  separate : ∀ q, host.provision.scope.shared q → ¬host.provision.scope.exclusive q
  retain : ∀ data q, W q → StepByte (host.ticket data) q

variable {p : Parameters} {cpu : State} {W : Address → Prop}

def StepAccess.invocation (h : StepAccess p cpu W)
    (input : EventData cpu.mem.read8 cpu.mem.read64 (cpu.readReg64 .x1) p.request) :
    Invocation p :=
  ⟨cpu,h.secret,h.scalar,h.nonzero,h.aligned,h.extent,h.cursor,h.live,h.keep,
    h.host.ticket input,h.host.loans input,h.text input,h.rights,h.separate⟩

theorem StepAccess.run (h : StepAccess p cpu W)
    (input : EventData cpu.mem.read8 cpu.mem.read64 (cpu.readReg64 .x1) p.request) :
    let a := h.invocation input
    ∃ z, Ran a z ∧ Agrees a z ∧ ∀ q, W q →
      (returnedState z.last).mem.read8 q = cpu.mem.read8 q := by
  let a := h.invocation input
  obtain ⟨z,run,agreement⟩ := a.run
  refine ⟨z,run,agreement,?_⟩
  intro q hq
  rw [run.returns.memory]
  exact Transaction.step_frame a.setter run (h.retain input q hq)

end Discv5.RecordChange.ARM64
