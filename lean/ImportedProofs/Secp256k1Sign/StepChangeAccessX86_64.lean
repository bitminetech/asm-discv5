import ImportedProofs.Secp256k1Sign.StepChangeHostX86_64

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

structure StepAccess (p : Parameters) (cpu : Cpu) (W : Address → Prop) where
  secret : Vector UInt8 32
  scalar : Fn
  nonzero : scalar.val ≠ 0
  aligned : (rootPtr cpu).toNat % 8 = 0
  extent : p.capacity = p.actual
  cursor : p.used % 8 = 0
  copy : Copy.X86_64.Grants
  live : Address → Prop
  keep : Address → Prop
  host : StepHost p.link p.build copy p.emit cpu p.input p.request secret scalar live keep p.buffer p.actual p.capacity p.used
  text : ∀ data, TextLoans (host.ticket data)
  rights : FrameRights host.provision.scope (addresses cpu)
  separate : ∀ q, host.provision.scope.shared q → ¬host.provision.scope.exclusive q
  grants : FrameRights (accessScope copy) (addresses cpu)
  executable : host.provision.exec = copy.executable
  retain : ∀ data q, W q → StepByte (host.ticket data) q

variable {p : Parameters} {cpu : Cpu} {W : Address → Prop}

def StepAccess.invocation (h : StepAccess p cpu W)
    (input : EventData cpu.mem.read (cpu.mem.readSize .q) cpu.regs.rsi p.request) :
    Invocation p :=
  ⟨cpu,h.secret,h.scalar,h.nonzero,h.aligned,h.extent,h.cursor,h.copy,h.live,h.keep,
    h.host.ticket input,h.host.loans input,h.text input,h.rights,h.separate,h.grants,h.executable⟩

theorem StepAccess.run (h : StepAccess p cpu W)
    (input : EventData cpu.mem.read (cpu.mem.readSize .q) cpu.regs.rsi p.request) :
    let a := h.invocation input
    ∃ z, Ran a z ∧ Agrees a z ∧ ∀ q, W q →
      (returnedState z.last).mem.read q = cpu.mem.read q := by
  let a := h.invocation input
  obtain ⟨z,run,agreement⟩ := a.run
  refine ⟨z,run,agreement,?_⟩
  intro q hq
  rw [run.returns.memory]
  exact Transaction.step_frame a.setter run (h.retain input q hq)

end Discv5.RecordChange.X86_64
