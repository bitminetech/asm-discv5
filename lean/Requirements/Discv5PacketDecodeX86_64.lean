import ImportedProofs.Discv5PacketDecode.X86_64.Budget
import ImportedProofs.Discv5PacketDecode.X86_64.PublicInput
import Proofs.Baseline

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (platformState)
open EthLibPacket.Networking.Discv5 (NodeId)

structure Invocation where
  program : Program
  authority : Authority
  cpu : Cpu
  packet : ByteList
  nodeId : NodeId
  entry : Entry program authority cpu packet nodeId

def Invocation.scope (c : Invocation) : BorrowScope := c.program.scope c.cpu c.packet.size

abbrev Invocation.Environment (c : Invocation) := Crypto.X86_64.Environment c.scope

def Invocation.reference (c : Invocation) : Option Header := Discv5.PacketDecode.reference c.nodeId c.packet.bytes

def Invocation.Scheduled (c : Invocation) (env : c.Environment) (tick : Nat) (events : List NativeEvent)
    (out : Cpu) : Prop :=
  NativeSchedule c.program c.authority env tick c.cpu events out

def Invocation.Result (c : Invocation) (out : Cpu) : Prop := DecodeResult c.program c.cpu out c.packet c.reference

def Invocation.ABI (c : Invocation) (out : Cpu) : Prop :=
  Returned c.cpu out c.reference.isSome ∧ platformState out = platformState c.cpu

/-- Public data consists of the linked code geometry, packet and node ID, caller buffer
addresses, entry stack pointer and continuation. -/
def SamePublic (a b : Invocation) : Prop :=
  a.program = b.program ∧ a.packet = b.packet ∧ a.nodeId = b.nodeId ∧ SameInput a.cpu b.cpu

def protocolImage : Nat × List UInt8 := (protocolOffset, protocolBytes)

def requirements : Discv5.Baseline.Requirements where
  image := archiveTemplate.toList
  reference := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out
  abi := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.ABI out
  memorySafety := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      (∀ e ∈ events, CallAccess c.scope (e.accesses c.program)) ∧
      (∀ x, c.scope.protected x → ¬c.scope.exclusive x → out.mem.read x = c.cpu.mem.read x)
  termination := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ events.length ≤ decodeBudget c.packet ∧ c.ABI out
  concurrency := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      ∀ e ∈ events, ∀ step cpu, ¬DataRace (e.accesses c.program) (env.event step cpu)
  publicTrace := ∀ (a b : Invocation) (envA : a.Environment) (envB : b.Environment) tickA tickB,
    SamePublic a b → ∃ outA outB events, a.Scheduled envA tickA events outA ∧ b.Scheduled envB tickB events outB ∧
      outA.rip = a.cpu.mem.readSize .q a.cpu.regs.rsp ∧ outB.rip = b.cpu.mem.readSize .q b.cpu.regs.rsp
  disclosure := ∀ (a b : Invocation) (envA : a.Environment) (envB : b.Environment) tickA tickB,
    SamePublic a b → ∃ outA outB events, a.Scheduled envA tickA events outA ∧ b.Scheduled envB tickB events outB ∧
      a.Result outA ∧ b.Result outB ∧ outA.regs.rax = outB.regs.rax ∧ a.reference = b.reference
  timing := ∀ (a b : Invocation) (envA : a.Environment) (envB : b.Environment) tickA tickB
    (cost : NativeEvent → Nat), SamePublic a b → ∃ outA outB eventsA eventsB,
      a.Scheduled envA tickA eventsA outA ∧ b.Scheduled envB tickB eventsB outB ∧
      (eventsA.map cost).sum = (eventsB.map cost).sum
  effects := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      (∀ e ∈ events, (∀ x, ¬(e.accesses c.program).releases x) ∧
        (∀ x, ¬(e.accesses c.program).changesProtection x)) ∧
      ∀ final trace, c.Scheduled (idle c.scope) tick trace final →
        platformState final = platformState c.cpu ∧
        ∀ x, ¬(headerRegion c.cpu).Contains x → ¬(stackRegion c.cpu).Contains x →
          final.mem.read x = c.cpu.mem.read x

end Discv5.PacketDecode.X86_64

namespace X86_64.discv5_packet_decode

abbrev requirements := Discv5.PacketDecode.X86_64.requirements

end X86_64.discv5_packet_decode
