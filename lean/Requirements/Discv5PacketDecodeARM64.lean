import ImportedProofs.Discv5PacketDecode.ARM64.Effects
import Proofs.Baseline

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (BorrowScope CallAccess DataRace Region)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open EthLibPacket.Networking.Discv5 (NodeId)

structure Invocation where
  wrapper : Addr
  copy : Addr
  ctr : Addr
  loadBE : Addr
  calls : CallWords
  cpu : State
  packet : ByteList
  nodeId : NodeId
  entry : Entry wrapper copy ctr loadBE calls cpu packet nodeId
  copyPlaced : (⟨copy, 48⟩ : Region).Disjoint (imageRegion wrapper)
  loadBEPlaced : (⟨loadBE, 32⟩ : Region).Disjoint (imageRegion wrapper)

def Invocation.scope (c : Invocation) : BorrowScope :=
  Discv5.PacketDecode.ARM64.scope c.wrapper c.copy c.ctr c.loadBE c.cpu c.packet.size

abbrev Invocation.Environment (c : Invocation) := BorrowEnvironment c.scope (fun _ => True)

def Invocation.reference (c : Invocation) : Option Header := Discv5.PacketDecode.reference c.nodeId c.packet.bytes

def Invocation.Scheduled (c : Invocation) (env : c.Environment) (tick : Nat)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt c.wrapper c.copy c.ctr c.loadBE c.calls) env tick c.cpu events out

def Invocation.Result (c : Invocation) (out : State) : Prop := ScheduledResult c.cpu out c.reference

def Invocation.ABI (c : Invocation) (out : State) : Prop :=
  out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧ out.status = .Running ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)) ∧
    RegisterFrame platformReserved c.cpu out

/-- The packet and discovery node identifier are public, as are the caller's buffer
addresses, stack pointer, continuation, and the linked code geometry. -/
def SamePublic (a b : Invocation) : Prop :=
  a.wrapper = b.wrapper ∧ a.copy = b.copy ∧ a.ctr = b.ctr ∧ a.loadBE = b.loadBE ∧
    a.calls = b.calls ∧ a.packet = b.packet ∧ a.nodeId = b.nodeId ∧ SameInput a.cpu b.cpu

def protocolImage : Nat × List UInt8 :=
  (protocolOffset.toNat, protocolBytes.map (UInt8.ofNat ∘ BitVec.toNat))

/-- A timing cost can depend on an architecturally observed instruction, control transfer,
stack pointer, or memory access. -/
def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image (words objectCalls)
  reference := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out
  abi := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.ABI out
  memorySafety := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      (∀ e ∈ events, CallAccess c.scope (observedAccessEvent e)) ∧
      (∀ p, c.scope.protected p → ¬c.scope.exclusive p → out.mem.cells p = c.cpu.mem.cells p)
  termination := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ events.length ≤ decodeBudget c.packet ∧ c.ABI out
  concurrency := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      ∀ e ∈ events, ∀ step cpu, ¬DataRace (observedAccessEvent e) (env.event step cpu)
  publicTrace := ∀ (a b : Invocation) (envA : a.Environment) (envB : b.Environment) tickA tickB,
    SamePublic a b → ∃ outA outB events, a.Scheduled envA tickA events outA ∧ b.Scheduled envB tickB events outB ∧
      outA.pc = a.cpu.readReg64 .lr ∧ outB.pc = b.cpu.readReg64 .lr
  disclosure := ∀ (a b : Invocation) (envA : a.Environment) (envB : b.Environment) tickA tickB,
    SamePublic a b → ∃ outA outB events, a.Scheduled envA tickA events outA ∧ b.Scheduled envB tickB events outB ∧
      a.Result outA ∧ b.Result outB ∧ outA.readReg64 .x0 = outB.readReg64 .x0 ∧ a.reference = b.reference
  timing := ∀ (a b : Invocation) (envA : a.Environment) (envB : b.Environment) tickA tickB
    (cost : InstructionObservation → Nat), SamePublic a b → ∃ outA outB eventsA eventsB,
      a.Scheduled envA tickA eventsA outA ∧ b.Scheduled envB tickB eventsB outB ∧
      (eventsA.map cost).sum = (eventsB.map cost).sum
  effects := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      (∀ e ∈ events, (∀ p, ¬(observedAccessEvent e).releases p) ∧
        (∀ p, ¬(observedAccessEvent e).changesProtection p)) ∧
      ∀ final trace, Completed c.wrapper c.copy c.ctr c.loadBE c.calls c.cpu final trace →
        GlobalTail final = GlobalTail c.cpu ∧
        (∀ p, final.mem.perm p = c.cpu.mem.perm p) ∧
        ∀ p, ¬(headerBuffer c.cpu).Contains p → ¬(stackBuffer c.cpu).Contains p → final.mem.cells p = c.cpu.mem.cells p

end Discv5.PacketDecode.ARM64

namespace ARM64.discv5_packet_decode

abbrev requirements := Discv5.PacketDecode.ARM64.requirements

end ARM64.discv5_packet_decode
