import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentTermination
import Proofs.Baseline

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Crypto.Baseline (AccessEvent CallAccess DataRace)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure Invocation where
  layout : TranslatedMemory
  ordinary : Addr → Prop
  placement : Placement
  linked : LinkedImage
  initial : CPU
  start : RegisterMachine
  packet : ByteList
  header : Header
  key : AES128Key
  capacity : Nat
  entry : NativeEntry layout ordinary placement linked initial start packet header key capacity

def Invocation.reference (c : Invocation) := openMessage c.packet.bytes c.header c.key c.capacity

abbrev Invocation.scope (c : Invocation) := parentScope c.linked c.initial c.packet c.capacity

abbrev Invocation.Schedule (c : Invocation) := PeerPlan c.layout c.ordinary

abbrev Invocation.Run (c : Invocation) (schedule : c.Schedule) (tick : Nat) (observations : List Access) (final : RegisterMachine) :=
  WholeRun c.layout c.ordinary c.linked c.initial c.packet c.header c.key c.capacity c.start schedule tick observations final

abbrev Invocation.Result (c : Invocation) (logical : CPU) :=
  FinalResult c.linked c.initial logical c.packet c.header c.key c.capacity

def MachineABI (before after : RegisterMachine) : Prop :=
  after.regs.get? .PC = readGpr before 1#5 ∧ readGpr after 2#5 = readGpr before 2#5 ∧
    (∀ i < 13, readGpr after savedRegisters[i]! = readGpr before savedRegisters[i]!) ∧
    ∀ r, r = 3#5 ∨ r = 4#5 → readGpr after r = readGpr before r

def peerAccess {layout : TranslatedMemory} {ordinary : Addr → Prop} (peer : PeerWrite layout ordinary) : AccessEvent :=
  ⟨fun _ => False, fun p => p = peer.physical, fun _ => False, fun _ => False⟩

/-- A virtual trace event projected to the physical bytes exposed in the caller's Linux RAM view. -/
def observedAccess (layout : TranslatedMemory) (event : AccessEvent) : AccessEvent :=
  let lift := fun (action : Addr → Prop) phys => ∃ v, layout.observed v ∧ action v ∧ layout.backing v = phys
  ⟨lift event.reads, lift event.writes, lift event.releases, lift event.changesProtection⟩

def SamePublic (a b : Invocation) : Prop :=
  a.linked = b.linked ∧ a.capacity = b.capacity ∧ PublicInput a.initial b.initial a.packet b.packet
    a.header b.header a.key b.key a.capacity

def requirements : Discv5.Baseline.Requirements where
  image := archive
  reference := ∀ (c : Invocation) (schedule : c.Schedule) tick,
    ∃ events final out, c.Run schedule tick events final ∧ VirtualState c.layout final out ∧ c.Result out ∧
      ∀ v, c.reference.2 = some v → openTypedMessage c.packet.bytes c.header c.key c.capacity =
        some (EthLib.Networking.Discv5.Message.decode v.bytes)
  abi := ∀ (c : Invocation) (schedule : c.Schedule) tick,
    ∃ events final, c.Run schedule tick events final ∧ MachineABI c.start final
  memorySafety := ∀ (c : Invocation) (schedule : c.Schedule) tick,
    ∃ events final out, c.Run schedule tick events final ∧ VirtualState c.layout final out ∧
      BoundedAccess c.scope events ∧ RAMFrame c.ordinary c.start final ∧
      (∀ p, c.scope.protected p → ¬c.scope.exclusive p → out.mem.read8 p = c.initial.mem.read8 p)
  termination := ∀ (c : Invocation) (schedule : c.Schedule) tick,
    ∃ events final n, c.Run schedule tick events final ∧ MachineABI c.start final ∧
      n ≤ wrapperBudget c.packet c.header ∧ RetirementPath c.layout c.ordinary c.start (peerSpan schedule tick n) final
  concurrency := ∀ (c : Invocation) (schedule : c.Schedule) tick,
    ∃ events final out, c.Run schedule tick events final ∧ VirtualState c.layout final out ∧ c.Result out ∧
      ∀ e ∈ events, ∀ step peer, schedule step = some peer →
        ¬DataRace (observedAccess c.layout (memoryEvent e)) (peerAccess peer)
  publicTrace := ∀ (a b : Invocation) (scheduleA : a.Schedule) (scheduleB : b.Schedule) tickA tickB,
    SamePublic a b → ∃ outA outB events, a.Run scheduleA tickA events outA ∧ b.Run scheduleB tickB events outB
  disclosure := ∀ (c : Invocation) (schedule : c.Schedule) tick,
    ∃ events final out, c.Run schedule tick events final ∧ VirtualState c.layout final out ∧ c.Result out ∧
      ∀ p, (messageBuffer c.initial c.capacity).Contains p → c.reference.1 ≠ 0 →
        out.mem.read8 p = c.initial.mem.read8 p
  timing := ∀ (a b : Invocation) (scheduleA : a.Schedule) (scheduleB : b.Schedule) tickA tickB (cost : Access → Nat),
    SamePublic a b → ∃ outA outB eventsA eventsB,
      a.Run scheduleA tickA eventsA outA ∧ b.Run scheduleB tickB eventsB outB ∧
      (eventsA.map cost).sum = (eventsB.map cost).sum
  effects := ∀ (c : Invocation) (schedule : c.Schedule) tick,
    ∃ events final out, c.Run schedule tick events final ∧ VirtualState c.layout final out ∧
      SystemRegistersAgree c.start final ∧ c.Result out ∧
      ∀ e ∈ events, (∀ p, ¬(memoryEvent e).releases p) ∧ ∀ p, ¬(memoryEvent e).changesProtection p

end Discv5.MessageDecrypt.RISCV64

namespace RISCV64.discv5_message_decrypt
abbrev requirements := Discv5.MessageDecrypt.RISCV64.requirements
end RISCV64.discv5_message_decrypt
