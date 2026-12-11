import ImportedProofs.Discv5MessageDecrypt.X86_64.Timing
import Proofs.Baseline

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (EncodedByteList)

structure Invocation where
  wrapper : Val
  copy : Val
  gcm : Val
  copyWord : UInt32
  gcmWord : UInt32
  authority : Authority
  cpu : Cpu
  packet : ByteList
  header : Header
  key : AES128Key
  capacity : Nat
  entry : Entry wrapper copy gcm copyWord gcmWord authority cpu packet header key capacity

def Invocation.scope (c : Invocation) : BorrowScope :=
  parentScope c.wrapper c.copy c.gcm c.cpu c.packet c.capacity

abbrev Invocation.Environment (c : Invocation) := Crypto.X86_64.Environment c.scope

def Invocation.reference (c : Invocation) : Nat × Option ByteList :=
  openMessage c.packet.bytes c.header c.key c.capacity

def Invocation.Scheduled (c : Invocation) (env : c.Environment) (tick : Nat)
    (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (fullFamily c.wrapper c.copy c.gcm c.copyWord c.gcmWord) c.authority env tick c.cpu events out

structure Invocation.Result (c : Invocation) (out : Cpu) : Prop where
  abi : Returned c.cpu out
  platform : platformState out = platformState c.cpu
  status : out.regs.get .rax = BitVec.ofNat 64 c.reference.1
  output : ∀ value, c.reference.2 = some value → value.WellFormed ∧ value.size ≤ c.capacity ∧
    EncodedByteList (byteView out.mem) (messageBuffer c.cpu c.capacity).base value
  outputFrame : ∀ p, (messageBuffer c.cpu c.capacity).Contains p →
    ¬(outputWrites c.cpu c.capacity (sealed c.packet.bytes c.header).size c.reference.1).Contains p →
    out.mem.read p = c.cpu.mem.read p

def SameCallerPublic (a b : Invocation) : Prop :=
  a.wrapper = b.wrapper ∧ a.copy = b.copy ∧ a.gcm = b.gcm ∧ a.copyWord = b.copyWord ∧ a.gcmWord = b.gcmWord ∧
    a.capacity = b.capacity ∧ PublicInput a.cpu b.cpu a.packet b.packet a.header b.header ∧
    (a.reference.1 = 0 ↔ b.reference.1 = 0)

def requirements : Discv5.Baseline.Requirements where
  image := archive.toList
  reference := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out
  abi := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ Returned c.cpu out ∧ platformState out = platformState c.cpu
  memorySafety := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      (∀ e ∈ events, CallAccess c.scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      (∀ p, c.scope.protected p → ¬c.scope.exclusive p → out.mem.read p = c.cpu.mem.read p)
  termination := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ events.length ≤ openBudget c.packet.bytes c.header ∧ Returned c.cpu out
  concurrency := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      ∀ e ∈ events, ∀ step cpu, ¬DataRace (ReportedAccess e.1 e.2.1 e.2.2) (env.event step cpu)
  publicTrace := ∀ (a b : Invocation) (envA : a.Environment) (envB : b.Environment) tickA tickB,
    SameCallerPublic a b → ∃ outA outB eventsA eventsB, a.Scheduled envA tickA eventsA outA ∧
      b.Scheduled envB tickB eventsB outB ∧ eventsA.map observation = eventsB.map observation ∧
      Returned a.cpu outA ∧ Returned b.cpu outB
  disclosure := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      (∀ p, (messageBuffer c.cpu c.capacity).Contains p → c.reference.1 ≠ 0 →
        out.mem.read p = c.cpu.mem.read p)
  timing := ∀ (a b : Invocation) (envA : a.Environment) (envB : b.Environment) tickA tickB
    (cost : PublicEvent → Nat), SameCallerPublic a b →
    ∃ outA outB eventsA eventsB, a.Scheduled envA tickA eventsA outA ∧ b.Scheduled envB tickB eventsB outB ∧
      ((eventsA.map observation).map cost).sum = ((eventsB.map observation).map cost).sum
  effects := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      ∀ e ∈ events, (∀ p, ¬(ReportedAccess e.1 e.2.1 e.2.2).releases p) ∧
        (∀ p, ¬(ReportedAccess e.1 e.2.1 e.2.2).changesProtection p)

end Discv5.MessageDecrypt.X86_64

namespace X86_64.discv5_message_decrypt

abbrev requirements := Discv5.MessageDecrypt.X86_64.requirements

end X86_64.discv5_message_decrypt
