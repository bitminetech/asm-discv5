import ImportedProofs.Discv5MessageDecrypt.ARM64.Timing
import Proofs.Baseline

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.Reference
open Crypto.Baseline (BorrowScope CallAccess DataRace)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved NativeReturn)
open Crypto.HMACSHA256 (EncodedByteList)

structure Invocation where
  wrapper : BitVec 64
  copy : BitVec 64
  gcm : BitVec 64
  calls : CallWords
  cpu : State
  packet : ByteList
  header : Header
  key : AES128Key
  capacity : Nat
  entry : Entry wrapper copy gcm calls cpu packet header key capacity

def Invocation.scope (c : Invocation) : BorrowScope :=
  parentScope c.wrapper c.copy c.gcm c.cpu c.packet.size c.capacity

abbrev Invocation.Environment (c : Invocation) := BorrowEnvironment c.scope (fun _ => True)

def Invocation.reference (c : Invocation) : Nat × Option ByteList :=
  openMessage c.packet.bytes c.header c.key c.capacity

def Invocation.Scheduled (c : Invocation) (env : c.Environment) (tick : Nat)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt c.wrapper c.copy c.gcm c.calls) env tick c.cpu events out

def Invocation.Result (c : Invocation) (out : State) : Prop :=
  ScheduledResult c.cpu out c.capacity (sealed c.packet.bytes c.header).size c.reference

/-- The caller may publish the result status and, on success, the authenticated
plaintext specified by the pinned reference. The timing model admits the
public success decision and lengths. Sizes and addresses come from the caller. -/
def SamePublic (a b : Invocation) : Prop :=
  a.wrapper = b.wrapper ∧ a.copy = b.copy ∧ a.gcm = b.gcm ∧ a.calls = b.calls ∧
    a.capacity = b.capacity ∧ PublicInput a.cpu b.cpu a.packet b.packet a.header b.header ∧
    (a.reference.1 = 0 ↔ b.reference.1 = 0)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image (words ⟨0x94000000#32, 0x94000000#32⟩)
  reference := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out
  abi := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ NativeReturn c.cpu out ∧
      RegisterFrame platformReserved c.cpu out
  memorySafety := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      (∀ e ∈ events, CallAccess c.scope (observedAccessEvent e)) ∧
      (∀ p, c.scope.protected p → ¬c.scope.exclusive p → out.mem.cells p = c.cpu.mem.cells p)
  termination := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧
      events.length ≤ openBudget c.packet.bytes c.header ∧ NativeReturn c.cpu out
  concurrency := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      ∀ e ∈ events, ∀ step cpu, ¬DataRace (observedAccessEvent e) (env.event step cpu)
  publicTrace := ∀ (a b : Invocation) (envA : a.Environment) (envB : b.Environment) tickA tickB,
    SamePublic a b → ∃ outA outB events, a.Scheduled envA tickA events outA ∧
      b.Scheduled envB tickB events outB ∧ outA.pc = a.cpu.readReg64 .lr ∧ outB.pc = b.cpu.readReg64 .lr
  disclosure := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      (∀ p, (messageBuffer c.cpu c.capacity).Contains p → c.reference.1 ≠ 0 →
        out.mem.read8 p = c.cpu.mem.read8 p)
  timing := ∀ (a b : Invocation) (envA : a.Environment) (envB : b.Environment) tickA tickB
    (cost : InstructionObservation → Nat), SamePublic a b →
    ∃ outA outB eventsA eventsB,
      a.Scheduled envA tickA eventsA outA ∧ b.Scheduled envB tickB eventsB outB ∧
      (eventsA.map cost).sum = (eventsB.map cost).sum
  effects := ∀ (c : Invocation) (env : c.Environment) tick,
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      ∀ e ∈ events, (∀ p, ¬(observedAccessEvent e).releases p) ∧
        (∀ p, ¬(observedAccessEvent e).changesProtection p)

end Discv5.MessageDecrypt.ARM64

namespace ARM64.discv5_message_decrypt

abbrev requirements := Discv5.MessageDecrypt.ARM64.requirements

end ARM64.discv5_message_decrypt
