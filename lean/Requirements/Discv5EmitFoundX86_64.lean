import Models.Discv5EmitFoundX86_64
import Requirements.Discv5ActionX86_64
import Requirements.Discv5CopyX86_64

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline

structure Transcript where
  before : List Access
  action : Discv5.Action.X86_64.Transcript
  identifier : List Access
  idCopy : List Discv5.Copy.X86_64.Observation
  recordSetup : List Access
  copy : List Discv5.Copy.X86_64.Observation
  after : List Access

def Transcript.body (trace : Transcript) : List Access :=
  trace.before ++ trace.identifier ++ trace.recordSetup ++ trace.after
def Transcript.length (trace : Transcript) : Nat :=
  trace.body.length + trace.action.length + trace.idCopy.length + trace.copy.length

inductive Completed (initial : Cpu) : Cpu → Transcript → Prop where
  | dropped {a b c t : Cpu} {before branch after : List Access} {action : Discv5.Action.X86_64.Transcript} :
      Replay initial.rip (continuation initial) initial before a →
      a.rip = actionPC initial.rip →
      Discv5.Action.X86_64.continuation a = actionResume initial.rip →
      Discv5.Action.X86_64.Completed a b action → b.regs.rax = 0 →
      Replay initial.rip (continuation initial) b branch c → branch.length = 2 →
      c.rip = copyResume initial.rip → Replay initial.rip (continuation initial) c after t →
      t.rip = continuation initial → Completed initial t ⟨before, action, branch, [], [], [], after⟩
  | emitted {a b c d e f t : Cpu} {before identifier recordSetup after : List Access}
      {action : Discv5.Action.X86_64.Transcript} {idEvents copyEvents : List Discv5.Copy.X86_64.Observation} :
      Replay initial.rip (continuation initial) initial before a →
      a.rip = actionPC initial.rip → Discv5.Action.X86_64.continuation a = actionResume initial.rip →
      Discv5.Action.X86_64.Completed a b action → b.regs.rax ≠ 0 →
      Replay initial.rip (continuation initial) b identifier c → c.rip = copyPC initial.rip →
      Discv5.Copy.X86_64.continuation c = idResume initial.rip → Discv5.Copy.X86_64.Completed c d idEvents →
      Replay initial.rip (continuation initial) d recordSetup e → e.rip = copyPC initial.rip →
      Discv5.Copy.X86_64.continuation e = copyResume initial.rip → Discv5.Copy.X86_64.Completed e f copyEvents →
      Replay initial.rip (continuation initial) f after t → t.rip = continuation initial →
      Completed initial t ⟨before, action, identifier, idEvents, recordSetup, copyEvents, after⟩

def actionBytes (s : Cpu) : Region := ⟨Discv5.Action.X86_64.output s, length (cachedLength s)⟩
def usedWord (s : Cpu) : Region := ⟨Discv5.Action.X86_64.countField s, 8⟩
def LocalWrite (s : Cpu) (a : Address) : Prop := (stack s).Contains a ∨ (actionStack s).Contains a

def Published (s : Cpu) (r : Record) (t : Cpu) : Prop :=
  t.mem.readSize .q (usedWord s).base = BitVec.ofNat 64 r.reservation.usedAfter ∧
  (∀ i < idOffset, t.mem.read ((actionBytes s).base + BitVec.ofNat 64 i) = r.reservation.byte i) ∧
  (∀ i < 32, t.mem.read ((actionBytes s).base + BitVec.ofNat 64 idOffset + BitVec.ofNat 64 i) = r.nodeId i) ∧
  t.mem.readSize .q ((actionBytes s).base + BitVec.ofNat 64 lengthOffset) = BitVec.ofNat 64 r.encoding.size ∧
  (∀ i < r.encoding.size, t.mem.read ((actionBytes s).base + BitVec.ofNat 64 (dataOffset + i)) = r.encoding[i]!.toBitVec) ∧
  (∀ i, dataOffset + r.encoding.size ≤ i → i < length r.encoding.size →
    t.mem.read ((actionBytes s).base + BitVec.ofNat 64 i) = 0)

def Result (s t : Cpu) (enr : EthLib.Networking.Enr.Enr) : Prop :=
  match reference (Discv5.Action.X86_64.capacity s) (Discv5.Action.X86_64.used s) (idBytes s) enr with
  | none => ∀ a, ¬ LocalWrite s a → t.mem.read a = s.mem.read a
  | some record => Published s record t ∧
      ∀ a, ¬ LocalWrite s a → ¬ (actionBytes s).Contains a → ¬ (usedWord s).Contains a →
        t.mem.read a = s.mem.read a

def SamePublic (s u : Cpu) : Prop :=
  s.rip = u.rip ∧ s.regs.rsp = u.regs.rsp ∧ continuation s = continuation u ∧
    s.regs.rdi = u.regs.rdi ∧ cachedOffset s = cachedOffset u ∧ cachedLength s = cachedLength u ∧
    Discv5.Action.X86_64.scratchField s = Discv5.Action.X86_64.scratchField u ∧
    Discv5.Action.X86_64.buffer s = Discv5.Action.X86_64.buffer u ∧
    Discv5.Action.X86_64.capacity s = Discv5.Action.X86_64.capacity u ∧
    Discv5.Action.X86_64.used s = Discv5.Action.X86_64.used u

end Discv5.EmitFound.X86_64
