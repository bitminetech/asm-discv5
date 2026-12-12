import ImportedProofs.Discv5ChallengeNew.X86_64.Audit
import ImportedProofs.Discv5ChallengeNew.X86_64.PublicInputs
import ImportedProofs.Discv5ChallengeNewReference
import Proofs.Baseline

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Discv5.Hash.X86_64 (noPeer)

def ABI (s t : Cpu) : Prop :=
  t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧
  (∀ i : Fin 6, t.regs.get (pushedRegister i) = s.regs.get (pushedRegister i)) ∧
  platformState t = platformState s

structure Completed (s : Cpu) (sha : Val) (d : UInt32) (t : Cpu) (events : List PublicEvent) : Prop where
  run : NativePrefix s sha d (noPeer (scope s sha)) 0 s events t
  returned : t.rip = continuation s

def Disclosed (s t a b : Cpu) : Prop :=
  (∀ i : Fin 32, a.mem.read (challenge s + BitVec.ofNat 64 i.val) =
    b.mem.read (challenge t + BitVec.ofNat 64 i.val)) ∧
  (∀ i : Fin 32, a.mem.read (challenge s + 32#64 + BitVec.ofNat 64 i.val) =
    b.mem.read (challenge t + 32#64 + BitVec.ofNat 64 i.val)) ∧
  a.mem.readSize .q (sentAddress s) = b.mem.readSize .q (sentAddress t) ∧
  (∀ i < 63, a.mem.read (clearAddress s + BitVec.ofNat 64 i) =
    b.mem.read (clearAddress t + BitVec.ofNat 64 i)) ∧
  a.mem.readSize .q (counterAddress s) = b.mem.readSize .q (counterAddress t)

def modeledTime (cost : List PublicEvent → Val → Nat) (events : List PublicEvent) (returned : Val) : Nat :=
  cost events returned

def expectedProtocol : Int × List UInt8 :=
  (-0x14d0, Image.protocol.map UInt8.ofBitVec)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ∀ sha d a s t trace, Entry s sha d a → Completed s sha d t trace →
    functional s t ∧ packetBytes (packet (input s)) = .ok (Copy.X86_64.readBytes t.mem (clearAddress s) 63)
  abi := ∀ sha d a s t trace, Entry s sha d a → Completed s sha d t trace → ABI s t
  memorySafety := ∀ sha d a s t trace, Entry s sha d a → Completed s sha d t trace →
    Frame s t.mem ∧ ∀ e ∈ trace, CallAccess (scope s sha) (publicAccess e)
  termination := ∀ sha d a s, Entry s sha d a → ∃ t trace, Completed s sha d t trace ∧
    ∀ u head, NativePrefix s sha d (noPeer (scope s sha)) 0 s head u →
      (∃ tail, trace = head ++ tail ∧
        NativePrefix s sha d (noPeer (scope s sha)) head.length u tail t) ∧
      (u.rip = continuation s → u = t ∧ head = trace)
  concurrency := ∀ sha d a s t trace, Entry s sha d a → Completed s sha d t trace →
    ∀ (env : Environment (scope s sha)) tick initial,
      KeepsBorrowed (scope s sha) s.mem.read initial.read →
      ∃ chunks final,
        ScheduledChain s sha d env tick {s with mem := initial} chunks {t with mem := final} ∧
        chunks.flatMap Chunk.publicEvents = trace ∧
        KeepsBorrowed (scope s sha) t.mem.read final.read ∧
        ABI s {t with mem := final} ∧ functional s {t with mem := final} ∧
        ∀ u head, NativePrefix s sha d env tick {s with mem := initial} head u →
          ∃ tail, trace = head ++ tail ∧
            NativePrefix s sha d env (tick + head.length) u tail {t with mem := final}
  publicTrace := ∀ sha d al ar s t u v left right, Entry s sha d al → Entry t sha d ar →
    PublicInputs s t → Completed s sha d u left → Completed t sha d v right →
    left = right ∧ u.rip = v.rip ∧ u.regs.rsp = v.regs.rsp
  disclosure := ∀ sha d al ar s t u v left right, Entry s sha d al → Entry t sha d ar →
    SameDisclosedFields (input s) (input t) → Completed s sha d u left → Completed t sha d v right →
    Disclosed s t u v
  timing := ∀ cost sha d al ar s t u v left right, Entry s sha d al → Entry t sha d ar →
    PublicInputs s t → Completed s sha d u left → Completed t sha d v right →
    modeledTime cost left u.rip = modeledTime cost right v.rip
  effects := ∀ sha d a s t trace, Entry s sha d a → Completed s sha d t trace →
    ∃ chunks, NativeChain s sha d a s chunks t ∧
      chunks.flatMap Chunk.publicEvents = trace ∧ platformState t = platformState s

end Discv5.ChallengeNew.X86_64
