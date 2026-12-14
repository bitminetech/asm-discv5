import Proofs.Discv5ShellSendX86_64WindowsCommute
import Proofs.Discv5ShellSendX86_64WindowsDisclosure
import Proofs.Discv5ShellSendX86_64WindowsEffects

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (patch)
open Discv5.Bucket.X86_64 (spillRegister)

set_option maxRecDepth 6500

def ReturningPublic : Prop :=
  ∀ {api peer g h table peerTable socket other act next s u t v trace alternate effects otherEffects reply otherReply},
    ScopedEntry api g table socket act s → ScopedEntry peer h peerTable other next u →
    Ready socket act reply → Ready other next otherReply →
    PublicEq api peer s u socket other act next reply otherReply →
    Finished api g table socket s t trace effects → Finished peer h peerTable other u v alternate otherEffects →
    Compatible reply effects → Compatible otherReply otherEffects → trace = alternate

def ReturningDisclosure : Prop :=
  ∀ {api peer g h table peerTable socket other act next s u t v trace alternate effects otherEffects reply otherReply},
    ScopedEntry api g table socket act s → ScopedEntry peer h peerTable other next u →
    Ready socket act reply → Ready other next otherReply →
    PublicEq api peer s u socket other act next reply otherReply →
    Finished api g table socket s t trace effects → Finished peer h peerTable other u v alternate otherEffects →
    Compatible reply effects → Compatible otherReply otherEffects →
    trace = alternate ∧ t.regs.rax = v.regs.rax ∧ ∃ event,
      Linux.encodeEvent s t event ∧ Linux.encodeEvent u v event ∧ Frame api s t ∧ Frame peer u v

def ReturningConcurrency : Prop :=
  ∀ {api g table socket act reply s mid t before after first later phase final},
    ScopedEntry api g table socket act s → Ready socket act reply →
    Replay api g table socket s.rip (continuation s) .idle s before first phase mid →
    Replay api g table socket s.rip (continuation s) phase mid after later final t →
    Compatible reply (first ++ later) → t.rip = continuation s →
    ∀ a byte, Peer api g s act a →
    Replay api g table socket s.rip (continuation s) .idle (patch s a byte) before first phase (patch mid a byte) ∧
    Replay api g table socket s.rip (continuation s) phase (patch mid a byte) after later final (patch t a byte)

def ChildConcurrency : Prop :=
  ∀ {api g table socket act reply s start mid finish t before after first later phase final childBefore childAfter},
    ScopedEntry api g table socket act s → Ready socket act reply →
    Replay api g table socket s.rip (continuation s) .idle s before first phase start →
    start.rip = childPC s.rip → start.rip ≠ continuation s →
    ChildSegment s start childBefore mid → ChildSegment s mid childAfter finish →
    finish.rip = s.rip + 83 →
    Replay api g table socket s.rip (continuation s) phase finish after later final t →
    Compatible reply (first ++ later) → t.rip = continuation s →
    ∀ a byte, Peer api g s act a →
    Replay api g table socket s.rip (continuation s) .idle (patch s a byte) before first phase (patch start a byte) ∧
    ChildSegment s (patch start a byte) childBefore (patch mid a byte) ∧
    ChildSegment s (patch mid a byte) childAfter (patch finish a byte) ∧
    Replay api g table socket s.rip (continuation s) phase (patch finish a byte) after later final (patch t a byte)

/-- A linked PE import thunk reads precisely the address bound by the loader. -/
def IATSample : Prop :=
  ∀ (base : Val) (api : APIs) (name : Import) (s : Cpu),
    s.ms = none → s.rip = thunkPC base name →
    s.mem.readSize .q (slotPC base name) = api.address name → canonical (api.address name) = true →
    step (Site.thunk name).instruction s = s.setRip (api.address name)

def requirements : Requirements where
  image := image
  reference := ∀ api g table socket act reply s t trace effects,
    ScopedEntry api g table socket act s → Ready socket act reply →
    Finished api g table socket s t trace effects → Compatible reply effects →
    ∃ event, Linux.encodeEvent s t event ∧
      Result .windows socket act (UInt64.ofBitVec t.regs.rax) event effects
  abi := ∀ api g table socket act reply s t trace effects,
    ScopedEntry api g table socket act s → Ready socket act reply →
    Finished api g table socket s t trace effects → Compatible reply effects →
    t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      (∀ i < 6, t.regs.get (spillRegister i) = s.regs.get (spillRegister i)) ∧ Ambient s t
  memorySafety := ∀ api g table socket act reply s t trace effects,
      ScopedEntry api g table socket act s → Ready socket act reply →
      Finished api g table socket s t trace effects → Compatible reply effects →
      (∀ o ∈ trace, Granted api g table socket s act o) ∧ Frame api s t
  termination := ∀ api g table socket act reply s, ScopedEntry api g table socket act s → Ready socket act reply →
      ∃ t trace effects, Finished api g table socket s t trace effects ∧ Compatible reply effects ∧
        trace.length ≤ 75 ∧
        (∀ u alternate effectsNext, Finished api g table socket s u alternate effectsNext →
          Compatible reply effectsNext → u = t ∧ alternate = trace ∧ effectsNext = effects) ∧
        (∀ before, Prefix api g table socket reply s before → before.length ≤ 75)
  concurrency := ReturningConcurrency ∧ ChildConcurrency ∧ IATSample
  publicTrace := ReturningPublic
  disclosure := ReturningDisclosure
  timing := ∀ (cost : Observation → Nat) api peer g h table peerTable socket other act next s u t v
      trace alternate effects otherEffects reply otherReply,
    ScopedEntry api g table socket act s → ScopedEntry peer h peerTable other next u →
    Ready socket act reply → Ready other next otherReply →
    PublicEq api peer s u socket other act next reply otherReply →
    Finished api g table socket s t trace effects → Finished peer h peerTable other u v alternate otherEffects →
    Compatible reply effects → Compatible otherReply otherEffects → (trace.map cost).sum = (alternate.map cost).sum
  effects := ∀ api g table socket act reply s t trace effects,
      ScopedEntry api g table socket act s → Ready socket act reply →
      Finished api g table socket s t trace effects → Compatible reply effects →
      Delivered table socket act trace effects ∧ ∀ descriptor replacement, PeerMayReplace socket descriptor →
        Delivered (replace table descriptor replacement) socket act trace effects

end Discv5.ShellSend.X86_64.Windows
