import ImportedProofs.Discv5OnMessagePacket.AllAccess
import ImportedProofs.Discv5OnMessagePacket.X86_64DataAccess

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout}
variable {initial s : Cpu}

open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open SendMessage (Covers)
open SendMessage.X86_64 (Fetches)
variable {auth : MsgFinish.X86_64.Authority}

structure LocalGrants (auth : MsgFinish.X86_64.Authority) (l : Layout) (initial : Cpu) : Prop where
  stack : (localStack initial).Valid
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l initial q → auth.readable q ∧ auth.writable q
  apart : ∀ q, (callerCode initial).Contains q → ¬ localByte l initial q
  state : (localStack initial).Disjoint l.stateArea
  separate : (localStack initial).Disjoint l.scratch

structure LocalSafety (auth : MsgFinish.X86_64.Authority) (l : Layout) (initial : Cpu) (ops : List Access) : Prop where
  owned : Every (Allowed l initial) ops
  mapped : ∀ op ∈ ops, Fetches op auth.executable ∧ Covers auth.readable op.read ∧ Covers auth.writable op.write
  noninterference : ∀ (read write : Word → Prop),
    (∀ q, (callerCode initial).Contains q → ¬write q) →
    (∀ q, localByte l initial q → ¬read q ∧ ¬write q) →
    ∀ op ∈ ops, Fetches op (fun q => ¬write q) ∧ Covers (fun q => ¬write q) op.read ∧
      Covers (fun q => ¬read q ∧ ¬write q) op.write
  text : ∀ op ∈ ops, Covers (fun q => ¬(callerCode initial).Contains q) op.write

variable {code : Word → Prop} {b : HandleMessage.Directory} {i : Input}
  {c : Driver auth l code d b initial}

structure Entry (c : Driver auth l code d b initial) (i : Input) : Prop where
  boundary : Boundary c i
  grants : LocalGrants auth l initial

theorem local_safety (e : Entry c i) :
    LocalSafety auth l initial (((route l initial).parts i).flatMap Part.localOps) := by
  have grants := e.grants
  have entry := e.boundary.host.platform.entry
  have all := (route l initial).owned (ok := Allowed l initial)
    (Classical.choice e.boundary.decoded) (prologue_allowed entry grants.stack)
    (calls_allowed entry e.boundary.host.platform.origin e.boundary.arch grants.stack)
    (key_allowed entry) (tag_allowed entry)
    (fun _ h => update_allowed entry e.boundary.valid h) (join_allowed entry)
    (slot_allowed entry) (restore_allowed entry grants.stack)
  refine ⟨all,?_,?_,?_⟩
  · intro op used
    have safe := all.member used
    exact ⟨fun n hn => grants.fetch _ (safe.fetch n hn),
      safe.read.inside.map (fun q h => (grants.data q h).1),
      safe.write.inside.map (fun q h => (grants.data q h).2)⟩
  · intro read write shared exclusive op used
    have safe := all.member used
    exact ⟨fun n hn => shared _ (safe.fetch n hn),
      safe.read.inside.map (fun q h => (exclusive q h).2),
      safe.write.inside.map exclusive⟩
  · intro op used
    exact (all.member used).write.inside.map (fun q h hit => grants.apart q hit h)

end Discv5.OnMessagePacket.X86_64
