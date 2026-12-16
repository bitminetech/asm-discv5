import ImportedProofs.Discv5OnPing.ARM64Guard

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open SendMessage (Covers Every)
variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {v : State} {e : Trace}

structure Entry (r : Request) (d : Table) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State) : Prop where
  env : Interface r d c initial
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q

def wrapper (e : Trace) :=
  (e.probe.start ++ e.probe.setup ++ e.probe.branch) ++
  (match e.answer with
    | none => []
    | some a => a.toId ++ a.toSeq ++ a.toIp ++ a.toPort ++ a.toReply) ++ e.restore

theorem local_safe (g : Interface r d c initial) (run : Execution c initial e v) :
    Every (Authorized l (callerCode initial).Contains) (wrapper e) := by
  have out := decompose g run
  obtain ⟨_,_,_,path⟩ := out.probe
  have o := g.front.origin
  rw [wrapper,path.start,path.setup,path.branch,out.restore]
  apply Every.append _ (checked_end o)
  apply Every.append (checked_front o)
  have result := out.result
  cases h : e.answer with
  | none => exact .nil
  | some a =>
    rw [h] at result
    obtain ⟨_,_,_,_,_,_,p1,_⟩ := result.2.2
    dsimp only
    rw [p1.toId,p1.toSeq,p1.toIp,p1.toPort,p1.toReply]
    exact checked_body o

theorem local_private {read write} (g : Interface r d c initial) (run : Execution c initial e v)
    (peer : Compatible l code read write) :
    ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun n hn => peer.shared _ (g.front.origin.image _ (safe.fetch n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Entry r d c initial) (run : Execution c initial e v) :
    ∀ op ∈ wrapper e, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun n hn => g.fetch _ (safe.fetch n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

end Discv5.OnPing.ARM64
