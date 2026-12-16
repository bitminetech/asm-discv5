import ImportedProofs.Discv5OnPing.X86_64Guard

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open SendMessage (Covers Every)
variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {v : Cpu} {e : Trace}

structure Entry (auth : MsgFinish.X86_64.Authority) (r : Request) (d : Table) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) : Prop where
  env : Interface auth r d c initial
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q

def wrapper (e : Trace) :=
  (e.probe.start ++ e.probe.setup ++ e.probe.branch) ++
  (match e.answer with
    | none => []
    | some a => a.toId ++ a.toSeq ++ a.toIp ++ a.toPort ++ a.toReply) ++ e.restore

theorem local_safe (g : Interface auth r d c initial) (run : Execution c initial e v) :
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

theorem local_private {read write} (g : Interface auth r d c initial) (run : Execution c initial e v)
    (peer : Compatible l code read write) :
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun n hn => peer.shared _ (g.front.origin.image _ (safe.fetch n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Entry auth r d c initial) (run : Execution c initial e v) :
    ∀ op ∈ wrapper e, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun n hn => g.fetch _ (safe.fetch n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

end Discv5.OnPing.X86_64
