import ImportedProofs.Discv5OnPing.RISCV64Guard

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open SendMessage (Covers Every)
variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {v : Machine} {e : Trace}

structure Entry (base : Address) (r : Request) (d : Table) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine) : Prop where
  env : Interface base r d c initial
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

def wrapper (e : Trace) :=
  (e.probe.start ++ e.probe.setup ++ e.probe.branch) ++
  (match e.answer with
    | none => []
    | some a => a.toId ++ a.toSeq ++ a.toIp ++ a.toPort ++ a.toReply) ++ e.restore

theorem local_safe (g : Interface base r d c initial) (run : Execution base c initial e v) :
    Every (Authorized l (callerCode base).Contains) (wrapper e) := by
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

theorem local_private {read write} (g : Interface base r d c initial) (run : Execution base c initial e v)
    (peer : Compatible l code read write) :
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write := by
  intro op used
  have safe := (local_safe g run).member used
  have avoid (q) (h : localByte l q) := peer.separate q (owned h)
  exact ⟨fun f hf n hn => peer.shared _ (g.front.origin.image _ (safe.fetch f hf n hn)),
    safe.read.inside.map (fun q h => (avoid q h).2),safe.write.inside.map avoid⟩

theorem local_mapped (g : Entry base r d c initial) (run : Execution base c initial e v) :
    ∀ op ∈ wrapper e, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write := by
  intro op used
  have safe := (local_safe g.env run).member used
  exact ⟨fun f hf n hn => g.fetch _ (safe.fetch f hf n hn),
    safe.read.inside.map (fun q h => (g.data q h).1),
    safe.write.inside.map (fun q h => (g.data q h).2)⟩

end Discv5.OnPing.RISCV64
