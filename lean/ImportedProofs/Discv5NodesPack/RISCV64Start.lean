import ImportedProofs.Discv5NodesPack.Frame
import ImportedProofs.Discv5NodesPack.RISCV64Keep
import Proofs.Discv5NodesPackRISCV64Advance
import Proofs.Discv5NodesPackRISCV64Restore

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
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

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

structure Links : Prop where
  record : Discv5.Requirements.ResultRecord.RISCV64.Expected
  send : Equal NodesSend.RISCV64.requirements
  targets : ∀ k ∈ sites, callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_result_record.equal,RISCV64.discv5_nodes_send.equal,
    fun _ h => every_call_site_exact h⟩

def first (p : Placement) (base : Address) (initial : Machine) (l : Layout) (r : Request) (flag : Word) :=
  init base l.scratch.base r.hi flag r.total (pushState p initial base 13)

def startTrace (base : Address) (initial : Machine) :=
  (observed initial base (siteAt 0) :: spillTrace initial base 13) ++ initTrace base

structure Start (p : Placement) (base : Address) (l : Layout) (i : Input) (r : Request)
    (flag : Word) (code : Address → Prop) (initial : Machine) : Prop where
  space : Space l code
  entry : SaveEntry p initial base
  arch : l.isa = .riscv64
  sp : (stack initial).base = level l
  work : initial.regs.get? .x10 = some l.scratch.base
  count : initial.regs.get? .x11 = some r.hi
  mode : initial.regs.get? .x12 = some flag
  total : initial.regs.get? .x13 = some r.total
  zero : r.start = 0
  data : InputAt l r i (ramView p initial)
  image : ∀ a, (callerCode base).Contains a → code a
  distinct : Reply.RISCV64.Unique p l (NodesSend.loan l (loan l code))
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
    Ready p t base (link initial)

namespace Start
variable (o : Start p base l i r flag code initial)
include o

theorem parent : outer l = ⟨(stack initial).base,112⟩ := by
  unfold outer Layout.linkBytes
  rw [← o.sp,o.arch]
  change (⟨(stack initial).base+0#64,_⟩ : Crypto.Baseline.Region) = _
  rw [BitVec.add_zero]

theorem covers {q} (hit : (stack initial).Contains q) : (outer l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : SaveFrame l code (ramView p initial) (ramView p (pushState p initial base 13)) := by
  intro q area free
  have frame := (prologue_frame o.entry 13 (by decide)).outside (p.physical q) (by
    rintro ⟨b,hit,same⟩
    have loc := o.covers hit
    have eq := o.distinct q b area (.inl (.inl (.inr loc))) same
    exact free (eq.symm ▸ loc))
  exact congrArg (fun v => Option.getD v 0) frame

theorem run : BodyReplay base (link initial) initial (startTrace base initial) (first p base initial l r flag) := by
  have pc := (setup_cursor p initial base).1
  have arg := (setup_cursor p initial base).2.2.2.1.trans o.work
  exact (setup o.entry).1.append (init_run o.region pc arg
    ((push_preserves p initial base .x11 (by decide) (by decide) (by decide) 13).trans o.count)
    ((push_preserves p initial base .x12 (by decide) (by decide) (by decide) 13).trans o.mode)
    ((push_preserves p initial base .x13 (by decide) (by decide) (by decide) 13).trans o.total)).1

end Start
end Discv5.NodesPack.RISCV64
