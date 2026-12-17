import ImportedProofs.Discv5RequestStart.Result
import ImportedProofs.Discv5RequestStart.RISCV64Deposit
import ImportedProofs.Discv5RequestStart.RISCV64Stores
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

def first (p : Placement) (base : Address) (initial : Machine) (l : Layout) (a : Args) :=
  setupCall (pushState p initial base 13) base l.scratch.base a.node a.kind a.count a.distances

def boot (p : Placement) (base : Address) (initial : Machine) (l : Layout) (a : Args) :=
  table base l.state (first p base initial l a)

def startTrace (base : Address) (initial : Machine) (l : Layout) :=
  ((observed initial base (siteAt 0) :: spillTrace initial base 13) ++ setupEvents base) ++ tableTrace base l.scratch.base

structure Start (p : Placement) (base : Address) (l : Layout) (i : Input) (a : Args) (code : Address → Prop) (initial : Machine) : Prop where
  entry : SaveEntry p initial base
  arch : l.isa = .riscv64
  sp : (stack initial).base = l.sp
  work : initial.regs.get? .x10 = some l.scratch.base
  peer : initial.regs.get? .x11 = some a.node
  kind : initial.regs.get? .x12 = some a.kind
  count : initial.regs.get? .x13 = some a.count
  dist : initial.regs.get? .x14 = some a.distances
  image : ∀ q, (callerCode base).Contains q → code q
  data : EntryData l a i code (ramView p initial)
  linear : Linear p l code
  scratchAligned : l.scratch.base.toNat % 8 = 0
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem → Ready p t base (link initial)
  read : WordRead p (put (first p base initial l a) .nextPC (fallPC base 19)) (l.scratch.base+8#64)

namespace Start
variable (o : Start p base l i a code initial)
include o

theorem space : Space l i code := o.data.space

theorem parent : upper l = ⟨(stack initial).base,112⟩ := by
  unfold upper Layout.linkBytes
  rw [← o.sp,o.arch]
  change (⟨(stack initial).base+0#64,_⟩ : Crypto.Baseline.Region) = _
  rw [BitVec.add_zero]

theorem covers {q} (hit : (stack initial).Contains q) : (upper l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : Reply.SaveFrame l code (ramView p initial) (ramView p (pushState p initial base 13)) := by
  intro q area free
  have frame := (prologue_frame o.entry 13 (by decide)).outside (p.physical q) (by
    rintro ⟨b,hit,same⟩
    have loc := o.covers hit
    have eq := o.linear.unique q b area (.inr (.inl loc)) same
    exact free (eq.symm ▸ loc))
  exact congrArg (fun v => Option.getD v 0) frame

theorem initial_path :
    BodyReplay base (link initial) initial
      ((observed initial base (siteAt 0) :: spillTrace initial base 13) ++ setupEvents base) (first p base initial l a) := by
  have pc := (setup_cursor p initial base).1
  have arg := (setup_cursor p initial base).2.2.2.1.trans o.work
  exact (setup o.entry).1.append (setup_call o.region pc arg
    ((push_preserves p initial base .x11 (by decide) (by decide) (by decide) 13).trans o.peer)
    ((push_preserves p initial base .x12 (by decide) (by decide) (by decide) 13).trans o.kind)
    ((push_preserves p initial base .x13 (by decide) (by decide) (by decide) 13).trans o.count)
    ((push_preserves p initial base .x14 (by decide) (by decide) (by decide) 13).trans o.dist)).1

end Start
end Discv5.RequestStart.RISCV64
