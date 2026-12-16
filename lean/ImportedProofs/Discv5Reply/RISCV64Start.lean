import ImportedProofs.Discv5Reply.RISCV64Effect

noncomputable section

namespace Discv5.Reply.RISCV64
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

def first (p : Placement) (base : Address) (initial : Machine) (l : Layout) :=
  finishCall (pushState p initial base 13) base l.scratch.base

def startTrace (base : Address) (initial : Machine) :=
  (observed initial base (siteAt 0) :: spillTrace initial base 13) ++ finishEvents base

structure Start (p : Placement) (base : Address) (l : Layout) (i : Input) (r : Request)
    (code : Address → Prop) (initial : Machine) : Prop where
  space : Space l i r code
  entry : SaveEntry p initial base
  arch : l.isa = .riscv64
  sp : (stack initial).base = l.sp
  work : initial.regs.get? .x10 = some l.scratch.base
  kind : initial.regs.get? .x11 = some r.kind
  last : initial.regs.get? .x12 = some ((payload l).base + BitVec.ofNat 64 r.payload.length)
  input : Before (ramView p initial) l i
  fields : Copy.ARM64.readBytes (ramView p initial) (payload l).base r.payload.length = r.payload
  image : ∀ a, (callerCode base).Contains a → code a
  distinct : Unique p l code
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
    Ready p t base (link initial)

namespace Start
variable (o : Start p base l i r code initial)
include o

theorem parent : upper l = ⟨(stack initial).base,112⟩ := by
  unfold upper Layout.linkBytes
  rw [← o.sp,o.arch]
  change (⟨(stack initial).base+0#64,_⟩ : Crypto.Baseline.Region) = _
  rw [BitVec.add_zero]

theorem covers {q} (hit : (stack initial).Contains q) : (upper l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : SaveFrame l code (ramView p initial) (ramView p (pushState p initial base 13)) := by
  intro q area free
  have frame := (prologue_frame o.entry 13 (by decide)).outside (p.physical q) (by
    rintro ⟨b,hit,same⟩
    have loc := o.covers hit
    have eq := o.distinct q b area (.inr (.inl loc)) same
    exact free (eq.symm ▸ loc))
  exact congrArg (fun v => Option.getD v 0) frame

theorem run : BodyReplay base (link initial) initial (startTrace base initial) (first p base initial l) := by
  have pc := (setup_cursor p initial base).1
  have arg := (setup_cursor p initial base).2.2.2.1.trans o.work
  exact (setup o.entry).1.append (finish_call o.region pc arg (o.aligned .finishMessage)).1

end Start
end Discv5.Reply.RISCV64
