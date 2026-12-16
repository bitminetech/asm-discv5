import ImportedProofs.Discv5OnPing.ARM64Reject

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

open Discv5.PacketEncode.ARM64 (fixedRegs)

structure Writing (l : Layout) (r : Request) (code : Address → Prop)
    (initial : State) (j : Site) (a : Id) (s : State) : Prop where
  pc : s.pc = sitePC initial.pc j
  sp : s.sp = level l
  work : s.readReg64 (.gpr 28) = l.scratch.base
  endpoint : s.readReg64 (.gpr 20) = sender l
  fixed : fixedRegs s = fixedRegs initial
  live : s.status = .Running
  ptr : s.readReg64 .x0 = atField l a.length
  frame : PartialFrame l code r (pushed initial 6).mem s.mem
  stored : Stored s.mem l a

structure Prepared (l : Layout) (r : Request) (code : Address → Prop)
    (initial : State) (j : Site) (a : Id) (s : State) : Prop where
  back : s.readReg64 .lr = sitePC initial.pc j
  work : s.readReg64 (.gpr 28) = l.scratch.base
  endpoint : s.readReg64 (.gpr 20) = sender l
  fixed : fixedRegs s = fixedRegs initial
  frame : PartialFrame l code r (pushed initial 6).mem s.mem
  stored : Stored s.mem l a

variable {j : Site} {a : Id}

namespace Writing
variable (w : Writing l r code initial j a s) (o : Start l i r code initial)
include w o

theorem stable_data : Reply.Stable l initial.mem s.mem :=
  stable o.space o.save w.frame

theorem source : Source s.mem l r := o.source.keep (w.stable_data o)

theorem input : Reply.Before s.mem l i :=
  OnTalkReq.before o.space.inner.valid o.input (w.stable_data o)

theorem text (q) (hit : code q) : s.mem.read8 q = initial.mem.read8 q := by
  obtain ⟨f,m,z⟩ := o.space.text (.inl hit)
  exact (w.frame q f m z).trans (o.save _ f (o.space.separate _ hit))

theorem cursor (exec : ∀ k : Site, s.mem.canExec (sitePC initial.pc k) 4 = true) : Cursor initial j s :=
  ⟨w.pc,w.live,o.loaded (s := s) (w.text o) exec⟩

end Writing

end Discv5.OnPing.ARM64
