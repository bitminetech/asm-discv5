import ImportedProofs.Discv5SendMessage.X86_64Stream

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


open Discv5.NodeAdd.X86_64 (Access)

def Reach (c : Context l i code) (initial s : Cpu) : Prop :=
  ∃ blocks events, Chain (Step c) blocks initial events s

structure Arrived (c : Context l i code) (initial s : Cpu) : Prop where
  reach : Reach c initial s
  resident : Resident l code initial s

structure Origin (c : Context l i code) (initial : Cpu) : Prop where
  base : c.base = initial.rip
  stop : c.stop = (continuation initial)
  entry : SaveEntry initial
  v : l.Valid i
  a : l.isa = .x86_64
  sp : l.sp = initial.regs.rsp
  sep : CodeSeparate l code
  input : Inputs (byteView initial.mem) l i
  work : initial.regs.rdi = l.scratch.base
  peer : initial.regs.rsi = l.target.base
  ep : initial.regs.rdx = l.endpoint.base
  image : ∀ q, (callerCode initial).Contains q → code q
  df : initial.flags.df = false
  canonical : ∀ child, X86.canonical (childPC initial.rip child) = true
  returns : ∀ n, X86.canonical (sitePC initial.rip n) = true
  udp : i.destination.wellFormed

variable {c : Context l i code} {initial t : Cpu}

theorem Reach.extend {bs es} (h : Reach c initial s) (path : Chain (Step c) bs s es t) :
    Reach c initial t := by
  obtain ⟨_,_,run⟩ := h
  exact ⟨_,_,run.append path⟩

theorem Origin.body (o : Origin c initial) {n : Nat} {xs : List Access}
    (run : Replay initial.rip (continuation initial) s xs t) (len : xs.length = n) :
    Step c (.body n) s (.body xs) t := by
  apply Step.body _ len
  rw [o.base,o.stop]
  exact run

theorem Arrived.cursor {n : Site} (h : Arrived c initial s) (o : Origin c initial)
    (pc : s.rip = sitePC initial.rip n)
    (live : s.ms = none) : Cursor initial n s :=
  ⟨pc,live,h.resident.loaded o.entry o.image⟩

theorem begin_run (o : Origin c initial) :
    let t := (firstState initial l)
    Step c (.body 13) initial (.body (firstTrace initial l.scratch.base)) t ∧
      Arrived c initial t ∧ Cursor initial 13 t ∧ Live t l ∧
      Opening l i code (byteView initial.mem) (byteView (frameState initial).mem) (byteView t.mem) := by
  obtain ⟨run,cur,live,opened⟩ := opening o.entry o.v o.a o.sp o.sep o.input o.work o.peer o.ep
    o.image
  have step := o.body (n := 13) run rfl
  exact ⟨step,⟨⟨_,_,Chain.single step⟩,firstState_platform initial l,opened.kept⟩,cur,live,opened⟩

end Discv5.SendMessage.X86_64
