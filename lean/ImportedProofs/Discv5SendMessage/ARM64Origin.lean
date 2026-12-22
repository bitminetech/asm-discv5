import ImportedProofs.Discv5SendMessage.ARM64Stream

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.ARM64 (pushed stack Access)

def Reach (c : Context l i code) (initial s : State) : Prop :=
  ∃ blocks events, Chain (Step c) blocks initial events s

structure Arrived (c : Context l i code) (initial s : State) : Prop where
  reach : Reach c initial s
  resident : Resident l code initial s

structure Origin (c : Context l i code) (initial : State) : Prop where
  base : c.base = initial.pc
  stop : c.stop = (continuation initial)
  entry : SaveEntry initial
  v : l.Valid i
  a : l.isa = .arm64
  sp : l.sp = initial.sp
  sep : CodeSeparate l code
  input : Inputs initial.mem l i
  work : initial.readReg64 .x0 = l.scratch.base
  peer : initial.readReg64 .x1 = l.target.base
  ep : initial.readReg64 .x2 = l.endpoint.base
  read : ∀ q, (stack initial).Contains q → initial.mem.canRead q 1 = true
  context : initial.mem.canRead (l.scratch.base+8) 8 = true
  write : initial.mem.canWrite (l.header.base+32) 8 = true
  image : ∀ q, (callerCode initial).Contains q → code q
  exec : ∀ s, Reach c initial s → ∀ k : Site, s.mem.canExec (sitePC initial.pc k) 4 = true
  udp : i.destination.wellFormed

variable {c : Context l i code} {initial t : State}

theorem Reach.extend {bs es} (h : Reach c initial s) (path : Chain (Step c) bs s es t) :
    Reach c initial t := by
  obtain ⟨_,_,run⟩ := h
  exact ⟨_,_,run.append path⟩

theorem Origin.body (o : Origin c initial) {n : Nat} {xs : List Access}
    (run : Replay initial.pc (continuation initial) s xs t) (len : xs.length = n) :
    Step c (.body n) s (.body xs) t := by
  apply Step.body _ len
  rw [o.base,o.stop]
  exact run

theorem Arrived.cursor {n : Site} (h : Arrived c initial s) (o : Origin c initial)
    (pc : s.pc = sitePC initial.pc n)
    (live : s.status = .Running) : Cursor initial n s :=
  ⟨pc,live,h.resident.loaded o.entry o.image (o.exec s h.reach)⟩

theorem begin_run (o : Origin c initial) :
    let t := (firstState initial l)
    Step c (.body 15) initial (.body (firstTrace initial l.scratch.base)) t ∧
      Arrived c initial t ∧ Cursor initial 15 t ∧ Live t l ∧
      Opening l i code initial.mem (pushed initial 6).mem t.mem := by
  obtain ⟨run,cur,live,opened⟩ := opening o.entry o.v o.a o.sp o.sep o.input o.work o.peer o.ep
    o.read o.context o.write o.image
  have step := o.body (n := 15) run rfl
  refine ⟨step,⟨⟨_,_,Chain.single step⟩,firstState_platform initial l,opened.kept,?_⟩,cur,live,opened⟩
  intro q hit
  simp only [firstState,flagged,put_perm,update_perm]
  have free : ¬(localArea l).Contains q :=
    fun inside => (o.sep.text q hit).1 ((local_stack o.v).2 q inside)
  unfold localArea Layout.own at free
  rw [o.a,o.sp] at free
  change (pushed initial 6).mem.perm q = initial.mem.perm q
  unfold Memory.perm
  rw [show (pushed initial 6).mem.cells q = initial.mem.cells q from
    stack_prefix_outside (bytes := Bucket.ARM64.savedBytes initial 6) o.entry
      (by rw [Bucket.ARM64.saved_length]) free]

end Discv5.SendMessage.ARM64
