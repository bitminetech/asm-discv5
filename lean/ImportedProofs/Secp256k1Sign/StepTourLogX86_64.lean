import ImportedProofs.Secp256k1Sign.StepAgendaX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {root actions : Word} {v : Cpu}

structure PollPoint where
  pc : Word
  stack : Word
  work : Word
  cursor : Word
  limit : Word
  branch : Word

structure RoutePoint where
  ops : List Instr
  item : Word
  next : Word
  argument : Word
  target : Word

abbrev Iteration := PollPoint × Option RoutePoint

def watchPoll (s t : Cpu) : PollPoint :=
  ⟨s.rip,s.regs.rsp,s.regs.r13,position s,limit s,t.rip⟩

def watchRoute (s t : Cpu) : RoutePoint :=
  ⟨dispatchOps s,position s,position t,t.regs.rsi,t.rip⟩

def tourSchedule (base sp work finish : Word) (node : NodeId) (b : Stream) :
    Nat → List Event → List Iteration
  | n, [] => [(⟨base+610,sp,work,finish - BitVec.ofNat 64 n,finish,base+692⟩,none)]
  | n, e :: es =>
    let a := finish - BitVec.ofNat 64 n
    let target := ((dispatch node b e).map (fun c => site (commandEdge c))).getD 610
    (⟨base+610,sp,work,a,finish,base+616⟩,
      some ⟨issue ++ decisions (BitVec.ofNat 64 e.kind),a,a+BitVec.ofNat 64 e.size,
        if e.kind = 3 then a+16 else a,base+BitVec.ofNat 64 target⟩) ::
      tourSchedule base sp work finish node b (n-e.size) es

private theorem from_end {a stop : Word} (h : a.toNat + n = stop.toNat) :
    a = stop - BitVec.ofNat 64 n := by
  have sum : a + BitVec.ofNat 64 n = stop := by
    rw [show a = BitVec.ofNat 64 a.toNat from (BitVec.ofNat_toNat 64 a).symm,← BitVec.ofNat_add,h]
    exact BitVec.ofNat_toNat 64 stop
  rw [← sum,BitVec.add_sub_cancel]

theorem LoopAt.watch (h : LoopAt l A base sp work s b p n es)
    (after : AfterPoll l A base sp work t b p n es) :
    watchPoll s t = ⟨base+610,sp,work,limit s - BitVec.ofNat 64 n,limit s,
      base+(if es = [] then 692 else 616)⟩ := by
  rw [watchPoll,h.pc,h.stack,h.scratch,from_end h.cursor.position,after.pc]

theorem Selected.watch (h : Selected l A base sp work s t node b p n e es)
    (cur : AfterPoll l A base sp work s b p n (e :: es)) :
    let a := limit s - BitVec.ofNat 64 n
    watchRoute s t = ⟨issue ++ decisions (BitVec.ofNat 64 e.kind),a,a+BitVec.ofNat 64 e.size,
      if e.kind = 3 then a+16 else a,
      base+BitVec.ofNat 64 (((dispatch node b e).map (fun c => site (commandEdge c))).getD 610)⟩ := by
  have kind : kindWord s = BitVec.ofNat 64 e.kind := by
    have read := (cur.cursor.header (qword_view _ _ _)).2.1
    rw [← read,BitVec.ofNat_toNat]
    rfl
  dsimp only
  rw [watchRoute,dispatchOps,kind,h.data.position,h.data.argument,h.data.target,from_end cur.cursor.position]

/-- Each observation projects the source and destination of fetched code.
    Skipped shell events still produce a poll and a route. -/
inductive TourLog (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root work actions : Word) :
    Cpu → List (Option Command) → Cpu → List Iteration → Prop where
  | stop {s} (ran : Polled l A base s (poll s)) :
      TourLog l A base root work actions s [] (poll s) [(watchPoll s (poll s),none)]
  | more {s t u cmd rest xs} (one : Crossing l A base root work actions s cmd t)
      (tail : TourLog l A base root work actions t rest u xs) :
      TourLog l A base root work actions s (cmd :: rest) u
        ((watchPoll s (poll s),some (watchRoute (poll s) (issueEvent (poll s)))) :: xs)

theorem Tour.record (h : Tour l A base sp root work actions node b s p n es t) :
    TourLog l A base root work actions s (es.map (dispatch node b)) t
      (tourSchedule base sp work (limit s) node b n es) := by
  induction h with
  | stop before test _ last =>
    have log := TourLog.stop (root := root) (work := work) (actions := actions) test
    rw [before.watch last] at log
    simpa only [tourSchedule,List.map_nil,if_true] using log
  | more before after fixed returned choice one _ ih =>
    rw [returned,fixed] at ih
    have log := TourLog.more one ih
    rw [before.watch after,choice.watch after,fixed] at log
    simpa only [tourSchedule,List.map_cons,List.cons_ne_nil,if_false] using log

theorem tourSchedule_length (base sp work finish : Word) (node : NodeId) (b : Stream)
    (n : Nat) (es : List Event) :
    (tourSchedule base sp work finish node b n es).length = es.length+1 := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih => simp only [tourSchedule,List.length_cons,ih]

end Discv5.Step.X86_64
