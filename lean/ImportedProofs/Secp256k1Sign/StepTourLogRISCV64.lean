import ImportedProofs.Secp256k1Sign.StepAgendaRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {root actions : Word} {v : CPU}

structure PollPoint where
  pc : Word
  stack : Word
  work : Word
  cursor : Word
  limit : Word
  branch : Word

structure RoutePoint where
  ops : List Operation
  item : Word
  next : Word
  argument : Word
  target : Word

abbrev Iteration := PollPoint × Option RoutePoint

def watchPoll (s t : CPU) : PollPoint :=
  ⟨s.pc,s.reg 2,(s.reg 20),s.reg 22,s.reg 23,t.pc⟩

def watchRoute (s t : CPU) : RoutePoint :=
  ⟨dispatchOps s,s.reg 22,t.reg 22,t.reg 11,t.pc⟩

def tourSchedule (base sp work finish : Word) (node : NodeId) (b : Stream) :
    Nat → List Event → List Iteration
  | n, [] => [(⟨base+444,sp,work,finish - BitVec.ofNat 64 n,finish,base+516⟩,none)]
  | n, e :: es =>
    let a := finish - BitVec.ofNat 64 n
    let target := ((dispatch node b e).map (fun c => site (commandEdge c))).getD 444
    (⟨base+444,sp,work,a,finish,base+448⟩,
      some ⟨(issue.map ordinary) ++ decisions (BitVec.ofNat 64 e.kind),a,a+BitVec.ofNat 64 e.size,
        if e.kind = 3 then a+16 else a,base+BitVec.ofNat 64 target⟩) ::
      tourSchedule base sp work finish node b (n-e.size) es

private theorem from_end {a stop : Word} (h : a.toNat + n = stop.toNat) :
    a = stop - BitVec.ofNat 64 n := by
  have sum : a + BitVec.ofNat 64 n = stop := by
    rw [show a = BitVec.ofNat 64 a.toNat from (BitVec.ofNat_toNat 64 a).symm,← BitVec.ofNat_add,h]
    exact BitVec.ofNat_toNat 64 stop
  rw [← sum,BitVec.add_sub_cancel]

theorem LoopAt.watch (h : LoopAt l base sp work s b p n es)
    (after : AfterPoll l base sp work t b p n es) :
    watchPoll s t = ⟨base+444,sp,work,s.reg 23 - BitVec.ofNat 64 n,s.reg 23,
      base+(if es = [] then 516 else 448)⟩ := by
  rw [watchPoll,h.pc,h.stack,h.scratch,from_end h.cursor.position,after.pc]

theorem Selected.watch (h : Selected l base sp work s t node b p n e es)
    (cur : AfterPoll l base sp work s b p n (e :: es)) :
    let a := s.reg 23 - BitVec.ofNat 64 n
    watchRoute s t = ⟨(issue.map ordinary) ++ decisions (BitVec.ofNat 64 e.kind),a,a+BitVec.ofNat 64 e.size,
      if e.kind = 3 then a+16 else a,
      base+BitVec.ofNat 64 (((dispatch node b e).map (fun c => site (commandEdge c))).getD 444)⟩ := by
  have kind : kindWord s = BitVec.ofNat 64 e.kind := by
    have read := (cur.cursor.header (word_view _ _ _)).2.1
    rw [← read,BitVec.ofNat_toNat]
    rfl
  dsimp only
  rw [watchRoute,dispatchOps,kind,h.data.position,h.data.argument,h.data.target,from_end cur.cursor.position]

/-- Each observation projects the source and destination of fetched code.
    Skipped shell events still produce a poll and a route. -/
inductive TourLog (l : LinkLayout) (base root work actions : Word) :
    CPU → List (Option Command) → CPU → List Iteration → Prop where
  | stop {s} (ran : Polled l base s (poll s)) :
      TourLog l base root work actions s [] (poll s) [(watchPoll s (poll s),none)]
  | more {s t u cmd rest xs} (one : Crossing l base root work actions s cmd t)
      (tail : TourLog l base root work actions t rest u xs) :
      TourLog l base root work actions s (cmd :: rest) u
        ((watchPoll s (poll s),some (watchRoute (poll s) (issueEvent (poll s)))) :: xs)

theorem Tour.record (h : Tour l base sp root work actions node b s p n es t) :
    TourLog l base root work actions s (es.map (dispatch node b)) t
      (tourSchedule base sp work (s.reg 23) node b n es) := by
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

end Discv5.Step.RISCV64
