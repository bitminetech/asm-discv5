import ImportedProofs.Secp256k1Sign.StepAgendaARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {root actions : Word} {v : State}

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

def watchPoll (s t : State) : PollPoint :=
  ⟨s.pc,s.sp,(s.readReg64 (.gpr 22)),position s,limit s,t.pc⟩

def watchRoute (s t : State) : RoutePoint :=
  ⟨dispatchOps s,position s,position t,t.readReg64 .x1,t.pc⟩

def tourSchedule (base sp work finish : Word) (node : NodeId) (b : Stream) :
    Nat → List Event → List Iteration
  | n, [] => [(⟨base+560,sp,work,finish - BitVec.ofNat 64 n,finish,base+660⟩,none)]
  | n, e :: es =>
    let a := finish - BitVec.ofNat 64 n
    let target := ((dispatch node b e).map (fun c => site (commandEdge c))).getD 560
    (⟨base+560,sp,work,a,finish,base+568⟩,
      some ⟨issue ++ decisions (BitVec.ofNat 64 e.kind),a,a+BitVec.ofNat 64 e.size,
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
    watchPoll s t = ⟨base+560,sp,work,limit s - BitVec.ofNat 64 n,limit s,
      base+(if es = [] then 660 else 568)⟩ := by
  rw [watchPoll,h.pc,h.stack,h.scratch,from_end h.cursor.position,after.pc]

theorem Selected.watch (h : Selected l base sp work s t node b p n e es)
    (cur : AfterPoll l base sp work s b p n (e :: es)) :
    let a := limit s - BitVec.ofNat 64 n
    watchRoute s t = ⟨issue ++ decisions (BitVec.ofNat 64 e.kind),a,a+BitVec.ofNat 64 e.size,
      if e.kind = 3 then a+16 else a,
      base+BitVec.ofNat 64 (((dispatch node b e).map (fun c => site (commandEdge c))).getD 560)⟩ := by
  have kind : kindWord s = BitVec.ofNat 64 e.kind := by
    have read := (cur.cursor.header (word_view _ _ _)).2.1
    rw [← read,BitVec.ofNat_toNat]
    rfl
  dsimp only
  rw [watchRoute,dispatchOps,kind,h.data.position,h.data.argument,h.data.target,from_end cur.cursor.position]

/-- Each observation projects the source and destination of fetched code.
    Skipped shell events still produce a poll and a route. -/
inductive TourLog (l : LinkLayout) (base root work actions : Word) :
    State → List (Option Command) → State → List Iteration → Prop where
  | stop {s} (ran : Polled l base s (poll s)) :
      TourLog l base root work actions s [] (poll s) [(watchPoll s (poll s),none)]
  | more {s t u cmd rest xs} (one : Crossing l base root work actions s cmd t)
      (tail : TourLog l base root work actions t rest u xs) :
      TourLog l base root work actions s (cmd :: rest) u
        ((watchPoll s (poll s),some (watchRoute (poll s) (issueEvent (poll s)))) :: xs)

theorem Tour.record (h : Tour l base sp root work actions node b s p n es t) :
    TourLog l base root work actions s (es.map (dispatch node b)) t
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

end Discv5.Step.ARM64
