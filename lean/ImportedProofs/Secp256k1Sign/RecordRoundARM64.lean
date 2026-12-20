import ImportedProofs.Secp256k1Sign.RecordStageARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Baseline (Address)
open Discv5.RLPBytes.ARM64 (Access)

set_option maxRecDepth 26000
set_option maxHeartbeats 2200000

def setupEvents (l : LinkLayout) (part : Part) (s : State) :=
  decodedEvents (args part ++ [branch l part.edge]) s

def forwardEvents (s : State) := decodedEvents (advance ++ [.bCond .NE (-32)]) s

structure RoundEvents where
  setupKey : List InstructionObservation
  key : List Access
  setupValue : List InstructionObservation
  value : List Access
  step : List InstructionObservation

def RoundEvents.ticks (r : RoundEvents) :=
  r.setupKey.length + r.key.length + r.setupValue.length + r.value.length + r.step.length

inductive Round (l : LinkLayout) (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (i : Nat) (e : EntrySet.Entry) : State → RoundEvents → State → Prop where
  | pair {s a b c d : State} {key value : List Access}
      (first : FieldRun l base state work x sk i e .key s a b key)
      (second : FieldRun l base state work x sk i e .value b c d value) :
      Round l base state work x sk i e s
        ⟨setupEvents l .key s,key,setupEvents l .value b,value,forwardEvents d⟩ (forward d)

variable {base state work : Address} {l : LinkLayout} {x : Input} {i : Nat} {e : EntrySet.Entry}
  {sk : Vector UInt8 32} {s t : State} {events : RoundEvents}

theorem LoopHead.round (start : LoopHead base state work x sk i (prefixBytes x i) s)
    (grant : LoopGrant l base state work s.mem) (it : Iteration x i e) :
    ∃ events t, Round l base state work x sk i e s events t ∧
      LoopHead base state work x sk (i+1) (prefixBytes x (i+1)) t ∧ LoopGrant l base state work t.mem := by
  have k : FieldStage l base state work x sk i (base + startOff .key) (Part.key.prefix x i e) s := by
    refine ⟨grant,?_,start.live,start.stack,start.input,start.cursor,start.stateReg,start.remaining,
      start.slot,start.prior⟩
    rw [start.pc,atLoop,it.remaining,if_neg (by omega)]
    rfl
  obtain ⟨a,b,key,first⟩ := FieldStage.run it k
  have v : FieldStage l base state work x sk i (base + startOff .value) (Part.value.prefix x i e) b := by
    have next := first.next
    rw [resume,BitVec.add_assoc] at next
    exact next
  obtain ⟨c,d,value,second⟩ := FieldStage.run it v
  have last := second.next
  have pc : d.pc = base + 0x54 := by rw [last.atPC,resume,BitVec.add_assoc];rfl
  have count : x.entries.length ≤ 16 := last.table.valid.1
  have left := last.left
  rw [it.remaining] at left
  have mem := (forward_effect _ (by omega) pc left).2.2.2.1
  refine ⟨_,_,.pair first second,next_head it pc last.live last.stack last.table ?_
    last.stateReg last.left last.slot ?_,mem.symm ▸ last.grant⟩
  · rw [it.cursor];exact last.cursor
  · rw [it.cursor];exact last.prior

theorem Round.bound (run : Round l base state work x sk i e s events t) :
    events.ticks ≤ 511 := by
  cases run with
  | @pair a b c d key value first second =>
    have kb : key.length ≤ 51 + 5 * e.key.length := first.bound
    have vb : value.length ≤ 51 + 5 * e.value.length := second.bound
    have it := first.pos.iteration
    have k := it.keyLength.2
    have v := it.valueLength
    change 3 + key.length + 3 + value.length + 3 ≤ 511
    omega

inductive Rounds (l : LinkLayout) (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (start : State) : Nat → List RoundEvents → State → Prop where
  | zero : Rounds l base state work x sk start 0 [] start
  | succ {j e history s events t}
      (prev : Rounds l base state work x sk start j history s) (it : Iteration x j e)
      (one : Round l base state work x sk j e s events t) :
      Rounds l base state work x sk start (j+1) (history ++ [events]) t

theorem encode_fields (start : LoopHead base state work x sk 0 (prefixBytes x 0) s)
    (grant : LoopGrant l base state work s.mem) :
    ∃ history t, Rounds l base state work x sk s x.entries.length history t ∧
      LoopHead base state work x sk x.entries.length (payload x) t ∧ LoopGrant l base state work t.mem := by
  apply encode_loop start.input.valid (fun j buf =>
    ∃ history t, Rounds l base state work x sk s j history t ∧
      LoopHead base state work x sk j buf t ∧ LoopGrant l base state work t.mem)
  · rw [← prefix_zero]; exact ⟨[],s,.zero,start,grant⟩
  · rintro j e it ⟨history,t,ran,head,loan⟩
    obtain ⟨ev,u,step,next,renewed⟩ := head.round loan it
    rw [← it.cursor]
    exact ⟨_,u,.succ ran it step,next,renewed⟩

theorem Rounds.bound {history : List RoundEvents}
    (run : Rounds l base state work x sk s i history t) :
    history.length = i ∧ (history.map RoundEvents.ticks).sum ≤ 511 * i := by
  induction run with
  | zero => simp
  | succ prev it one ih =>
    have limit := one.bound
    simp only [List.length_append,List.length_singleton,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

end Discv5.RecordBuild.ARM64
