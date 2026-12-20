import ImportedProofs.Secp256k1Sign.RecordStageX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.X86_64 (Event)
open Discv5.RLPBytes.X86_64 (Access Authority)

set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

def setupEvents (l : LinkLayout) (part : Part) (s : Cpu) :=
  parentTrace (args part ++ [branch part.edge l]) s

structure RoundEvents where
  test : List Event
  offset : List Event
  setupKey : List Event
  key : List Access
  setupValue : List Event
  value : List Access
  step : List Event

def RoundEvents.ticks (r : RoundEvents) :=
  r.test.length + r.offset.length + r.setupKey.length + r.key.length +
    r.setupValue.length + r.value.length + r.step.length

inductive Round (auth : Authority) (l : LinkLayout) (base state work : Val) (x : Input) (sk : Vector UInt8 32)
    (i : Nat) (e : EntrySet.Entry) : Cpu → RoundEvents → Cpu → Prop where
  | pair {s a b c d : Cpu} {key value : List Access}
      (start : Head base state work x sk i (base + 35) (prefixBytes x i) s)
      (test : (execute gate s).rip = base + 44)
      (first : FieldRun auth l base state work x sk i e .key (execute locate (execute gate s)) a b key)
      (second : FieldRun auth l base state work x sk i e .value b c d value) :
      Round auth l base state work x sk i e s
        ⟨parentTrace gate s,parentTrace locate (execute gate s),
        setupEvents l .key (execute locate (execute gate s)),key,setupEvents l .value b,value,
        parentTrace advance d⟩ (execute advance d)

variable {base state work : Val} {l : LinkLayout} {x : Input} {i : Nat} {e : EntrySet.Entry}
  {sk : Vector UInt8 32} {s t : Cpu} {events : RoundEvents} {auth : Authority}

theorem Head.round (l : LinkLayout) (start : Head base state work x sk i (base + 35) (prefixBytes x i) s)
    (g : LoopGrant auth base state work) (it : Iteration x i e) :
    ∃ events t, Round auth l base state work x sk i e s events t ∧
      Head base state work x sk (i+1) (base + 35) (prefixBytes x (i+1)) t := by
  have inside := (List.getElem?_eq_some_iff.mp it.present).choose
  have small : x.entries.length ≤ 16 := start.table.valid.1
  obtain ⟨stay,idx,test⟩ := gate_effect start.live start.atPC g.branchEnd start.table start.stateReg
    start.index (by omega)
  rw [if_neg (by omega : i ≠ x.entries.length)] at test
  have current := start.keep stay test (idx.trans start.index)
  obtain ⟨stable,pc,index,slot⟩ := locate_effect current.live current.atPC current.stateReg current.index (by omega)
  have k := current.keep stable pc (index.trans current.index)
  obtain ⟨a,b,key,first⟩ := Head.field (part := .key) l it g k slot
  obtain ⟨c,d,value,second⟩ := Head.field (part := .value) l it g first.next first.kept
  obtain ⟨kept,back,next⟩ := advance_effect second.next.live second.next.atPC g.branchLoop second.next.index
  refine ⟨_,_,.pair start test first second,?_⟩
  rw [it.cursor]
  exact second.next.keep kept back next

theorem Round.bound (run : Round auth l base state work x sk i e s events t) :
    events.ticks ≤ 246 := by
  cases run with
  | @pair a b c d key value start test first second =>
    have kb : key.length ≤ 76 + e.key.length := first.bound
    have vb : value.length ≤ 76 + e.value.length := second.bound
    have it := first.pos.iteration
    have k := it.keyLength.2
    have v := it.valueLength
    simp only [RoundEvents.ticks,setupEvents,parent_trace_length]
    change 2 + 2 + 4 + key.length + 4 + value.length + 2 ≤ 246
    omega

inductive Rounds (auth : Authority) (l : LinkLayout) (base state work : Val) (x : Input) (sk : Vector UInt8 32)
    (start : Cpu) : Nat → List RoundEvents → Cpu → Prop where
  | zero : Rounds auth l base state work x sk start 0 [] start
  | succ {j e history s events t}
      (prev : Rounds auth l base state work x sk start j history s) (it : Iteration x j e)
      (one : Round auth l base state work x sk j e s events t) :
      Rounds auth l base state work x sk start (j+1) (history ++ [events]) t

theorem encode_fields (l : LinkLayout)
    (start : Head base state work x sk 0 (base + 35) (prefixBytes x 0) s)
    (grant : LoopGrant auth base state work) :
    ∃ history t, Rounds auth l base state work x sk s x.entries.length history t ∧
      (execute gate t).mem = t.mem ∧
      Head base state work x sk x.entries.length (base + 95) (payload x) (execute gate t) := by
  have all := encode_loop start.table.valid (fun j buf =>
    ∃ history t, Rounds auth l base state work x sk s j history t ∧
      Head base state work x sk j (base + 35) buf t)
    (by rw [← prefix_zero]; exact ⟨[],s,.zero,start⟩)
    (by
      rintro j e it ⟨history,t,ran,head⟩
      obtain ⟨ev,u,step,next⟩ := head.round l grant it
      rw [← it.cursor]
      exact ⟨_,u,.succ ran it step,next⟩)
  obtain ⟨history,t,ran,head⟩ := all
  obtain ⟨stable,idx,pc⟩ := gate_effect head.live head.atPC grant.branchEnd head.table
    head.stateReg head.index (Nat.le_refl _)
  rw [if_pos rfl] at pc
  exact ⟨_,t,ran,stable.memory,head.keep stable pc (idx.trans head.index)⟩

theorem Rounds.bound {history : List RoundEvents}
    (run : Rounds auth l base state work x sk s i history t) :
    history.length = i ∧ (history.map RoundEvents.ticks).sum ≤ 246 * i := by
  induction run with
  | zero => simp
  | succ prev it one ih =>
    have limit := one.bound
    simp only [List.length_append,List.length_singleton,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

end Discv5.RecordBuild.X86_64
