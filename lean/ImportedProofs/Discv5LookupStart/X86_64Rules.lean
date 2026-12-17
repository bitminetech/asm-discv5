import ImportedProofs.Discv5LookupStart.X86_64FullRule
import ImportedProofs.Discv5LookupStart.X86_64ClearRule
import ImportedProofs.Discv5LookupStart.X86_64ChildRule
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Entry (auth : MsgFinish.X86_64.Authority) (c : Driver l i book d code initial) : Prop where
  origin : Start l i book d code initial
  guard : ∀ op s, Reached c op s → Guard initial s
  activate_access : ∀ (k : Fin 4) s, Reached c (.body (.activate k)) s →
    Inv l i book d code initial (.copied k) s →
    Guard initial (activate initial.rip (lookupArea l k).base s)
  done_host : ∀ s, Reached c .done s →
    Inv l i book d code initial (.search 4) s →
    DoneMapping (LookupAdvance.X86_64.doneGrant auth) (emit_doneCall initial.rip s) code
  clear_host : ∀ (k : Fin 4) s, Reached c (.clear k) s →
    Inv l i book d code initial (.found k) s →
    RequestStart.X86_64.ClearMapping auth (zeroCall initial.rip s) (reserve l code)
  copy_host : ∀ (k : Fin 4) s, Reached c (.copy k) s →
    Inv l i book d code initial (.cleared k) s →
    CopyMapping auth (copyCall initial.rip s) (reserve l code)
  insert_host : ∀ (k : Fin 4) (n : Nat) s, Reached c (.insert k n) s →
    Inv l i book d code initial (.insert k n) s →
    n < NodeFind.slotCount →
    InsertMapping (insertGrant auth) (candidate_insertCall initial.rip s) code
  launch_host : ∀ (k : Fin 4) s, Reached c (.advance k) s →
    Inv l i book d code initial (.scan k NodeFind.slotCount) s →
    LookupAdvance.X86_64.SeedHost auth (c.advance k (lookup_advanceCall initial.rip s))

variable {c : Driver l i book d code initial}

theorem Entry.rules (h : Entry auth c) :
    Rules (Step c) (Audit auth c) (Edge i) (route i) initial (Inv l i book d code initial) := by
  have o := h.origin
  intro x op y edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o
  | skip k live =>
    exact skip_rule o live w (h.guard _ _ before)
  | found k hit =>
    exact found_rule o hit w (h.guard _ _ before)
  | advance k =>
    exact advance_rule o w (h.guard _ _ before)
  | empty k n bound miss =>
    exact empty_rule o bound miss w (h.guard _ _ before)
  | member k n bound hit =>
    exact member_rule o bound hit w (h.guard _ _ before)
  | step k n bound =>
    exact step_rule o bound w (h.guard _ _ before)
  | activate k =>
    exact activate_rule o w (h.guard _ _ before) (h.activate_access k _ before w)
  | full =>
    exact full_rule o w (h.guard _ _ before)
  | leave =>
    exact leave_rule o w (h.guard _ _ before)
  | done fullTable =>
    exact done_rule o fullTable w (h.guard _ _ before) (h.done_host _ before w)
  | clear k =>
    exact clear_rule o w (h.guard _ _ before) (h.clear_host k _ before w)
  | copy k =>
    exact copy_rule o w (h.guard _ _ before) (h.copy_host k _ before w)
  | insert k n small hit =>
    exact insert_rule o small hit w (h.guard _ _ before) (h.insert_host k n _ before w small)
  | launch k =>
    exact launch_rule o w (h.guard _ _ before) (h.launch_host k _ before w)

theorem Entry.complete (h : Entry auth c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit auth c) (route i) initial es t ∧
      Returned initial t ∧ Outcome l i book d code (byteView initial.mem) (byteView t.mem) (reference i) ∧
      ∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q :=
  h.rules.complete (program_path i) rfl
end Discv5.LookupStart.X86_64
