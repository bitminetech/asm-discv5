import ImportedProofs.Discv5LookupStart.ARM64FullRule
import ImportedProofs.Discv5LookupStart.ARM64ClearRule
import ImportedProofs.Discv5LookupStart.ARM64ChildRule
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Entry (c : Driver l i book d code initial) : Prop where
  origin : Start l i book d code initial
  guard : ∀ op s, Reached c op s → Guard initial s
  skip_grant : ∀ (k : Fin 4) s, Reached c (.body (.inspect k.val)) s →
    Inv l i book d code initial (.search k.val) s →
    s.mem.canRead ((lookupArea l k).base+32) 8 = true
  found_grant : ∀ (k : Fin 4) s, Reached c (.body (.inspect k.val)) s →
    Inv l i book d code initial (.search k.val) s →
    s.mem.canRead ((lookupArea l k).base+32) 8 = true
  empty_grant : ∀ (k : Fin 4) (n : Nat) s, Reached c (.body (.member n)) s →
    Inv l i book d code initial (.scan k n) s →
    n < NodeFind.slotCount →
    s.mem.canRead ((memberArea l n).base+104) 1 = true
  member_grant : ∀ (k : Fin 4) (n : Nat) s, Reached c (.body (.member n)) s →
    Inv l i book d code initial (.scan k n) s →
    n < NodeFind.slotCount →
    s.mem.canRead ((memberArea l n).base+104) 1 = true
  activate_grant : ∀ (k : Fin 4) s, Reached c (.body (.activate k)) s →
    Inv l i book d code initial (.copied k) s →
    s.mem.canWrite ((lookupArea l k).base+32) 8 = true
  activate_access : ∀ (k : Fin 4) s, Reached c (.body (.activate k)) s →
    Inv l i book d code initial (.copied k) s →
    Guard initial (activate initial.pc (lookupArea l k).base s)
  activate_read : ∀ (k : Fin 4) s, Reached c (.body (.activate k)) s →
    Inv l i book d code initial (.copied k) s →
    (activate initial.pc (lookupArea l k).base s).mem.canRead (l.scratch.base+8#64) 8 = true
  leave_read : ∀ s, Reached c (.body .leave) s →
    Inv l i book d code initial .leave s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  done_host : ∀ s, Reached c .done s →
    Inv l i book d code initial (.search 4) s →
    DoneMapping i.capacity (emit_doneCall initial.pc s) code
  clear_host : ∀ (k : Fin 4) s, Reached c (.clear k) s →
    Inv l i book d code initial (.found k) s →
    RequestStart.ARM64.ClearMapping (zeroCall initial.pc s) (reserve l code)
  copy_host : ∀ (k : Fin 4) s, Reached c (.copy k) s →
    Inv l i book d code initial (.cleared k) s →
    CopyMapping (copyCall initial.pc s) (reserve l code)
  insert_host : ∀ (k : Fin 4) (n : Nat) s, Reached c (.insert k n) s →
    Inv l i book d code initial (.insert k n) s →
    n < NodeFind.slotCount →
    InsertMapping (candidate_insertCall initial.pc s) code
  launch_host : ∀ (k : Fin 4) s, Reached c (.advance k) s →
    Inv l i book d code initial (.scan k NodeFind.slotCount) s →
    LookupAdvance.ARM64.SeedHost (c.advance k (lookup_advanceCall initial.pc s))

variable {c : Driver l i book d code initial}

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge i) (route i) initial (Inv l i book d code initial) := by
  have o := h.origin
  intro x op y edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o
  | skip k live =>
    exact skip_rule o live w (h.guard _ _ before) (h.skip_grant k _ before w)
  | found k hit =>
    exact found_rule o hit w (h.guard _ _ before) (h.found_grant k _ before w)
  | advance k =>
    exact advance_rule o w (h.guard _ _ before)
  | empty k n bound miss =>
    exact empty_rule o bound miss w (h.guard _ _ before) (h.empty_grant k n _ before w bound)
  | member k n bound hit =>
    exact member_rule o bound hit w (h.guard _ _ before) (h.member_grant k n _ before w bound)
  | step k n bound =>
    exact step_rule o bound w (h.guard _ _ before)
  | activate k =>
    exact activate_rule o w (h.guard _ _ before) (h.activate_grant k _ before w) (h.activate_access k _ before w) (h.activate_read k _ before w)
  | full =>
    exact full_rule o w (h.guard _ _ before)
  | leave =>
    exact leave_rule o w (h.guard _ _ before) (h.leave_read _ before w)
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

theorem Entry.complete (h : Entry c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit c) (route i) initial es t ∧
      Returned initial t ∧ Outcome l i book d code initial.mem t.mem (reference i) ∧
      ∀ q, code q → t.mem.read8 q = initial.mem.read8 q :=
  h.rules.complete (program_path i) rfl
end Discv5.LookupStart.ARM64
