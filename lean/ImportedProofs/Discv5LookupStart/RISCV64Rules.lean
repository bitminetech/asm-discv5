import ImportedProofs.Discv5LookupStart.RISCV64FullRule
import ImportedProofs.Discv5LookupStart.RISCV64ClearRule
import ImportedProofs.Discv5LookupStart.RISCV64ChildRule
noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Entry (c : Driver p base l i book d code initial) : Prop where
  origin : Start p base l i book d code initial
  guard : ∀ op s, Reached c op s → Guard p base initial s
  skip_grant : ∀ (k : Fin 4) s, Reached c (.body (.inspect k.val)) s →
    Inv p base l i book d code initial (.search k.val) s →
    WordRead p (put s .nextPC (fallPC base 21)) ((lookupArea l k).base+32)
  found_grant : ∀ (k : Fin 4) s, Reached c (.body (.inspect k.val)) s →
    Inv p base l i book d code initial (.search k.val) s →
    WordRead p (put s .nextPC (fallPC base 21)) ((lookupArea l k).base+32)
  empty_grant : ∀ (k : Fin 4) (n : Nat) s, Reached c (.body (.member n)) s →
    Inv p base l i book d code initial (.scan k n) s →
    n < NodeFind.slotCount →
    ByteRead p (put s .nextPC (fallPC base 45)) ((memberArea l n).base+104)
  member_grant : ∀ (k : Fin 4) (n : Nat) s, Reached c (.body (.member n)) s →
    Inv p base l i book d code initial (.scan k n) s →
    n < NodeFind.slotCount →
    ByteRead p (put s .nextPC (fallPC base 45)) ((memberArea l n).base+104)
  activate_grant : ∀ (k : Fin 4) s, Reached c (.body (.activate k)) s →
    Inv p base l i book d code initial (.copied k) s →
    Bucket.RISCV64.OrdinaryWordWrite (put (advanceData s (sitePC base 39) .x5 1) .nextPC (fallPC base 39))
      ((lookupArea l k).base+32) (p.physical ((lookupArea l k).base+32))
  activate_aligned : ∀ (k : Fin 4) s, Reached c (.body (.activate k)) s →
    Inv p base l i book d code initial (.copied k) s →
    ((lookupArea l k).base+32).toNat % 8 = 0
  activate_map : ∀ (k : Fin 4) s, Reached c (.body (.activate k)) s →
    Inv p base l i book d code initial (.copied k) s →
    Mapped p l (reserve l code) ((lookupArea l k).base+32) 8
  activate_access : ∀ (k : Fin 4) s, Reached c (.body (.activate k)) s →
    Inv p base l i book d code initial (.copied k) s →
    Guard p base initial (activate p base (lookupArea l k).base s)
  activate_read : ∀ (k : Fin 4) s, Reached c (.body (.activate k)) s →
    Inv p base l i book d code initial (.copied k) s →
    WordRead p (put (activate p base (lookupArea l k).base s) .nextPC (fallPC base 40)) (l.scratch.base+8#64)
  leave_platform : ∀ s, Reached c (.body .leave) s →
    Inv p base l i book d code initial .leave s →
    ExitPlatform p initial s base
  done_host : ∀ s, Reached c .done s →
    Inv p base l i book d code initial (.search 4) s →
    DoneMapping p (emit_doneCall s base l.scratch.base (source initial)) (childPC base .emit_done) code
  clear_host : ∀ (k : Fin 4) s, Reached c (.clear k) s →
    Inv p base l i book d code initial (.found k) s →
    RequestStart.RISCV64.ClearMapping p (childPC base .zero) (zeroCall s base (lookupArea l k).base) (reserve l code)
  copy_host : ∀ (k : Fin 4) s, Reached c (.copy k) s →
    Inv p base l i book d code initial (.cleared k) s →
    CopyMapping p (childPC base .copy) (copyCall s base (lookupArea l k).base (source initial)) (reserve l code)
  insert_host : ∀ (k : Fin 4) (n : Nat) s, Reached c (.insert k n) s →
    Inv p base l i book d code initial (.insert k n) s →
    n < NodeFind.slotCount →
    InsertMapping p (candidate_insertCall s base l.scratch.base (lookupArea l k).base (memberArea l n).base) (childPC base .candidate_insert) code
  launch_host : ∀ (k : Fin 4) s, Reached c (.advance k) s →
    Inv p base l i book d code initial (.scan k NodeFind.slotCount) s →
    LookupAdvance.RISCV64.SeedHost (c.advance k (lookup_advanceCall s base l.scratch.base (lookupArea l k).base))

variable {c : Driver p base l i book d code initial}

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge i) (route i) initial (Inv p base l i book d code initial) := by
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
    exact activate_rule o w (h.guard _ _ before) (h.activate_grant k _ before w) (h.activate_aligned k _ before w) (h.activate_map k _ before w) (h.activate_access k _ before w) (h.activate_read k _ before w)
  | full =>
    exact full_rule o w (h.guard _ _ before)
  | leave =>
    exact leave_rule o w (h.leave_platform _ before w)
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
      Returned initial t ∧ Outcome l i book d code (ramView p initial) (ramView p t) (reference i) ∧
      ∀ q, code q → (ramView p t).read8 q = (ramView p initial).read8 q :=
  h.rules.complete (program_path i) rfl
end Discv5.LookupStart.RISCV64
