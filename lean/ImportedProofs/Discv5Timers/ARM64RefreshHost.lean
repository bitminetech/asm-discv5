import Equal.Discv5LookupStartARM64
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

structure TimerHost (c : Driver l i book d code initial) : Prop where
  callerImage : ImageLoaded initial.pc initial.mem
  callerCodeValid : (callerCode initial).Valid
  stackWrite : initial.mem.canWrite (stack initial).base 96 = true
  continuationSeparate : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ q, (callerCode initial).Contains q → code q
  read : (first initial).mem.canRead (l.scratch.base+8#64) 8 = true
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q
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

theorem TimerHost.boundary {c : Driver l i book d code initial}
    (host : TimerHost c) (origin : Start l i book d code initial) :
    Boundary c := by
  exact ⟨{
    origin := origin
    guard := host.guard
    skip_grant := host.skip_grant
    found_grant := host.found_grant
    empty_grant := host.empty_grant
    member_grant := host.member_grant
    activate_grant := host.activate_grant
    activate_access := host.activate_access
    activate_read := host.activate_read
    leave_read := host.leave_read
    done_host := host.done_host
    clear_host := host.clear_host
    copy_host := host.copy_host
    insert_host := host.insert_host
    launch_host := host.launch_host },host.fetch,host.data⟩

end Discv5.LookupStart.ARM64
