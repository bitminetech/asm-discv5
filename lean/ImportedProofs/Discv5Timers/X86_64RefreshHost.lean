import Equal.Discv5LookupStartX86_64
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

structure TimerHost (auth : MsgFinish.X86_64.Authority) (c : Driver l i book d code initial) : Prop where
  ownImage : ImageLoaded initial.rip initial.mem
  codeValid : (callerCode initial).Valid
  returnOutside : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ q, (callerCode initial).Contains q → code q
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q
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

theorem TimerHost.boundary {c : Driver l i book d code initial}
    (host : TimerHost auth c) (origin : Start l i book d code initial) :
    Boundary auth c := by
  exact ⟨{
    origin := origin
    guard := host.guard
    activate_access := host.activate_access
    done_host := host.done_host
    clear_host := host.clear_host
    copy_host := host.copy_host
    insert_host := host.insert_host
    launch_host := host.launch_host },host.fetch,host.data⟩

end Discv5.LookupStart.X86_64
