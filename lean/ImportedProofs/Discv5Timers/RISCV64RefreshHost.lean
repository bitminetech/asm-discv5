import Equal.Discv5LookupStartRISCV64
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

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite Stable)

structure TimerHost (c : Driver p base l i book d code initial) : Prop where
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link initial)
  callerLoaded : ImageMapped (view p initial) base linkedBytes
  integerM : ∀ t, Stable p initial t → (currentlyEnabled .Ext_M).run t = .ok true t
  optionalM : ∀ t, Stable p initial t → ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  profile : ∀ t, Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Stable p initial t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Stable p initial t → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack initial).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  image : ∀ q, (callerCode base).Contains q → code q
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem → Ready p t base (link initial)
  read : WordRead p (put (first p base initial l) .nextPC (fallPC base 16)) (l.scratch.base+8#64)
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q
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

theorem TimerHost.boundary {c : Driver p base l i book d code initial}
    (host : TimerHost c) (origin : Start p base l i book d code initial) :
    Boundary c := by
  exact ⟨{
    origin := origin
    guard := host.guard
    skip_grant := host.skip_grant
    found_grant := host.found_grant
    empty_grant := host.empty_grant
    member_grant := host.member_grant
    activate_grant := host.activate_grant
    activate_aligned := host.activate_aligned
    activate_map := host.activate_map
    activate_access := host.activate_access
    activate_read := host.activate_read
    leave_platform := host.leave_platform
    done_host := host.done_host
    clear_host := host.clear_host
    copy_host := host.copy_host
    insert_host := host.insert_host
    launch_host := host.launch_host },host.fetch,host.data⟩

end Discv5.LookupStart.RISCV64
