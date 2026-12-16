import ImportedProofs.Discv5SendMessage.Rights
import ImportedProofs.Discv5SendMessage.RISCV64Whole
import ImportedProofs.Discv5SendMessage.RISCV64ScanLabels

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite Access)

variable {initial t : Machine} {c : Context p l i code}

theorem labels_checked (o : Origin c initial) :
    Every (Inspected l (callerCode c.base).Contains) (labels c.base l initial i) := by
  have choose : Every (Inspected l (callerCode c.base).Contains) (branchLabels c.base l (selected i)) := by
    cases found : selected i with
    | none => exact miss_inspected o
    | some j => exact hit_inspected o (selected_bound found)
  have last : Every (Inspected l (callerCode c.base).Contains) (queueLabels c.base i) := by
    unfold queueLabels
    split
    · exact queue_inspected o
    · exact .nil
  exact ((((front_inspected o).append choose).append (encoder_inspected o)).append last).append
    (exit_inspected o)

def Wrapper (es : List Event) (access : Access) : Prop :=
  ∃ xs, .body xs ∈ es ∧ access ∈ xs

theorem Recorded.guards {ls es} (records : Recorded c initial ls es)
    (checked : Every (Inspected l (callerCode c.base).Contains) ls) {e : Access} (use : Wrapper es e) :
    Authorized l (callerCode c.base).Contains e := by
  induction records with
  | nil => obtain ⟨_,h,_⟩ := use; cases h
  | cons head _ ih =>
    cases checked with
    | cons valid rest =>
      obtain ⟨xs,body,inside⟩ := use
      rcases List.mem_cons.mp body with eq|later
      · subst_vars
        cases head with
        | body same => cases same; exact Every.member valid inside
        | draw _ _ step => cases step
        | copy _ _ step => cases step
        | find _ _ _ step => cases step
        | storeBE _ _ step => cases step
        | encode _ step => cases step
        | send _ _ _ step => cases step
      · exact ih rest ⟨_,later,inside⟩

theorem wrapper_safe {es} (h : Invocation c initial) (run : Execution c initial es t) :
    ∀ e, Wrapper es e → Authorized l (callerCode c.base).Contains e :=
  fun _ he => (correct h run).1.guards (labels_checked h.origin) he

def Fetches (e : Access) (ok : Address → Prop) :=
  ∀ g ∈ e.granules, ∀ n < g.2, ok (g.1 + BitVec.ofNat 64 n)

theorem wrapper_permissions {es read write exec} (h : Invocation c initial)
    (run : Execution c initial es t) (rights : Rights l (callerCode c.base).Contains read write exec) :
    ∀ e, Wrapper es e → Fetches e exec ∧ Covers read e.read ∧ Covers write e.write := by
  intro e used
  have ok := wrapper_safe h run e used
  exact ⟨fun g hg n hn => rights.text _ (ok.fetch g hg n hn),rights.readable ok.read,rights.writable ok.write⟩

theorem wrapper_private {es read write} (h : Invocation c initial)
    (run : Execution c initial es t) (peer : Compatible l code read write) :
    ∀ e, Wrapper es e → Fetches e (fun a => ¬ write a) ∧
      Covers (fun a => ¬ write a) e.read ∧ Covers (fun a => ¬ read a ∧ ¬ write a) e.write := by
  intro e used
  have ok := wrapper_safe h run e used
  exact ⟨fun g hg n hn => peer.shared _ (h.origin.image _ (ok.fetch g hg n hn)),
    (peer.avoids ok.read).map (fun _ h => h.2),peer.avoids ok.write⟩

end Discv5.SendMessage.RISCV64
