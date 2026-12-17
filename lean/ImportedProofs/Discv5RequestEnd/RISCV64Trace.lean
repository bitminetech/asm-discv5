import ImportedProofs.Discv5RequestEnd.RISCV64Match
noncomputable section

namespace Discv5.RequestEnd.RISCV64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

variable {book' : LookupAdvance.Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i book' d' code other}

theorem every_trace (same : Comparable c c')
    (g : Entry c) (g' : Entry c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') : es = fs := by
  have one := (g.complete.2 _ _ left).1
  have two := (g'.complete.2 _ _ right).1
  obtain ⟨opener,closer⟩ := local_trace same
  apply one.agree two
  intro op mem s e v s' e' v' first second
  cases op with
  | body part =>
    cases first
    cases second
    cases part <;> simp only [localTrace,opener,closer]
  | find =>
    cases first with
    | find h arg data purpose en run =>
      cases second with
      | find h' arg' data' _ en' run' =>
        have pub := find_public same g.origin g'.origin h h' arg arg' data data' purpose
        have eq := RISCV64.discv5_node_find.equal.publicTrace _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq.1]
  | remove n =>
    cases first with
    | remove h arg addr _ data en run =>
      cases second with
      | remove h' arg' _ _ data' en' run' =>
        have pub := remove_public same h h' arg arg' addr data data'
        have eq := RISCV64.discv5_node_remove.equal.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq]
  | search =>
    cases first with
    | search h arg data purpose active en run =>
      cases second with
      | search h' arg' data' _ _ en' run' =>
        have pub := search_public same g.origin g'.origin h h' arg arg' data data' purpose active
        have eq := RISCV64.discv5_candidate_find.equal.publicTrace _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq]
  | advance k =>
    cases first with
    | @advance _ u _ _ _ h _ data change chosen en run =>
      cases second with
      | @advance _ u' _ _ _ h' _ _ change' _ en' run' =>
        have pub := launch_public same g.origin g'.origin chosen h h' change change' data.valid
        have eq := RISCV64.discv5_lookup_advance.equal.publicTrace
          p (childPC base .lookup_advance) l _ _ _ _ _ (borrow l code) u u' (c.advance k u) (c'.advance k u')
          en en' pub _ _ _ _ run run'
        rw [eq]
end Discv5.RequestEnd.RISCV64
