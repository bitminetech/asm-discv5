import ImportedProofs.Discv5OnNodes.X86_64AnswerSearch
import ImportedProofs.Discv5RequestEnd.X86_64Match
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

variable {alt : Input} {book' : LookupAdvance.Peers} {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l alt book' d' code other}

theorem answer_trace (same : AnswerPublic c c')
    (g : Entry auth c) (g' : Entry auth c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') : es = fs := by
  have one := (g.complete.2 _ _ left).1
  have two := (g'.complete.2 _ _ right).1
  rw [← same.keys.order] at two
  obtain ⟨opener,closer⟩ := answer_local same
  apply one.agree two
  intro op mem s e v s' e' v' first second
  have ok := successful_route same.keys.left op mem
  cases op with
  | body part =>
    cases first
    cases second
    cases part <;> first | exact False.elim ok |
      simp only [localTrace,opener,closer,same.start,peerBase,inspectTrace,same.keys.nodes,
        same.keys.index,same.keys.request,same.keys.base]
  | find =>
    cases first with
    | find h arg data purpose en run =>
      cases second with
      | find h' arg' data' _ en' run' =>
        have pub := answer_find same g.origin g'.origin h h' arg arg' data data' purpose
        have eq := X86_64.discv5_node_find.equal.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq.1,same.start]
  | remove _ => exact False.elim ok
  | search =>
    cases first with
    | search h arg data purpose active en run =>
      cases second with
      | search h' arg' data' _ _ en' run' =>
        have pub := answer_search same g.origin g'.origin h h' arg arg' data data' purpose active
        have eq := X86_64.discv5_candidate_find.equal.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | advance k =>
    cases first with
    | @advance _ u _ _ _ h _ data change chosen en run =>
      cases second with
      | @advance _ u' _ _ _ h' _ data' change' chosen' en' run' =>
        have pub := answer_launch same g.origin g'.origin chosen chosen' ok.1 ok.2 h h' change change'
          data.valid data'.valid
        have eq := LookupAdvance.X86_64.scan_trace pub en.env en'.env run run'
        rw [eq,same.start]
end Discv5.RequestEnd.X86_64
