import ImportedProofs.Secp256k1Sign.StepOutcomeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {root actions : Word} {c : Command} {buf : OnDatagram.Buffers}
  {xs : List (Option Command)} {pcs : List Word} {v : CPU}

def destination (l : LinkLayout) (base : Word) (e : Edge) :=
  base + BitVec.ofInt 64 (targetOffset l e)

def destinations (l : LinkLayout) (base : Word) (xs : List (Option Command)) :=
  (xs.filterMap id).map (fun c => destination l base (commandEdge c))

/-- The target is read from the actual handler entry. Returning through the
    back edge is required before the next poll. -/
inductive EventTarget (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) :
    Option Command → CPU → List Word → Prop where
  | skip : EventTarget l base buf s none s []
  | call {c out} (h : Called l base buf s c out)
      (back : BackRun l base c out (loopHead base out)) :
      EventTarget l base buf s (some c) (loopHead base out) [(invoke l base c s).pc]

inductive Dispatches (l : LinkLayout) (base root work actions : Word) :
    CPU → List (Option Command) → CPU → List Word → Prop where
  | stop {s} (test : Polled l base s (poll s)) :
      Dispatches l base root work actions s [] (poll s) []
  | more {s cmd t xs v here rest} (test : Polled l base s (poll s))
      (route : Dispatched l base (poll s) (issueEvent (poll s)))
      (event : EventTarget l base (buffers root work actions (poll s))
        (issueEvent (poll s)) cmd t here)
      (later : Dispatches l base root work actions t xs v rest) :
      Dispatches l base root work actions s (cmd :: xs) v (here ++ rest)

theorem EventReturn.issue {cmd} (h : EventReturn l base buf s cmd t) :
    EventTarget l base buf s cmd t (destinations l base [cmd]) := by
  cases h with
  | skip => exact .skip
  | call run back => exact .call run back

theorem Drained.issue (h : Drained l base root work actions s xs t) :
    Dispatches l base root work actions s xs t (destinations l base xs) := by
  induction h with
  | stop test => exact .stop test
  | @more s t u cmd rest one _ ih =>
    have step := Dispatches.more one.test one.route one.result.issue ih
    have eq : destinations l base (cmd :: rest) =
        destinations l base [cmd] ++ destinations l base rest := by
      cases cmd <;> rfl
    rw [eq]
    exact step

theorem Dispatches.targets (h : Dispatches l base root work actions s xs t pcs) :
    pcs = destinations l base xs := by
  induction h with
  | stop => rfl
  | more _ _ issued _ ih =>
    rw [ih]
    cases issued <;> rfl

theorem Dispatches.bound (h : Dispatches l base root work actions s xs t pcs) :
    pcs.length ≤ xs.length := by
  induction h with
  | stop => exact Nat.le_refl 0
  | more _ _ issued _ ih =>
    cases issued <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

end Discv5.Step.RISCV64
