import ImportedProofs.Discv5OnHandshake.Selection
import ImportedProofs.Discv5RequestDispatch.Chain

namespace Discv5.OnHandshake
open EthLibIdentity.Networking.Discv5 (SessionKeys)

inductive Part (α : Type) where
  | native (ops : List α)
  | child (port : Port)

def Part.port {α : Type} : Part α → Option Port
  | .native _ => none
  | .child p => some p

def Part.localOps {α : Type} : Part α → List α
  | .native ops => ops
  | .child _ => []

/-- Local instruction traces between the twelve call sites. -/
structure Plan (α : Type) where
  enter : List α
  call : Port → List α
  miss : List α
  slot : List α
  count : List α
  reserve : List α
  decoded : List α
  compare : List α
  supplied : List α
  lookup : List α
  cached : List α
  invalid : List α
  verdict : List α
  derived : List α
  opened : List α
  consume : Nat → List α
  route : List α
  leave : List α

namespace Plan

variable {α : Type} (r : Plan α)

def invoke (p : Port) : List (Part α) := [.native (r.call p),.child p]

def exit : List (Part α) := [.native r.leave]

def deliver (src : Source) : List (Part α) :=
  match src with
  | .cached _ => r.invoke .dispatch ++ r.exit
  | .supplied _ => r.invoke .add ++ (r.invoke .dispatch ++ r.exit)

def install (j : Nat) (src : Source) : List (Part α) :=
  r.invoke .put ++ (.native (r.consume j) :: .native r.route :: r.deliver src)

def decrypt (i : Input) (j : Nat) (src : Source) (keys : SessionKeys) : List (Part α) :=
  r.invoke .openMessage ++ (.native r.opened ::
    match (attempt i keys).2 with
    | some _ => r.install j src
    | none => r.exit)

def derive (i : Input) (j : Nat) (src : Source) : List (Part α) :=
  r.invoke .sender ++ (r.invoke .recipient ++ (r.invoke .derive ++ (.native r.derived ::
    match DeriveKeys.reference (derivation i j) with
    | some keys => r.decrypt i j src keys
    | none => r.exit)))

def verify (i : Input) (j : Nat) (src : Source) : List (Part α) :=
  r.invoke .verify ++ (.native r.invalid ::
    match IDVerify.reference (identity i j src) with
    | .invalidKey => r.exit
    | .checked valid => .native r.verdict :: if valid then r.derive i j src else r.exit)

def table (i : Input) (j : Nat) : List (Part α) :=
  r.invoke .node ++ (.native r.lookup ::
    match OnHandshake.lookup i with
    | none => r.exit
    | some k => .native r.cached :: r.verify i j (.cached k))

def compareId (i : Input) (j : Nat) : List (Part α) :=
  r.invoke .equal ++ (.native r.compare ::
    match resolve i with
    | none => r.exit
    | some src => .native r.supplied :: r.verify i j src)

def record (i : Input) (j : Nat) : List (Part α) :=
  .native r.reserve :: (r.invoke .decode ++ (.native r.decoded ::
    match ENRDecode.reference 10240 i.record with
    | .checked _ => r.compareId i j
    | _ => r.exit))

def select (i : Input) (j : Nat) : List (Part α) :=
  .native r.slot :: .native r.count ::
    if i.record.size = 0 then r.table i j else r.record i j

def parts (i : Input) : List (Part α) :=
  .native r.enter :: (r.invoke .probe ++ (.native r.miss ::
    match (probe i).selected with
    | none => r.exit
    | some j => r.select i j))

theorem deliver_bound (src : Source) : (r.deliver src).length ≤ 5 := by
  cases src <;> simp [deliver,invoke,exit]

theorem install_bound (j : Nat) (src : Source) : (r.install j src).length ≤ 9 := by
  have := r.deliver_bound src
  simp only [install,invoke,List.length_append,List.length_cons,List.length_nil]
  omega

theorem decrypt_bound (i : Input) (j : Nat) (src : Source) (keys : SessionKeys) :
    (r.decrypt i j src keys).length ≤ 12 := by
  have := r.install_bound j src
  unfold decrypt
  split <;> simp only [invoke,exit,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem derive_bound (i : Input) (j : Nat) (src : Source) : (r.derive i j src).length ≤ 19 := by
  unfold derive
  split
  · rename_i keys _
    have := r.decrypt_bound i j src keys
    simp only [invoke,List.length_append,List.length_cons,List.length_nil]
    omega
  · simp [invoke,exit]

theorem verify_bound (i : Input) (j : Nat) (src : Source) : (r.verify i j src).length ≤ 23 := by
  have := r.derive_bound i j src
  unfold verify
  split
  · simp [invoke,exit]
  · split <;> simp only [invoke,exit,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem table_bound (i : Input) (j : Nat) : (r.table i j).length ≤ 27 := by
  unfold table
  split
  · simp [invoke,exit]
  · rename_i k _
    have := r.verify_bound i j (.cached k)
    simp only [invoke,List.length_append,List.length_cons,List.length_nil]
    omega

theorem compare_bound (i : Input) (j : Nat) : (r.compareId i j).length ≤ 27 := by
  unfold compareId
  split
  · simp [invoke,exit]
  · rename_i src _
    have := r.verify_bound i j src
    simp only [invoke,List.length_append,List.length_cons,List.length_nil]
    omega

theorem record_bound (i : Input) (j : Nat) : (r.record i j).length ≤ 31 := by
  have := r.compare_bound i j
  unfold record
  split <;> simp only [invoke,exit,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem parts_bound (i : Input) : (r.parts i).length ≤ 37 := by
  unfold parts
  split
  · simp [invoke,exit]
  · rename_i j _
    have := r.table_bound i j
    have := r.record_bound i j
    unfold select
    split <;> simp only [invoke,List.length_append,List.length_cons,List.length_nil] <;> omega

end Plan
end Discv5.OnHandshake
