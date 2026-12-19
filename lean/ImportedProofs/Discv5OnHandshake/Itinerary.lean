import ImportedProofs.Discv5OnHandshake.Plan

namespace Discv5.OnHandshake

open EthLibIdentity.Networking.Discv5 (SessionKeys)

/-- The decision fixes the last call reached. On the lookup path the wire
    length selects the table or decoder, including on failed resolution. -/
def resolution (i : Input) : List Port :=
  if i.record.size = 0 then [.node] else
    match ENRDecode.reference 10240 i.record with
    | .checked _ => [.decode, .equal]
    | _ => [.decode]

def deliverCalls : Source → List Port
  | .cached _ => [.dispatch]
  | .supplied _ => [.add, .dispatch]

def following : Decision → List Port
  | .missing | .unknown _ => []
  | .unverified _ _ => [.verify]
  | .invalidKey _ _ => [.verify, .sender, .recipient, .derive]
  | .rejected _ _ _ => [.verify, .sender, .recipient, .derive, .openMessage]
  | .accepted _ src _ _ =>
    [.verify, .sender, .recipient, .derive, .openMessage, .put] ++ deliverCalls src

def itinerary (i : Input) : List Port :=
  .probe :: match reference i with
    | .missing => []
    | outcome => resolution i ++ following outcome

namespace Plan
variable {α : Type} (r : Plan α) (i : Input) (j : Nat) (src : Source) (k : SessionKeys)

theorem deliver_calls :
    (r.deliver src).filterMap Part.port = deliverCalls src := by
  cases src <;> rfl

theorem install_calls :
    (r.install j src).filterMap Part.port = .put :: deliverCalls src := by
  change Port.put :: (r.deliver src).filterMap Part.port = _
  rw [deliver_calls]

theorem decrypt_calls :
    (r.decrypt i j src k).filterMap Part.port =
      .openMessage ::
        match (attempt i k).2 with
        | none => []
        | some _ => .put :: deliverCalls src := by
  unfold decrypt
  cases (attempt i k).2 with
  | none => rfl
  | some _ => exact congrArg (List.cons Port.openMessage) (install_calls r j src)

theorem derive_calls :
    Port.verify :: (r.derive i j src).filterMap Part.port =
      following (afterKdf i j src (DeriveKeys.reference (derivation i j))) := by
  unfold derive afterKdf
  cases DeriveKeys.reference (derivation i j) with
  | none => rfl
  | some keys =>
    simp only [List.filterMap_append, List.filterMap_cons, decrypt_calls]
    cases (attempt i keys).2 <;> rfl

theorem verify_calls :
    (r.verify i j src).filterMap Part.port = following (OnHandshake.verify i j src) := by
  unfold verify OnHandshake.verify
  cases IDVerify.reference (identity i j src) with
  | invalidKey => rfl
  | checked valid =>
    cases valid
    · rfl
    · exact derive_calls r i j src

theorem table_calls (empty : i.record.size = 0) :
    (r.table i j).filterMap Part.port = resolution i ++
      match resolve i with
      | none => []
      | some peer => following (OnHandshake.verify i j peer) := by
  rw [absent empty,resolution,if_pos empty]
  unfold table
  cases OnHandshake.lookup i with
  | none => rfl
  | some n => exact congrArg (List.cons Port.node) (verify_calls r i j (.cached n))

theorem compare_calls :
    (r.compareId i j).filterMap Part.port = .equal ::
      match resolve i with
      | none => []
      | some peer => following (OnHandshake.verify i j peer) := by
  unfold compareId
  cases resolve i with
  | none => rfl
  | some peer => exact congrArg (List.cons Port.equal) (verify_calls r i j peer)

theorem record_calls (nonempty : i.record.size ≠ 0) :
    (r.record i j).filterMap Part.port = resolution i ++
      match resolve i with
      | none => []
      | some peer => following (OnHandshake.verify i j peer) := by
  rw [resolution,if_neg nonempty]
  unfold record
  cases dec : ENRDecode.reference 10240 i.record with
  | checked _ => exact congrArg (List.cons Port.decode) (compare_calls r i j)
  | _ =>
    have missing : resolve i = none := by rw [resolve,if_neg nonempty,dec]
    rw [missing]
    rfl

theorem select_calls :
    (r.select i j).filterMap Part.port = resolution i ++
      match resolve i with
      | none => []
      | some peer => following (OnHandshake.verify i j peer) := by
  unfold select
  split
  · exact table_calls r i j ‹_›
  · exact record_calls r i j ‹_›

theorem itinerary_eq :
    (r.parts i).filterMap Part.port = itinerary i := by
  unfold parts itinerary reference
  cases (probe i).selected with
  | none => rfl
  | some n =>
    change Port.probe :: (r.select i n).filterMap Part.port = _
    rw [select_calls]
    cases resolve i with
    | none => rfl
    | some peer =>
      dsimp only
      unfold OnHandshake.verify
      cases IDVerify.reference (identity i n peer) with
      | invalidKey => rfl
      | checked valid =>
        cases valid
        · rfl
        · dsimp only
          unfold afterKdf
          cases DeriveKeys.reference (derivation i n) with
          | none => rfl
          | some keys =>
            dsimp only
            cases (attempt i keys).2 <;> rfl

end Plan
end Discv5.OnHandshake
