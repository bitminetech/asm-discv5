import Lean
import Proofs.Discv5NodeAddX86_64PlatformImage

namespace Discv5.NodeAdd.X86_64
open X86
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def SupportedFetch (result : Option Instr) : Prop :=
  ∀ i, result = some i → platformSupported i = true

private theorem supported_none : SupportedFetch none := by
  intro i h
  cases h

private theorem supported_orElse {a : Option Instr} {b : Unit → Option Instr}
    (left : SupportedFetch a) (right : SupportedFetch (b ())) :
    SupportedFetch (a.orElse b) := by
  cases a with
  | none => exact right
  | some i => exact left

private theorem caller_decode_supported (bytes : List UInt8) :
    SupportedFetch (decode bytes) := by
  intro i eq
  unfold decode at eq
  cases found : encodings.find? (fun form => bytes.take form.1.length == form.1) with
  | none => simp [found] at eq
  | some form =>
    have member := List.mem_of_find?_eq_some found
    have result : form.2 = i := by simpa [found] using eq
    rw [← result]
    exact caller_supported form.2 (List.mem_map.mpr ⟨form, member, rfl⟩)

private theorem endpoint_decode_supported (bytes : List UInt8) :
    SupportedFetch (Discv5.ENREndpoint.X86_64.decode bytes) := by
  intro i eq
  unfold Discv5.ENREndpoint.X86_64.decode at eq
  split at eq <;> cases eq <;> rfl

private theorem equal_decode_supported (bytes : List UInt8) :
    SupportedFetch (Discv5.Model.ByteEqual.X86_64.decode bytes) := by
  intro i eq
  unfold Discv5.Model.ByteEqual.X86_64.decode at eq
  split at eq <;> cases eq <;> rfl

open Lean Meta Elab Tactic in
elab "decode_branch" h:ident sparse:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, _) := (← inferType decl.toExpr).eq? | throwError "an equation is required"
  let lhs ← instantiateMVars lhs
  let fn := lhs.getAppFn
  let args := lhs.getAppArgs
  if fn.isConstOf ``dite then
    let condition ← PrettyPrinter.delab args[1]!
    evalTactic (← `(tactic|
      by_cases branch : $condition <;>
        first | (rw [dif_pos branch] at $h:ident; try subst_vars; try dsimp only [Eq.ndrec_symm] at $h:ident) | rw [dif_neg branch] at $h:ident))
  else if fn.isConstOf sparse.getId || fn.isConstOf ``List.rec then
    let some argument := args.find? (·.isFVar) | throwError "expected a byte list variable"
    let name := mkIdent (← argument.fvarId!.getUserName)
    evalTactic (← `(tactic|
      cases $name:ident <;> try dsimp only [$sparse:ident, Eq.ndrec_symm] at $h:ident))
  else
    throwError "expected a decoder branch, got {fn}"

private theorem find_decode_supported (bytes : List UInt8) :
    SupportedFetch (Discv5.NodeFind.X86_64.decode bytes) := by
  intro i eq
  delta Discv5.NodeFind.X86_64.decode Discv5.NodeFind.X86_64.decode.match_1 at eq
  repeat' first | decode_branch eq Discv5.NodeFind.X86_64.decode._sparseCasesOn_1 | (cases eq <;> rfl)

private theorem fits_decode_supported (bytes : List UInt8) :
    SupportedFetch (Discv5.IPFits.X86_64.decode bytes) := by
  intro i eq
  delta Discv5.IPFits.X86_64.decode Discv5.IPFits.X86_64.decode.match_1 at eq
  repeat' first | decode_branch eq Discv5.IPFits.X86_64.decode._sparseCasesOn_1 | (cases eq <;> rfl)

private theorem bucket_decode_supported (bytes : List UInt8) :
    SupportedFetch (Discv5.Bucket.X86_64.decode bytes) := by
  intro i eq
  unfold Discv5.Bucket.X86_64.decode at eq
  split at eq <;> cases eq <;> rfl

private theorem count_decode_supported (bytes : List UInt8) :
    SupportedFetch (Discv5.Model.NodeCount.X86_64.decode bytes) := by
  intro i eq
  delta Discv5.Model.NodeCount.X86_64.decode Discv5.Model.NodeCount.X86_64.decode.match_1 at eq
  repeat' first | decode_branch eq Discv5.Model.NodeCount.X86_64.decode._sparseCasesOn_1 | (cases eq <;> rfl)

private theorem lan_decode_supported (bytes : List UInt8) :
    SupportedFetch (Discv5.IPLAN.X86_64.decode bytes) := by
  intro i eq
  unfold Discv5.IPLAN.X86_64.decode at eq
  split at eq <;> cases eq <;> rfl

private theorem prefix_decode_supported (bytes : List UInt8) :
    SupportedFetch (Discv5.Model.PrefixEqual.X86_64.decode bytes) := by
  intro i eq
  unfold Discv5.Model.PrefixEqual.X86_64.decode at eq
  split at eq <;> cases eq <;> rfl

private theorem distance_decode_supported (bytes : List UInt8) :
    SupportedFetch (Discv5.LogDistance.X86_64.decode bytes) := by
  intro i eq
  unfold Discv5.LogDistance.X86_64.decode at eq
  split at eq <;> cases eq <;> rfl

private theorem zero_decode_supported (bytes : List UInt8) :
    SupportedFetch (Discv5.Zero.X86_64.decode bytes) := by
  intro i eq
  unfold Discv5.Zero.X86_64.decode at eq
  split at eq <;> cases eq <;> rfl

private theorem copy_decode_supported (bytes : List UInt8) :
    SupportedFetch (Discv5.Copy.X86_64.decode bytes) := by
  intro i eq
  unfold Discv5.Copy.X86_64.decode at eq
  split at eq <;> cases eq <;> rfl

private theorem caller_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (fetch base state) := by
  unfold fetch
  dsimp
  split
  · apply caller_decode_supported
  · exact supported_none

private theorem endpoint_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.ENREndpoint.X86_64.fetch base state) := by
  unfold Discv5.ENREndpoint.X86_64.fetch
  dsimp
  split
  · apply endpoint_decode_supported
  · exact supported_none

private theorem equal_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.Model.ByteEqual.X86_64.fetch base state) := by
  unfold Discv5.Model.ByteEqual.X86_64.fetch
  cases eq : Discv5.Model.ByteEqual.X86_64.siteAt (state.rip - base).toNat
  · exact supported_none
  · apply equal_decode_supported

private theorem find_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.NodeFind.X86_64.fetch base state) := by
  unfold Discv5.NodeFind.X86_64.fetch
  dsimp
  split
  · split
    · apply find_decode_supported
    · exact supported_none
  · apply equal_fetch_supported

private theorem fits_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.IPFits.X86_64.fetchCaller base state) := by
  unfold Discv5.IPFits.X86_64.fetchCaller
  dsimp
  split
  · apply fits_decode_supported
  · exact supported_none

private theorem distance_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.LogDistance.X86_64.fetch base state) := by
  unfold Discv5.LogDistance.X86_64.fetch
  apply distance_decode_supported

private theorem bucket_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.Bucket.X86_64.fetch base state) := by
  unfold Discv5.Bucket.X86_64.fetch
  dsimp
  split
  · split
    · apply bucket_decode_supported
    · exact supported_none
  · apply distance_fetch_supported

private theorem count_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.Model.NodeCount.X86_64.fetch base state) := by
  unfold Discv5.Model.NodeCount.X86_64.fetch
  cases eq : Discv5.Model.NodeCount.X86_64.siteAt (state.rip - base).toNat
  · exact supported_none
  · apply count_decode_supported

private theorem lan_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.IPLAN.X86_64.fetch base state) := by
  unfold Discv5.IPLAN.X86_64.fetch
  dsimp
  split
  · apply lan_decode_supported
  · exact supported_none

private theorem prefix_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.Model.PrefixEqual.X86_64.fetch base state) := by
  unfold Discv5.Model.PrefixEqual.X86_64.fetch
  cases eq : Discv5.Model.PrefixEqual.X86_64.siteAt (state.rip - base).toNat
  · exact supported_none
  · apply prefix_decode_supported

private theorem zero_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.Zero.X86_64.fetch base state) := by
  unfold Discv5.Zero.X86_64.fetch
  dsimp
  split
  · apply zero_decode_supported
  · exact supported_none

private theorem copy_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.Copy.X86_64.fetch base state) := by
  unfold Discv5.Copy.X86_64.fetch
  dsimp
  split
  · apply copy_decode_supported
  · exact supported_none

private theorem fits_linked_supported (base : Val) (state : Cpu) :
    SupportedFetch (Discv5.IPFits.X86_64.fetch base state) := by
  unfold Discv5.IPFits.X86_64.fetch
  exact supported_orElse (fits_fetch_supported _ _)
    (supported_orElse (lan_fetch_supported _ _) (prefix_fetch_supported _ _))

theorem linked_fetch_supported (base : Val) (state : Cpu) :
    SupportedFetch (linkedFetch base state) := by
  unfold linkedFetch
  exact supported_orElse (caller_fetch_supported _ _)
    (supported_orElse (endpoint_fetch_supported _ _)
    (supported_orElse (equal_fetch_supported _ _)
    (supported_orElse (find_fetch_supported _ _)
    (supported_orElse (fits_linked_supported _ _)
    (supported_orElse (bucket_fetch_supported _ _)
    (supported_orElse (count_fetch_supported _ _)
    (supported_orElse (zero_fetch_supported _ _) (copy_fetch_supported _ _))))))))

theorem Replay.platform {base stop : Val} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) (clear : s.flags.df = false) :
    platformState t = platformState s := by
  induction run with
  | done => rfl
  | @next state final instr tail live inside fetched rest ih =>
    have one := supported_platform state instr (linked_fetch_supported base state instr fetched) live clear
    have nextClear : (step instr state).flags.df = false :=
      (congrArg (fun x => x.2.2.1) one).trans clear
    exact (ih nextClear).trans one

end Discv5.NodeAdd.X86_64
