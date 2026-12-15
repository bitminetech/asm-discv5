import Proofs.Discv5ShellReceiveMacOSArm64Outcome

namespace Discv5.ShellReceive.MacOS.ARM64.Timer.Exchange

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation)
open Discv5.ShellReceive (Event)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Index a postcondition by the original invocation and the actual linked
schedule. The alternative execution may use any trace and final state. -/
abbrev Postcondition :=
  ∀ (i : Input), Loader → ∀ (samples : ClockSamples), Response i samples →
    Trace → List Observation → List Binding.Event → State → Event → Prop

def ForResponses (post : Postcondition) : Prop :=
  ∀ i l samples (r : Response i samples), ReceiveEntry i l → r.heap →
    ∃ tr xs schedule t event, r.finish = .returned event ∧ Receipts r l tr xs schedule t ∧
      Physical i.s i.exports i.api l.binder samples l.writes tr xs schedule t ∧ ExternalPC i.s.pc t.pc ∧
      ∀ other ys v, Physical i.s i.exports i.api l.binder samples l.writes other ys schedule v →
        ExternalPC i.s.pc v.pc → SameTrace tr other xs ys ∧ t = v ∧
          post i l samples r tr ys schedule v event

/-- Public scheduling fixes the imports, their arguments and native
results up to private storage. Reply edits and entry edits are independent. -/
def Compare (post : ∀ (_ : Address → Prop), Trace → Trace →
    List Observation → List Observation → State → State → Prop) :=
  ForResponses fun i l samples r tr xs schedule t _ =>
    ∀ hidden : Address → Prop, (∀ a, hidden a → r.watch a) →
      ∀ seed, Confined hidden seed → ∀ changed, Aligned (Binding.PublicEvent hidden) schedule changed →
        ∀ other ys v, Physical i.s i.exports i.api l.binder samples (l.writes ++ seed) other ys changed v →
          ExternalPC i.s.pc v.pc → post hidden tr other xs ys t v

open Discv5.ShellReceive.MacOS.Imports

/-- Export the resolver code and binding records from exactly the import
table used in the machine semantics, after the contiguous function body. -/
private def little64 (x : BitVec 64) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (x.toNat >>> (i * 8))

private def importBytes (j : Image (BitVec 32)) :=
  [BitVec.ofNat 64 j.callOffset, j.trampoline, j.pointerSlot, j.helper, BitVec.ofNat 64 j.bindIndex,
   BitVec.ofNat 64 j.bindRecord.length].flatMap little64 ++
    arm64Image (j.trampolineCode ++ j.helperCode) ++ j.bindRecord

def requirements : Requirements where
  image := arm64Image Linked.words ++
    [armLinkBase, armCommon, armCookie, armBinderSlot].flatMap little64 ++
    arm64Image armCommonCode ++ armImages.flatMap importBytes
  reference := ForResponses fun i _ samples _ _ _ _ t event =>
    t.readReg64 .x0 = 0 ∧ EventImage t.mem (i.s.readReg64 .x2) event ∧
    Completion i.req (samples.wait i.s) samples.origin event ∧
    (event = .idle 0 → Expiry samples.params.scale (deadline i.s).toNat samples.before samples.origin)
  abi := ForResponses fun i _ _ _ _ _ _ t _ => ReturnABI i.s t
  memorySafety := ForResponses fun i _ _ r tr xs schedule t _ =>
    ProtectedTrace r.watch i tr xs schedule ∧ MemoryFrame r t ∧
    (∃ v, StartSafe i.s i.api tr.start v)
  termination :=
    (∀ i l samples (r : Response i samples), ReceiveEntry i l → r.heap →
      ∃ tr xs schedule t event, Outcome r l tr xs schedule t event ∧
        tr.start.entry.length + tr.start.clock.length + xs.length ≤ 744 ∧
        Determinate i l samples tr xs schedule t) ∧
    (∀ i l samples (p : Pause i samples), ReceiveEntry i l → p.heap (payloadWindow i) → Awaiting p l)
  concurrency := ForResponses fun i l samples _ tr xs schedule t _ =>
    PeerStable i l samples tr xs schedule t
  publicTrace := Compare fun _ tr other xs ys _ _ => SameTrace tr other xs ys
  disclosure := Compare fun hidden _ _ _ _ t v => PrivateDifference hidden t v
  timing := Compare fun _ tr other xs ys _ _ =>
    ∀ cost : List Observation → List Discv5.ShellNow.ARM64.System.Observation → List Observation → Nat,
      cost tr.start.entry tr.start.clock xs = cost other.start.entry other.start.clock ys
  effects := ForResponses fun i l _ r tr xs schedule t _ =>
    Receipts r l tr xs schedule t ∧ Owns i.table i.req.socket ∧ r.resources ∧ RestoreSafe r l tr

end Discv5.ShellReceive.MacOS.ARM64.Timer.Exchange
