import Proofs.Discv5ShellReceiveMacOSX86Outcome

namespace Discv5.ShellReceive.MacOS.X86_64.Timer.Exchange

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive (Event)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Index a postcondition by the original invocation and the actual linked
schedule. The alternative execution may use any trace and final state. -/
abbrev Postcondition :=
  ∀ (i : Input), Loader → ∀ (c : ClockReply), Response i c →
    Trace → List Access → List Binding.Event → Cpu → Event → Prop

def ForResponses (post : Postcondition) : Prop :=
  ∀ i l c (r : Response i c), ReceiveEntry i l → r.heap →
    ∃ tr xs schedule t event, r.finish = .returned event ∧ Receipts r l tr xs schedule t ∧
      Physical i.s i.exports i.api l.binder c l.writes tr xs schedule t ∧ ExternalPC i.s.rip t.rip ∧
      ∀ other ys v, Physical i.s i.exports i.api l.binder c l.writes other ys schedule v →
        ExternalPC i.s.rip v.rip → SameTrace tr other xs ys ∧ t = v ∧
          post i l c r tr ys schedule v event

/-- Public scheduling fixes the imports, their arguments and native
results up to private storage. Reply edits and entry edits are independent. -/
def Compare (post : ∀ (_ : Val → Prop), Trace → Trace →
    List Access → List Access → Cpu → Cpu → Prop) :=
  ForResponses fun i l c r tr xs schedule t _ =>
    ∀ hidden : Val → Prop, (∀ a, hidden a → r.watch a) →
      ∀ seed, Confined hidden seed → ∀ changed, Aligned (Binding.PublicEvent hidden) schedule changed →
        ∀ other ys v, Physical i.s i.exports i.api l.binder c (l.writes ++ seed) other ys changed v →
          ExternalPC i.s.rip v.rip → post hidden tr other xs ys t v

open Discv5.ShellReceive.MacOS.Imports

/-- Export the resolver code and binding records from exactly the import
table used in the machine semantics, after the contiguous function body. -/
private def little64 (x : BitVec 64) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (x.toNat >>> (i * 8))

private def importBytes (j : Image UInt8) :=
  [BitVec.ofNat 64 j.callOffset, j.trampoline, j.pointerSlot, j.helper, BitVec.ofNat 64 j.bindIndex,
   BitVec.ofNat 64 j.bindRecord.length].flatMap little64 ++
    j.trampolineCode ++ j.helperCode ++ j.bindRecord

def requirements : Requirements where
  image := linkedBody ++
    [intelLinkBase, intelCommon, intelCookie, intelBinderSlot].flatMap little64 ++
    intelCommonCode ++ intelImages.flatMap importBytes
  reference := ForResponses fun i _ c _ _ _ _ t event =>
    t.regs.rax = 0 ∧ EventImage i.s t event ∧
    Completion i.req (waitPlan i.s c) c.value.toNat event ∧
    (event = .idle 0 → Expiry intelScale (deadlineValue i.s).toNat c.value.toNat c.value.toNat)
  abi := ForResponses fun i _ _ _ _ _ _ t _ => ReturnABI i.s t
  memorySafety := ForResponses fun i _ _ r tr xs schedule t _ =>
    ProtectedTrace r.watch i tr xs schedule ∧ MemoryFrame r t ∧
    ClockGranted i.s i.api i.rights tr.clock
  termination :=
    (∀ i l c (r : Response i c), ReceiveEntry i l → r.heap →
      ∃ tr xs schedule t event, Outcome r l tr xs schedule t event ∧
        tr.entry.length + tr.clock.length + xs.length ≤ 511 ∧
        Determinate i l c tr xs schedule t) ∧
    (∀ i l c (p : Pause i c), ReceiveEntry i l → p.heap (payloadWindow i) → Awaiting p l)
  concurrency := ForResponses fun i l c _ tr xs schedule t _ =>
    PeerStable i l c tr xs schedule t
  publicTrace := Compare fun _ tr other xs ys _ _ => SameTrace tr other xs ys
  disclosure := Compare fun hidden _ _ _ _ t v => PrivateDifference hidden t v
  timing := Compare fun _ tr other xs ys _ _ =>
    ∀ cost : List Access → Clock.Trace → List Access → Nat,
      cost tr.entry tr.clock xs = cost other.entry other.clock ys
  effects := ForResponses fun i l _ r tr xs schedule t _ =>
    Receipts r l tr xs schedule t ∧ Owns i.table i.req.socket ∧ r.resources ∧ RestoreSafe r l tr

end Discv5.ShellReceive.MacOS.X86_64.Timer.Exchange
