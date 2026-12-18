import ImportedProofs.Discv5OnMessagePacket.ARM64OpenPair

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open RequestDispatch (Chain)
open Crypto.ARM64.Imported (InstructionObservation)
open PacketEncode.ARM64 (fixedRegs)
open RequestDispatch (Prefix)
open Discv5.Bucket.ARM64 (setupTrace saveTrace)
open Discv5.Bucket.ARM64 (stack)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

variable {other s' t' : State} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver l code d' b' other} {j : Input} {k : Nat} {e f : Event}

theorem edge_trace (start : initial.pc = other.pc) (ptr : initial.sp = other.sp) :
    beginTrace initial = beginTrace other ∧
    finishTrace initial = finishTrace other := by
  simp only [beginTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,start,and_self]

def Both (c : Driver l code d b initial) (c' : Driver l code d' b' other)
    (i j : Input) (op : Part Access) (s s' : State) :=
  Prefix (Step c i) ((route l initial).parts i) initial op s ∧
  Prefix (Step c' j) ((route l other).parts j) other op s'

theorem Both.member {op} (seen : Both c c' i j op s s') :
    op ∈ (route l initial).parts i := by
  obtain ⟨before,tail,_,eq,_⟩ := seen.1
  rw [eq]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- Compare the declared public inputs of reached services, including
    table occupancy and match tests. No event or trace occurs in these
    tests of the two call states. -/
structure Comparable (c : Driver l code d b initial) (c' : Driver l code d' b' other)
    (i j : Input) : Prop where
  deployment : Deployment c c'
  visible : Visible i j
  session : ∀ s s', (Both c c' i j .session s s') →
    SessionFind.ARM64.PublicEq s s'
  scan : ∀ pass s s', (Both c c' i j (.scan pass) s s') →
    ChallengeFind.ARM64.PublicEq s s'
  create : ∀ k s s', (Both c c' i j (.create k) s s') →
    ChallengeNew.ARM64.PublicInputs s s'
  send : ∀ k issue s s', (Both c c' i j (.send k issue) s s') →
    SendWhoareyou.ARM64.SamePublic s s'
  dispatch : ∀ k s s', (Both c c' i j (.dispatch k) s s') →
    HandleMessage.ARM64.Comparable (c.handler k s) (c'.handler k s') (plaintext i k) 24

theorem same_parts (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j) :
    (route l initial).parts i = (route l other).parts j := by
  have ptr := a.host.platform.origin.trans b.host.platform.origin.symm
  obtain ⟨enter,leave⟩ := edge_trace same.deployment.start ptr
  have routes : (route l initial) = (route l other) := by
    simp only [route,enter,leave,same.deployment.start]
  rw [routes,Route.parts,Route.parts,same.visible.found,
    same.visible.decision (Classical.choice a.decoded) (Classical.choice b.decoded)]

end Discv5.OnMessagePacket.ARM64
