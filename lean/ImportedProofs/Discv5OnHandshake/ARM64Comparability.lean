import ImportedProofs.Discv5OnHandshake.ARM64Settlement

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

variable {other s' t' : State} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver l code d' b' other} {j : Input} {e f : Event}

open Discv5.Bucket.ARM64 (stack setupTrace saveTrace)
open Crypto.ARM64.Imported (CPUProjection)

theorem edge_trace (start : initial.pc = other.pc) (ptr : initial.sp = other.sp) :
    beginTrace initial = beginTrace other ∧
    finishTrace initial = finishTrace other := by
  simp only [beginTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,start,and_self]

structure Deployment (c : Driver l code d b initial) (c' : Driver l code d' b' other) : Prop where
  start : initial.pc = other.pc
  offset : c.offset = c'.offset
  decryptCopy : c.decryptCopy = c'.decryptCopy
  gcm : c.gcm = c'.gcm
  decryptCalls : c.decryptCalls = c'.decryptCalls
  record : c.record = c'.record
  signature : c.signature = c'.signature
  derive : c.derive = c'.derive

def Both (c : Driver l code d b initial) (c' : Driver l code d' b' other)
    (i j : Input) (op : Part Access) (s s' : State) :=
  RequestDispatch.Prefix (Step c i) ((plan l initial).parts i) initial op s ∧
  RequestDispatch.Prefix (Step c' j) ((plan l other).parts j) other op s'

theorem Both.member {op} (seen : Both c c' i j op s s') :
    op ∈ (plan l initial).parts i := by
  obtain ⟨before,tail,_,eq,_⟩ := seen.1
  rw [eq]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- Public deployment, wire fields and the public inputs of reached services.
    The record parser precedes any use of the key schedule. -/
structure Comparable (c : Driver l code d b initial) (c' : Driver l code d' b' other)
    (i j : Input) : Prop where
  deployment : Deployment c c'
  visible : Visible i j
  scan : ∀ s s', Both c c' i j (.child .probe) s s' →
    ChallengeFind.ARM64.PublicEq s s'
  decode : ∀ s s', Both c c' i j (.child .decode) s s' →
    CPUProjection s = CPUProjection s' ∧
      ∀ z, (Discv5.OnHandshake.ARM64.deployment l initial.pc c.record).plan.visible z → s.mem.read8 z = s'.mem.read8 z
  node : ∀ s s', Both c c' i j (.child .node) s s' →
    NodeFind.ARM64.PublicEq s s'
  cache : ∀ s s', Both c c' i j (.child .put) s s' → CachePublic i j
  add : ∀ s s' (r : ENRDecode.CheckedRecord), Both c c' i j (.child .add) s s' →
    ENRDecode.reference 10240 i.record = .checked r →
    NodeAdd.ARM64.PublicEq s s' r.record r.record
  dispatch : ∀ x y s s', Both c c' i j (.child .dispatch) s s' → UsesKey i x → UsesKey j y →
    HandleMessage.ARM64.Comparable (c.handler i x s) (c'.handler j y s') (plaintext i x) 24

theorem same_parts (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j) :
    (plan l initial).parts i = (plan l other).parts j := by
  have ptr := a.host.platform.origin.trans b.host.platform.origin.symm
  obtain ⟨enter,leave⟩ := edge_trace same.deployment.start ptr
  have routes : (plan l initial) = (plan l other) := by
    simp only [plan,entryTrace,enter,leave,same.deployment.start]
  rw [routes]
  exact same.visible.parts _ (Classical.choice a.decoded) (Classical.choice b.decoded)

end Discv5.OnHandshake.ARM64
