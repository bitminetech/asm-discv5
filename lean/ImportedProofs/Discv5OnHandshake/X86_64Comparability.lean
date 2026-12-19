import ImportedProofs.Discv5OnHandshake.X86_64Settlement

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver auth l code d' b' other} {j : Input} {e f : Event}

theorem edge_trace (start : initial.rip = other.rip) (ptr : initial.regs.rsp = other.regs.rsp) :
    beginTrace initial = beginTrace other ∧
    finishTrace initial = finishTrace other := by
  have localOp : observe (afterPush initial 6) (instructionAt ⟨6, by decide⟩) =
      observe (afterPush other 6) (instructionAt ⟨6, by decide⟩) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [start]
  rw [beginTrace,beginTrace,localOp]
  simp only [prologueTrace,prologueEvent,NodeAdd.X86_64.spillAddress,finishTrace,popTrace,popEvent,
    ptr,start,and_self]

structure Deployment (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other) : Prop where
  start : initial.rip = other.rip
  offset : c.offset = c'.offset
  decryptCopy : c.decryptCopy = c'.decryptCopy
  gcm : c.gcm = c'.gcm
  copyWord : c.copyWord = c'.copyWord
  gcmWord : c.gcmWord = c'.gcmWord
  record : c.record = c'.record
  signature : c.signature = c'.signature
  derive : c.derive = c'.derive

def Both (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other)
    (i j : Input) (op : Part Access) (s s' : Cpu) :=
  RequestDispatch.Prefix (Step c i) ((plan l initial).parts i) initial op s ∧
  RequestDispatch.Prefix (Step c' j) ((plan l other).parts j) other op s'

theorem Both.member {op} (seen : Both c c' i j op s s') :
    op ∈ (plan l initial).parts i := by
  obtain ⟨before,tail,_,eq,_⟩ := seen.1
  rw [eq]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- Public deployment, wire fields and the public inputs of reached services.
    The record parser precedes any use of the key schedule. -/
structure Comparable (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other)
    (i j : Input) : Prop where
  deployment : Deployment c c'
  visible : Visible i j
  scan : ∀ s s', Both c c' i j (.child .probe) s s' →
    ChallengeFind.X86_64.PublicEq s s'
  decode : ∀ s s', Both c c' i j (.child .decode) s s' →
    s.regs = s'.regs ∧
      ∃ (x : RecordHost l initial.rip (Discv5.OnHandshake.X86_64.deployment l initial.rip c.record) s)
        (y : RecordHost l other.rip (Discv5.OnHandshake.X86_64.deployment l other.rip c'.record) s'),
        x.caller = y.caller ∧ x.point = y.point ∧ x.verify = y.verify
  node : ∀ s s', Both c c' i j (.child .node) s s' →
    NodeFind.X86_64.PublicEq s s'
  cache : ∀ s s', Both c c' i j (.child .put) s s' → CachePublic i j
  add : ∀ s s' (r : ENRDecode.CheckedRecord), Both c c' i j (.child .add) s s' →
    ENRDecode.reference 10240 i.record = .checked r →
    NodeAdd.X86_64.PublicEq s s' r.record r.record
  dispatch : ∀ x y s s', Both c c' i j (.child .dispatch) s s' → UsesKey i x → UsesKey j y →
    HandleMessage.X86_64.Comparable (c.handler i x s) (c'.handler j y s') (plaintext i x) 24

theorem same_parts (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j) :
    (plan l initial).parts i = (plan l other).parts j := by
  have ptr := a.host.platform.origin.trans b.host.platform.origin.symm
  obtain ⟨enter,leave⟩ := edge_trace same.deployment.start ptr
  have routes : (plan l initial) = (plan l other) := by
    simp only [plan,entryTrace,enter,leave,same.deployment.start]
  rw [routes]
  exact same.visible.parts _ (Classical.choice a.decoded) (Classical.choice b.decoded)

end Discv5.OnHandshake.X86_64
