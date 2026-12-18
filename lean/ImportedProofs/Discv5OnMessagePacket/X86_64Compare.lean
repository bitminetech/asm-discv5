import ImportedProofs.Discv5OnMessagePacket.X86_64OpenPair

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)
open RequestDispatch (Chain)
open Crypto.X86_64 (byteView)
open PacketEncode.X86_64 (fixedRegs)
open RequestDispatch (Prefix)
open Discv5.NodeAdd.X86_64 (spillAddress)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver auth l code d' b' other} {j : Input} {k : Nat} {e f : Event}

theorem edge_trace (start : initial.rip = other.rip) (ptr : initial.regs.rsp = other.regs.rsp) :
    beginTrace initial = beginTrace other ∧
    finishTrace initial = finishTrace other := by
  have localOp : observe (afterPush initial 6) (instructionAt ⟨6, by decide⟩) =
      observe (afterPush other 6) (instructionAt ⟨6, by decide⟩) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [start]
  rw [beginTrace,beginTrace,localOp]
  simp only [prologueTrace,prologueEvent,spillAddress,finishTrace,popTrace,popEvent,
    ptr,start,and_self]

def Both (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other)
    (i j : Input) (op : Part Access) (s s' : Cpu) :=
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
structure Comparable (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other)
    (i j : Input) : Prop where
  deployment : Deployment c c'
  visible : Visible i j
  session : ∀ s s', (Both c c' i j .session s s') →
    SessionFind.X86_64.PublicEq s s'
  scan : ∀ pass s s', (Both c c' i j (.scan pass) s s') →
    ChallengeFind.X86_64.PublicEq s s'
  create : ∀ k s s', (Both c c' i j (.create k) s s') →
    ChallengeNew.X86_64.PublicInputs s s'
  send : ∀ k issue s s', (Both c c' i j (.send k issue) s s') →
    SendWhoareyou.X86_64.SamePublic s s'
  dispatch : ∀ k s s', (Both c c' i j (.dispatch k) s s') →
    HandleMessage.X86_64.Comparable (c.handler k s) (c'.handler k s') (plaintext i k) 24

theorem same_parts (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j) :
    (route l initial).parts i = (route l other).parts j := by
  have ptr := a.host.platform.origin.trans b.host.platform.origin.symm
  obtain ⟨enter,leave⟩ := edge_trace same.deployment.start ptr
  have routes : (route l initial) = (route l other) := by
    simp only [route,enter,leave,same.deployment.start]
  rw [routes,Route.parts,Route.parts,same.visible.found,
    same.visible.decision (Classical.choice a.decoded) (Classical.choice b.decoded)]

end Discv5.OnMessagePacket.X86_64
