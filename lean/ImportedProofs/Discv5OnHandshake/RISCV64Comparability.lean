import ImportedProofs.Discv5OnHandshake.RISCV64Settlement

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {e f : Event}

open Discv5.Bucket.RISCV64 (slotAddress)

theorem edge_trace (base : Address) (ptr : stackPointer initial = stackPointer other) :
    beginTrace base initial = beginTrace base other ∧
    exitTrace initial base = exitTrace other base := by
  have saved (n : Nat) : spillTrace initial base n = spillTrace other base n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [spillTrace,spillTrace]
      split
      · rw [ih,slotAddress,slotAddress,stack,stack,ptr]
      · exact ih
  refine ⟨?_,?_⟩
  · rw [beginTrace,beginTrace,saved]; rfl
  · simp only [exitTrace,restoreTrace,slotAddress,stack,ptr]

structure Deployment (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other) : Prop where
  offset : c.offset = c'.offset
  record : c.record = c'.record
  signature : c.signature = c'.signature
  derive : c.derive = c'.derive

def Both (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (i j : Input) (op : Part Access) (s s' : Machine) :=
  RequestDispatch.Prefix (Step c i) ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i) initial op s ∧
  RequestDispatch.Prefix (Step c' j) ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l other).parts j) other op s'

theorem Both.member {op} (seen : Both c c' i j op s s') :
    op ∈ (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i := by
  obtain ⟨before,tail,_,eq,_⟩ := seen.1
  rw [eq]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- Public deployment, wire fields and the public inputs of reached services.
    The record parser precedes any use of the key schedule. -/
structure Comparable (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (i j : Input) : Prop where
  deployment : Deployment c c'
  visible : Visible i j
  scan : ∀ s s', Both c c' i j (.child .probe) s s' →
    ChallengeFind.RISCV64.PublicEq p p s s'
  decode : ∀ s s', Both c c' i j (.child .decode) s s' →
    ∀ r, s.regs.get? r = s'.regs.get? r
  node : ∀ s s', Both c c' i j (.child .node) s s' →
    NodeFind.RISCV64.PublicEq p p s s'
  cache : ∀ s s', Both c c' i j (.child .put) s s' → CachePublic i j
  add : ∀ s s' (r : ENRDecode.CheckedRecord), Both c c' i j (.child .add) s s' →
    ENRDecode.reference 10240 i.record = .checked r →
    NodeAdd.RISCV64.PublicEq p p s s' r.record r.record
  dispatch : ∀ x y s s', Both c c' i j (.child .dispatch) s s' → UsesKey i x → UsesKey j y →
    HandleMessage.RISCV64.Comparable (c.handler i x s) (c'.handler j y s') (plaintext i x) 24

theorem same_parts (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j) :
    (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i = (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l other).parts j := by
  have ptr := a.host.platform.origin.trans b.host.platform.origin.symm
  obtain ⟨enter,leave⟩ := edge_trace (MessageDecrypt.RISCV64.handshakeAddress linked) ptr
  have routes : (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) = (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l other) := by
    simp only [plan,entryTrace,enter,leave]
  rw [routes]
  exact same.visible.parts _ (Classical.choice a.decoded) (Classical.choice b.decoded)

end Discv5.OnHandshake.RISCV64
