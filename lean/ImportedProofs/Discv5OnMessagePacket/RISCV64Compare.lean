import ImportedProofs.Discv5OnMessagePacket.RISCV64OpenPair

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch (Prefix)
open Discv5.Bucket.RISCV64 (slotAddress)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {k : Nat} {e f : Event}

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

def Both (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (i j : Input) (op : Part Access) (s s' : Machine) :=
  Prefix (Step c i) ((route linked l initial).parts i) initial op s ∧
  Prefix (Step c' j) ((route linked l other).parts j) other op s'

theorem Both.member {op} (seen : Both c c' i j op s s') :
    op ∈ (route linked l initial).parts i := by
  obtain ⟨before,tail,_,eq,_⟩ := seen.1
  rw [eq]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- Compare the declared public inputs of reached services, including
    table occupancy and match tests. No event or trace occurs in these
    tests of the two call states. -/
structure Comparable (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (i j : Input) : Prop where
  deployment : Deployment c c'
  visible : Visible i j
  session : ∀ s s', (Both c c' i j .session s s') →
    SessionFind.RISCV64.PublicEq p p s s'
  scan : ∀ pass s s', (Both c c' i j (.scan pass) s s') →
    ChallengeFind.RISCV64.PublicEq p p s s'
  create : ∀ k s s', (Both c c' i j (.create k) s s') →
    ChallengeNew.RISCV64.SamePublic (c.mintCPU s) (c'.mintCPU s')
  send : ∀ k issue s s', (Both c c' i j (.send k issue) s s') →
    SendWhoareyou.RISCV64.SamePublic (c.sendCPU s) (c'.sendCPU s')
  dispatch : ∀ k s s', (Both c c' i j (.dispatch k) s s') →
    HandleMessage.RISCV64.Comparable (c.handler k s) (c'.handler k s') (plaintext i k) 24

theorem same_parts (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j) :
    (route linked l initial).parts i = (route linked l other).parts j := by
  have ptr := a.host.platform.origin.trans b.host.platform.origin.symm
  obtain ⟨enter,leave⟩ := edge_trace (MessageDecrypt.RISCV64.callerAddress linked) ptr
  have routes : (route linked l initial) = (route linked l other) := by
    unfold route
    rw [enter,leave]
    rfl
  rw [routes,Route.parts,Route.parts,same.visible.found,
    same.visible.decision (Classical.choice a.decoded) (Classical.choice b.decoded)]

end Discv5.OnMessagePacket.RISCV64
