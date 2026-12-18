import ImportedProofs.Secp256k1ECDH.ARM64.PublicExit

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open Secp256k1PublicKey (validScalar)
open Discv5.DeriveKeys (Input ecdhStatus)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem RejectedTrace.public {s t u v : State} {left right : List InstructionObservation}
    (l : RejectedTrace s u left) (k : RejectedTrace t v right)
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t) (link : u.pc = v.pc) :
    left = right := by
  obtain ⟨q, _, first, addr, form, gs, rfl⟩ := l
  obtain ⟨w, _, second, loc, other, gt, rfl⟩ := k
  have pc : q.pc = w.pc := by rw [addr, loc, p.pc]
  have sp : q.sp = w.sp := by rw [first.stack.1, second.stack.1, p.stack]
  rw [form, other, first.public second p hs ht, leave_public pc sp gs gt link]

theorem CompletedTrace.public {s t u v : State} {left right : List InstructionObservation}
    (l : CompletedTrace s u left) (k : CompletedTrace t v right)
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t)
    (peer : (peerPoint s).isSome = true) (key : validScalar (scalarWords s).value)
    (link : u.pc = v.pc) :
    left = right := by
  obtain ⟨_, q, _, first, addr, form, liveS, gs, rfl⟩ := l
  obtain ⟨_, w, _, second, loc, other, liveT, gt, rfl⟩ := k
  have pc : q.pc = w.pc := by rw [addr, loc, p.pc]
  obtain ⟨before, sp, dst, ls, lt⟩ :=
    first.public second hs.entry ht.entry p.pc p.stack p.output peer (p.peer ▸ peer) key
      ((p.validity peer).mp key) (fun _ _ a b => a.public b p hs ht)
  obtain ⟨writes, restore⟩ :=
    finish_public pc sp dst addr ls (by rw [p.pc]; exact lt) liveS liveT gs gt link
  rw [form, other, before, writes, restore]

theorem Execution.public {s t u v : State} {left right : List InstructionObservation} {i j : Input}
    (l : Execution s u left i) (k : Execution t v right j)
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t)
    (peerS : peerPoint s = i.lift) (peerT : peerPoint t = j.lift)
    (keyS : (scalarWords s).value = i.scalar) (keyT : (scalarWords t).value = j.scalar)
    (link : u.pc = v.pc) :
    left = right ∧ ecdhStatus i = ecdhStatus j := by
  have status : ecdhStatus i = ecdhStatus j := by
    rw [ecdhStatus, ecdhStatus, ← peerS, ← peerT, ← keyS, ← keyT, ← p.peer]
    by_cases good : (peerPoint s).isSome = true
    · simp only [if_pos good, p.validity good]
    · rw [if_neg good, if_neg good]
  refine ⟨?_, status⟩
  unfold Execution at l k
  rw [← status] at k
  by_cases zero : ecdhStatus i = 0
  · rw [if_pos zero] at l k
    rw [ecdhStatus, ← peerS, ← keyS] at zero
    split at zero
    · rename_i peer
      split at zero
      · rename_i key
        exact l.public k p hs ht peer key link
      · contradiction
    · contradiction
  · rw [if_neg zero] at l k
    exact l.public k p hs ht link

end Discv5.Imported.Secp256k1ECDH.ARM64
