import ImportedProofs.Secp256k1ECDH.X86_64.PublicExit

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Secp256k1PublicKey (validScalar)
open Discv5.DeriveKeys (Input ecdhStatus)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem RejectedTrace.public {s t u v : Cpu} {a b : Authority} {left right : List Event}
    (l : RejectedTrace s u a left) (k : RejectedTrace t v b right)
    (p : PublicInputs s t) (hs : Resources s a) (ht : Resources t b) :
    left = right := by
  obtain ⟨q, _, first, addr, form, _⟩ := l
  obtain ⟨w, _, second, loc, other, _⟩ := k
  have pc : q.rip = w.rip := by rw [addr, loc, p.pc]
  have sp : q.regs.get .rsp = w.regs.get .rsp := by rw [first.stack.1, second.stack.1, p.stack]
  rw [form, other, first.public second p hs ht, leave_public pc sp first.stack.2 second.stack.2]

theorem CompletedTrace.public {s t u v : Cpu} {a b : Authority} {left right : List Event}
    (l : CompletedTrace s u a left) (k : CompletedTrace t v b right)
    (p : PublicInputs s t) (hs : Resources s a) (ht : Resources t b)
    (peer : (peerPoint s).isSome = true) (key : validScalar (scalarWords s).value) :
    left = right := by
  obtain ⟨_, q, _, first, addr, form, _⟩ := l
  obtain ⟨_, w, _, second, loc, other, _⟩ := k
  have pc : q.rip = w.rip := by rw [addr, loc, p.pc]
  obtain ⟨before, sp, dst, liveS, liveT⟩ :=
    first.public second p.pc p.stack p.output peer (p.peer ▸ peer) key
      ((p.validity peer).mp key) (fun _ _ a b => a.public b p hs ht)
  obtain ⟨writes, restore⟩ :=
    finish_public pc sp dst liveS liveT
  rw [form, other, before, writes, restore]

theorem Execution.public {s t u v : Cpu} {a b : Authority} {left right : List Event} {i j : Input}
    (l : Execution s u a left i) (k : Execution t v b right j)
    (p : PublicInputs s t) (hs : Resources s a) (ht : Resources t b)
    (peerS : peerPoint s = i.lift) (peerT : peerPoint t = j.lift)
    (keyS : (scalarWords s).value = i.scalar) (keyT : (scalarWords t).value = j.scalar) :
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
        exact l.public k p hs ht peer key
      · contradiction
    · contradiction
  · rw [if_neg zero] at l k
    exact l.public k p hs ht

end Discv5.Imported.Secp256k1ECDH.X86_64
