import ImportedProofs.Secp256k1ECDH.RISCV64.PublicExit

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64 (Access)
open Secp256k1PublicKey (validScalar)
open Discv5.DeriveKeys (Input ecdhStatus)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem RejectedTrace.public {s t u v : CPU} {left right : List (List Access)}
    (l : RejectedTrace s u left) (k : RejectedTrace t v right)
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t) :
    left = right := by
  obtain ⟨q, _, first, addr, form, _⟩ := l
  obtain ⟨w, _, second, loc, other, _⟩ := k
  have pc : q.pc = w.pc := by rw [addr, loc, p.pc]
  have sp : q.reg 2 = w.reg 2 := by rw [first.stack, second.stack, p.stack]
  rw [form, other, first.public second p hs ht, leave_public pc sp]

theorem CompletedTrace.public {s t u v : CPU} {left right : List (List Access)}
    (l : CompletedTrace s u left) (k : CompletedTrace t v right)
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t)
    (peer : (peerPoint s).isSome = true) (key : validScalar (scalarWords s).value) :
    left = right := by
  obtain ⟨_, q, _, first, addr, form, _⟩ := l
  obtain ⟨_, w, _, second, loc, other, _⟩ := k
  have pc : q.pc = w.pc := by rw [addr, loc, p.pc]
  obtain ⟨before, sp, dst⟩ :=
    first.public second p.pc p.stack p.output peer (p.peer ▸ peer) key
      ((p.validity peer).mp key) (fun _ _ a b => a.public b p hs ht)
  obtain ⟨writes, restore⟩ :=
    finish_public pc sp dst
  rw [form, other, before, writes, restore]

theorem Execution.public {s t u v : CPU} {left right : List (List Access)} {i j : Input}
    (l : Execution s u left i) (k : Execution t v right j)
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t)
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

end Discv5.Imported.Secp256k1ECDH.RISCV64
