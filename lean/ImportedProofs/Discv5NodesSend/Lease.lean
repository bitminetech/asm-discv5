import ImportedProofs.Discv5NodesSend.Borrow
import Reference.Discv5ResultRecord

namespace Discv5.NodesSend
open SendMessage (Layout Input Word Within)
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open Discv5.Reference.ResultRecord

variable {l : Layout} {i : Input} {m : Memory} {rec : Record}

structure Lease (l : Layout) (m : Memory) (rec : Record) : Prop extends Borrow l m rec where
  state : m.read64 (l.scratch.base+8#64) = l.state
  canonical : rec.Canonical

theorem Lease.size_eq (d : Lease l m rec) : rec.size.toNat = rec.bytes.length := by
  rw [Record.size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := d.canonical.2; omega)]

theorem Lease.localLength (d : Lease l m rec) (z : rec.selector = 0#64) :
    (m.read64 (l.state+184#64)).toNat ≤ capacity := by
  have e := d.length
  simp only [Record.lenAddr,Record.base,if_pos z] at e
  rw [e,d.size_eq]
  exact d.canonical.2

theorem Lease.slotLength (d : Lease l m rec) (z : rec.selector ≠ 0#64) :
    (m.read64 (rec.selector+136#64)).toNat ≤ capacity := by
  have e := d.length
  simp only [Record.lenAddr,Record.base,if_neg z] at e
  rw [e,d.size_eq]
  exact d.canonical.2

theorem Lease.pair (d : Lease l m rec) :
    access m.read64 l.scratch.base rec.selector = (rec.ptr l,rec.size) := by
  have h := d.length
  by_cases z : rec.selector = 0#64
  · simp only [Record.ptr,Record.lenAddr,Record.base,if_pos z] at h ⊢
    rw [access,if_pos z]
    change (m.read64 (l.scratch.base+8#64)+192#64,
      m.read64 (m.read64 (l.scratch.base+8#64)+184#64)) = _
    rw [d.state,h]
  · simp only [Record.ptr,Record.lenAddr,Record.base,if_neg z] at h ⊢
    rw [access,if_neg z]
    exact Prod.ext rfl h

theorem Lease.localValid (v : l.Valid i) :
    (⟨l.scratch.base,16⟩ : Region).Valid ∧ (⟨l.state,192 + capacity⟩ : Region).Valid := by
  have s : l.scratch.base.toNat + l.scratch.bytes ≤ 2^64 := v.scratch.1
  have t : l.state.toNat + 245392 ≤ 2^64 := v.state.1
  have := v.room
  change l.scratch.base.toNat + 16 ≤ 2^64 ∧ l.state.toNat + (192 + 300) ≤ 2^64
  omega

end Discv5.NodesSend
