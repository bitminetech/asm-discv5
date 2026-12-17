import ImportedProofs.Discv5NodesPack.Space

namespace Discv5.NodesPack
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {m n : Memory}

open NodesSend (Request Record)

variable {r : Request} {code : Address → Prop} {t : Memory}

def SaveFrame (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ (outer l).Contains q → n.read8 q = m.read8 q

def Unchanged (l : Layout) (m n : Memory) :=
  ∀ q, Reply.Data l q → n.read8 q = m.read8 q

theorem Unchanged.reply (u : Unchanged l m n) (v : l.Valid i) : Reply.Stable l m n :=
  Reply.stable v fun q h _ => u q h

theorem Unchanged.stable (u : Unchanged l m n) : Stable l m n :=
  fun q h => u q (.inr (.inl h.1))

theorem Unchanged.trans (a : Unchanged l m n) (b : Unchanged l n t) :
    Unchanged l m t := fun q h => (b q h).trans (a q h)

theorem Unchanged.result (u : Unchanged l m n) (v : l.Valid i) (out : Functional l i n t) :
    Functional l i m t := (u.reply v).result out

theorem InputAt.transfer (d : InputAt l r i m) (same : Unchanged l m n) : InputAt l r i n := by
  have stable := same.reply d.valid
  have data := d.data
  refine ⟨⟨data.ready,⟨data.source.range,?_,?_⟩,same.stable.parsed d.valid data.ready data.parsed,
    OnTalkReq.before d.valid data.before stable,data.slots⟩,d.valid,d.dest⟩
  · intro k fit
    have bound := data.source.range
    unfold Request.stop at bound
    exact (same.stable.selector d.valid (j := r.start+k) (by omega)).trans (data.source.selected k fit)
  · intro rec h
    exact (data.source.records rec h).keep d.valid (data.ready.canonical rec h) stable.state

theorem SaveFrame.data (f : SaveFrame l code m n) (g : Space l code) (v : l.Valid i) :
    Unchanged l m n := fun q h => f q (g.data v h).1 (g.data v h).2.1

theorem SaveFrame.text (f : SaveFrame l code m n) (g : Space l code) :
    ∀ q, code q → n.read8 q = m.read8 q := fun q h => f q (.inl (.inl (.inl h))) (g.outside q h)

def ix (r : Request) (k : Nat) := BitVec.ofNat 64 (r.start+k)
def bytes (r : Request) (k : Nat) := BitVec.ofNat 64 (used r k)
def num (n : Nat) := BitVec.ofNat 64 n

theorem number_succ (n : Nat) : num n + 1 = num (n+1) := (BitVec.ofNat_add ..).symm
theorem ix_succ (r : Request) (k : Nat) : ix r k + 1 = ix r (k+1) := by
  rw [ix,ix,← Nat.add_assoc,BitVec.ofNat_add (r.start+k)]
  rfl

theorem rest_hi (r : Request) : (rest r).hi = r.hi := by rw [Request.hi,stop_eq]; rfl

theorem fits_next (h : Ready r) {k : Nat} (fit : k < r.records.length) :
    (ix r k).toNat < r.hi.toNat := by
  have bound := h.count
  unfold Request.stop at bound
  rw [Request.hi,Request.stop,ix,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem ended (e : (rest r).records = []) : ix r (width r) = r.hi := by
  have len := limit_count r
  rw [e,List.length_nil,Nat.add_zero] at len
  rw [len]
  rfl

theorem again (h : Ready r) (e : (rest r).records ≠ []) :
    (ix r (width r)).toNat < r.hi.toNat := by
  have p := List.length_pos_iff.mpr e
  have len := limit_count r
  exact fits_next h (by omega)

theorem bytes_final (r : Request) : bytes r (width r) = (packet r).size := by
  rw [bytes,final_size]
  rfl

end Discv5.NodesPack
