import ImportedProofs.Discv5RequestStart.Fields

namespace Discv5.RequestStart
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open SendMessage (offset_within)

variable {l : Layout} {i : Input} {code : Word → Prop} {m n t u r s : Memory} {j : Fin 32}
  {a : Args} {id expires : Word}

theorem saved_word (g : Space l i code) {off : Nat} (fit : off+8 ≤ 152)
    (same : ∀ k, off ≤ k → k < off+8 → n.read8 (cell l j k) = m.read8 (cell l j k)) :
    n.read64 (cell l j off) = m.read64 (cell l j off) := by
  have sub := offset_within (record_inside g.valid j.isLt).1 (off := off) (n := 8) fit (by decide)
  have eq : SameBytes m n (SendMessage.Layout.atOffset (record l j.val) off 8) := by
    refine ⟨sub.1,?_⟩
    intro q hit
    have atOff := SendMessage.offset_nat (record_inside g.valid j.isLt).1
      (off := off) (n := 8) fit (by decide)
    obtain ⟨lo,hi⟩ := hit
    rw [atOff] at lo hi
    change q.toNat < (record l j.val).base.toNat+off+8 at hi
    let k := q.toNat-(record l j.val).base.toNat
    have low : off ≤ k := by omega
    have high : k < off+8 := by omega
    have addr : cell l j k = q := by
      apply BitVec.eq_of_toNat_eq
      rw [cell,atByte (record_inside g.valid j.isLt).1 (k := k) (by change k < 152; omega)]
      omega
    rw [← addr]
    exact same k low high
  exact eq.first (Nat.le_refl 8)

structure Installed (l : Layout) (code : Word → Prop) (j : Fin 32) (a : Args)
    (i : Input) (m n : Memory) : Prop where
  changed : Changes l code j m n
  counter : n.read64 (l.state+176) = next l m
  image : RecordImage m n (record l j.val).base a (next l m) (i.now+1000) (fun _ => 0)

theorem install (g : Space l i code) (pre : Prepared l code j a.node m n)
    (tag : Tagged l code j (next l m) n r) (kind : Classified l code j a.kind r s)
    (deadline : Patch l code s t j 128 8 (i.now+1000)) (last : Distances l code j a.count a.distances t u) :
    Installed l code j a i m u := by
  obtain ⟨ch,cnt,idx,one⟩ := tag.result g
  obtain ⟨ck,wait,ty,purpose,lookup,two⟩ := kind.result g
  obtain ⟨cd,expiry,three⟩ := deadline_change deadline g
  obtain ⟨cp,count,pairs,four⟩ := last.result g
  have tail := ck.trans (cd.trans cp)
  have full := (ch.prepend pre.changed).extend tail
  have common (k : Nat) (hk : k < 152)
      (outside : k < 104 ∨ 112 ≤ k ∧ k < 124 ∨ 137 ≤ k ∧ k < 140 ∨ 146 ≤ k) :
      u.read8 (cell l j k) = n.read8 (cell l j k) :=
    (four k hk (by omega)).trans ((three k hk (by omega)).trans
      ((two k hk (by omega)).trans (one k hk (by omega))))
  have flags (k : Nat) (lo : 124 ≤ k) (hi : k < 128) :
      u.read8 (cell l j k) = s.read8 (cell l j k) :=
    (four k (by omega) (by omega)).trans (three k (by omega) (by omega))
  refine ⟨full,((tail.counter g).first (Nat.le_refl 8)).trans cnt,
    fun k hk => (common k (by omega) (by omega)).trans (pre.node k hk),?_,?_,
    (flags 124 (by decide) (by decide)).trans wait,(flags 125 (by decide) (by decide)).trans ty,
    (flags 126 (by decide) (by decide)).trans purpose,(flags 127 (by decide) (by decide)).trans lookup,
    ?_,count,fun k lo hi => (common k (by omega) (by omega)).trans (pre.zero k (by omega) (by omega)),
    pairs,fun k lo hi => (common k hi (by omega)).trans (pre.zero k (by omega) hi)⟩
  · refine Eq.trans (saved_word (m := r) (j := j) (off := 104) g (by decide) ?_) idx
    intro k lo hi
    rw [four k (by omega) (by omega),three k (by omega) (by omega),two k (by omega) (by omega)]
  · intro k hk
    have byte := (common (112+k) (by omega) (by omega)).trans (pre.zero (112+k) (by omega) (by omega))
    rw [cell,BitVec.ofNat_add,← BitVec.add_assoc] at byte
    exact byte
  · refine Eq.trans (saved_word (m := t) (j := j) (off := 128) g (by decide) ?_) expiry
    exact fun k lo hi => four k (by omega) (by omega)

theorem Installed.buffer (h : Installed l code j a i m n) (g : Space l i code)
    (ok : a.Valid) (data : Core m l i) (node : Node m a.node i) :
    Buffer (selectSlot l j) i j (message l a m) n := by
  have kept := h.changed.protected g
  have epoch := (kept.field g.valid (off := 104) (count := 8) (by decide) (by decide)).first (Nat.le_refl 8)
  refine ⟨(kept.core g.valid data).select j,rfl,h.image.destination node,h.image.request ok epoch,?_⟩
  change (n.read8 ((record l j.val).base+136)).toNat ≤ 3
  rw [h.image.count,BitVec.toNat_setWidth]
  unfold Args.Valid at ok
  omega

end Discv5.RequestStart
