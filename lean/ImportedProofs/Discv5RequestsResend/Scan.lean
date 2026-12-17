import ImportedProofs.Discv5RequestsResend.Update
import ImportedProofs.Discv5RequestDispatch.Preserve

namespace Discv5.RequestsResend
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open NodesPack (after)

structure Scan (l : Layout) (code : Word → Prop) (original : Fin 32)
    (m n : Memory) (i : Input) (pos : Nat) : Prop where
  space : Space l i code
  data : Core n l i
  peer : Node m (record l original.val).base i
  first : SameBytes m n (record l original.val)
  future : ∀ j : Fin 32, pos ≤ j.val → SameBytes m n (record l j.val)
  epoch : SameBytes m n (sequence l)
  counter : SameBytes m n (requestCounter l)
  text : ∀ q, code q → n.read8 q = m.read8 q

def Counts (l : Layout) (m : Memory) :=
  ∀ j : Fin 32, marker m l j.val = 1 → (m.read8 ((record l j.val).base+136)).toNat ≤ 3

variable {l : Layout} {i : Input} {code : Word → Prop} {m n t : Memory} {j k : Fin 32} {pos : Nat}

theorem begin_scan (g : Space l i code) (data : Core m l i)
    (node : Node m (record l k.val).base i) (push : Reply.SaveFrame l code m n) :
    Scan l code k m n i 0 := by
  have stable := save_stable g push
  have same : Protected l m n := ⟨stable.work,stable.actions,fun q hit _ _ => stable.state.byte q hit⟩
  exact ⟨g,same.core g.valid data,node,stable.state.inside (record_inside g.valid k.isLt),
    fun j _ => stable.state.inside (record_inside g.valid j.isLt),
    stable.state.inside (seq_inside g.valid),stable.state.inside (counter_inside g.valid),
    save_text g push⟩

theorem Scan.advance (h : Scan l code k m n i pos) : Scan l code k m n i (pos+1) :=
  {h with future := fun r lo => h.future r (by omega)}

theorem Scan.push (h : Scan l code k m n i pos) (f : Reply.CallFrame l code n t) :
    Scan l code k m t i pos := by
  have stable := call_stable h.space f
  have same : Protected l n t := ⟨stable.work,stable.actions,fun q hit _ _ => stable.state.byte q hit⟩
  exact ⟨h.space,same.core h.space.valid h.data,h.peer,
    h.first.trans (stable.state.inside (record_inside h.space.valid k.isLt)),
    fun r lo => (h.future r lo).trans (stable.state.inside (record_inside h.space.valid r.isLt)),
    h.epoch.trans (stable.state.inside (seq_inside h.space.valid)),
    h.counter.trans (stable.state.inside (counter_inside h.space.valid)),
    fun q hit => (call_text h.space f _ (.inl hit)).trans (h.text q hit)⟩

theorem Scan.pair (h : Scan l code k m n i j.val) {off : Nat} (bound : off+32 ≤ 104) :
    RequestsResend.pair n l j k off = RequestsResend.pair m l j k off := by
  have a := (h.future j (Nat.le_refl _)).inside (field_in h.space.valid j bound)
  have b := h.first.inside (field_in h.space.valid k bound)
  exact compare_stable (fun z hz => a.octet z hz) (fun z hz => b.octet z hz)

theorem Scan.flag (h : Scan l code k m n i j.val) :
    marker n l j.val = marker m l j.val := marker_same (h.future j (Nat.le_refl _))

theorem Scan.buffer (h : Scan l code k m n i j.val) (counts : Counts l m)
    (active : eligible m l (record l k.val).base j.val = true) :
    Buffer (selectSlot l j) i j (wireAt m l j.val) n := by
  have unchanged := h.future j (Nat.le_refl _)
  have fit := counts j (match_iff.mp active).2.1
  have copy := node_same unchanged (match_node active h.peer)
  refine ⟨h.data.select j,rfl,copy,wire_same unchanged h.epoch fit,?_⟩
  have byte : n.read8 ((record l j.val).base+136) = m.read8 ((record l j.val).base+136) :=
    unchanged.octet 136 (by change 136 < 152; decide)
  change (n.read8 ((record l j.val).base+136)).toNat ≤ 3
  rw [byte]
  exact fit

theorem Scan.sent (h : Scan l code k m n i j.val)
    (active : eligible m l (record l k.val).base j.val = true)
    (out : Updated l code j (send m l i j.val).input n t) :
    Scan l code k m t (after (send m l i j.val).input) (j.val+1) := by
  have ne : k ≠ j := by
    intro eq
    subst k
    exact (match_iff.mp active).1 rfl
  refine ⟨out.progress,out.next,⟨h.peer.peer,h.peer.endpoint⟩,
    h.first.trans (out.other k ne),?_,h.epoch.trans out.epoch,h.counter.trans out.counter,
    fun q hit => (out.text q (.inl hit)).trans (h.text q hit)⟩
  intro r lo
  have diff : r ≠ j := by intro eq; subst r; omega
  exact (h.future r (by omega)).trans (out.other r diff)

end Discv5.RequestsResend
