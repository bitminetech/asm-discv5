import ImportedProofs.Discv5OnFindNode.X86_64Edit
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

theorem Start.temp (o : Start l i d code initial) :
    SendMessage.Within (spill l) (own l) := by
  have h := o.envelope.valid
  have size : (own l).bytes = 80 := by rw [own,o.arch]
  change (top l).toNat + (own l).bytes ≤ 2^64 at h
  refine ⟨?_,?_⟩
  · change (top l).toNat + 8 ≤ 2^64
    omega
  · intro q hit
    refine ⟨hit.1,?_⟩
    rw [size]
    exact Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 8 ≤ 80) _)

theorem kept_distance (o : Start l i d code initial)
    (keep : ∀ a, borrow l code a → (byteView t.mem).read8 a = (byteView s.mem).read8 a) :
    t.mem.readSize .q (top l) = s.mem.readSize .q (top l) := by
  have same : SameBytes (byteView s.mem) (byteView t.mem) (spill l) :=
    ⟨o.temp.1,fun a hit => keep a (.inr (o.temp.2 a hit))⟩
  rw [byteView_read64,byteView_read64]
  exact same.first (Nat.le_refl 8)

theorem stash (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 54) s) (w : Word)
    (value : s.regs.rax = w) :
    let t := stashDistanceState initial.rip (top l) w s
    Replay initial.rip (continuation initial) s (stashDistanceTrace initial.rip (top l)) t ∧
    Pinned l code initial (sitePC initial.rip 56) t ∧
    Unchanged l (byteView s.mem) (byteView t.mem) ∧ t.mem.readSize .q (top l) = w := by
  have free (z : Nat) (fit : z < 8) : ¬ (callerCode initial).Contains (top l+BitVec.ofNat 64 z) :=
    fun bad => o.envelope.separate _ (o.image _ bad) (o.temp.2 _ (in_word o.temp.1 fit))
  have step := stashDistance_run o.entry (h.cursor o trivial) (by rw [h.sp,BitVec.add_zero]) value free
  have outside (a : Address) (miss : ¬ (spill l).Contains a) :
      (byteView (s.mem.writeSize .q (top l) w)).read8 a = (byteView s.mem).read8 a := by
    apply Bucket.X86_64.writeN_outside s.mem (top l) a w 8
    intro k hk eq
    subst a
    exact miss (in_word o.temp.1 hk)
  refine ⟨step.1,⟨rfl,h.sp,h.work,h.fixed,h.live,?_⟩,?_,Bucket.X86_64.read_write_word _ _ _⟩
  · intro a hit
    apply Eq.trans _ (h.frame a hit)
    apply outside
    rcases hit with text | slot
    · exact fun bad => o.envelope.separate a text (o.temp.2 a bad)
    · exact slot.2
  · intro a data
    exact outside a (fun bad => (o.envelope.data data).2 (o.temp.2 a bad))

end Discv5.OnFindNode.X86_64
