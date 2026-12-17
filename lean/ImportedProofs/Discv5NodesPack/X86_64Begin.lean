import ImportedProofs.Discv5NodesPack.X86_64Count

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 1200000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

open Discv5.Bucket.X86_64 (writeN_outside read_word_unchanged read_write_word)
open Discv5.ChallengeFind.X86_64 (writeWord)

theorem keep_start (m : Mem) (sp value : Address) :
    (m.writeSize .q (sp+8) value).readSize .q (sp+0) = m.readSize .q (sp+0) := by
  rw [show sp + 0 = sp from BitVec.add_zero sp]
  apply read_word_unchanged
  intro j hj
  exact writeN_outside m (sp+8) (sp+BitVec.ofNat 64 j) value 8 (by
    intro k hk eq
    rw [BitVec.add_assoc] at eq
    have cancel := (BitVec.add_right_inj sp).mp eq
    have nat := congrArg BitVec.toNat cancel
    change (BitVec.ofNat 64 j).toNat = (8#64 + BitVec.ofNat 64 k).toNat at nat
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at nat
    omega)

theorem Storage.stored (o : Start l I R flag code initial) (w : Storage l code initial r i s)
    {slot : Crypto.Baseline.Region} (inside : SendMessage.Within slot (outer l))
    (sep : slot.Disjoint (spillsArea l))
    (away : ∀ q, ¬ slot.Contains q → (byteView t.mem).read8 q = (byteView s.mem).read8 q) :
    Storage l code initial r i t ∧ Unchanged l (byteView s.mem) (byteView t.mem) := by
  have stable : Unchanged l (byteView s.mem) (byteView t.mem) :=
    fun q h => away q fun z => (o.space.data w.inputs.valid h).2.1 (inside.2 q z)
  exact ⟨⟨w.inputs.transfer stable,fun q h =>
    (away q (fun z => o.space.outside q h (inside.2 q z))).trans (w.text _ h),
    w.saved.trans ⟨w.saved.valid,fun q h => away q (fun z => sep q ⟨z,h⟩)⟩⟩,stable⟩

private theorem written_outside (m : Mem) (v : Address) (slot : Crypto.Baseline.Region)
    (size : slot.bytes = 8) (valid : slot.Valid) :
    ∀ q, ¬ slot.Contains q →
    (byteView (m.writeSize .q slot.base v)).read8 q = (byteView m).read8 q := by
  intro q free
  apply writeN_outside m slot.base q v 8
  intro j hj hit
  apply free
  rw [hit]
  exact Crypto.ARM64.Imported.caller_region_contains_offset slot valid j (size.symm ▸ hj)

theorem Storage.local_write (o : Start l I R flag code initial) (w : Storage l code initial r i s)
    (sp : s.regs.rsp = (stack initial).base)
    (off : Nat) (fit : off+8 ≤ 24) (value next : Address) :
    let t := writeWord s (s.regs.rsp + BitVec.ofNat 64 off) value next
    Storage l code initial r i t ∧ Unchanged l (byteView s.mem) (byteView t.mem) := by
  let t := writeWord s (s.regs.rsp + BitVec.ofNat 64 off) value next
  let slot := SendMessage.Layout.atOffset (outer l) off 8
  have pos : (outer l).base = s.regs.rsp := by rw [o.parent,sp]
  have room : (outer l).bytes = 80 := by rw [o.parent]
  have inside : SendMessage.Within slot (outer l) :=
    SendMessage.offset_within o.space.valid (by omega) (by decide)
  have sep : slot.Disjoint (spillsArea l) :=
    SendMessage.offsets_apart o.space.valid fit (by omega) (by decide) (by decide)
  apply Storage.stored o w inside sep
  change ∀ q, ¬ slot.Contains q →
    (byteView (s.mem.writeSize .q (s.regs.rsp + BitVec.ofNat 64 off) value)).read8 q = (byteView s.mem).read8 q
  rw [← pos]
  exact written_outside s.mem value slot rfl inside.1

theorem Here.begin_step (o : Start l I R flag code initial) (w : Here l code initial flag r i r.lo (num n) 13 s) :
    Replay initial.rip (continuation initial) s (beginGroupTrace initial.rip s.regs.rsp) (beginGroup initial.rip s) ∧
    Group l code initial flag r i 0 n 15 (beginGroup initial.rip s) ∧
    Unchanged l (byteView s.mem) (byteView (beginGroup initial.rip s).mem) := by
  have h := w.regs
  have path := beginGroup_run o.entry (w.cursor o) h.sp
  have idx : ix r 0 = r.lo := rfl
  have len : bytes r 0 = 0 := by rfl
  obtain ⟨one,a⟩ := w.mem.local_write o h.sp 0 (by decide) s.regs.r13 (sitePC initial.rip 14)
  obtain ⟨two,b⟩ := one.local_write o h.sp 8 (by decide) 0 (sitePC initial.rip 15)
  refine ⟨path.1,⟨⟨path.2.pc,?_,two⟩,?_,?_⟩,a.trans b⟩
  · rw [idx]
    exact ⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    h.sp,
    h.live,
    h.df⟩
  · exact (keep_start (s.mem.writeSize .q (s.regs.rsp+0) s.regs.r13) s.regs.rsp 0).trans
      ((read_write_word _ _ _).trans h.idx)
  · rw [len]
    exact read_write_word _ _ _

end Discv5.NodesPack.X86_64
