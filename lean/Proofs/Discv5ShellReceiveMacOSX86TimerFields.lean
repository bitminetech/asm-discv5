import Proofs.Discv5ShellReceiveMacOSX86Acquire

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


def Field (s : Cpu) (off len : Nat) (m n : Mem) :=
  ∀ i < len, n.read (sp s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
    m.read (sp s + BitVec.ofNat 64 off + BitVec.ofNat 64 i)

variable {off len : Nat}

theorem Field.refl (s : Cpu) (off len : Nat) (m : Mem) : Field s off len m m :=
  fun _ _ => rfl

theorem Field.trans (f : Field s off len m n) (g : Field s off len n o) : Field s off len m o :=
  fun i hi => (g i hi).trans (f i hi)

theorem Field.dword (h : Field s off 4 m n) :
    n.readSize .d (sp s + BitVec.ofNat 64 off) = m.readSize .d (sp s + BitVec.ofNat 64 off) :=
  read_dword_same h

theorem Field.word (h : Field s off 8 m n) :
    n.readSize .q (sp s + BitVec.ofNat 64 off) = m.readSize .q (sp s + BitVec.ofNat 64 off) :=
  read_word_unchanged _ h

theorem link_below (p : Val) (i : Nat) (small : i < 216) :
    WordApart (p-8) (p + BitVec.ofNat 64 i) := by
  intro j hj eq
  have eq' : p + BitVec.ofNat 64 (i+8) = p + BitVec.ofNat 64 j := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc,eq,BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 j),← BitVec.add_assoc]
    change p - 8 + 8 + _ = _
    rw [BitVec.sub_add_cancel]
  rw [BitVec.add_right_inj] at eq'
  have size := congrArg BitVec.toNat eq'
  simp only [BitVec.toNat_ofNat] at size
  omega

theorem Field.push (h : Field s off len m n) (pc : Nat) (fit : off+len ≤ 216) :
    Field s off len m (pushed s pc n) := by
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact ((link_below (sp s) (off+i) (by omega)).read n _).trans (by
    rw [BitVec.ofNat_add,← BitVec.add_assoc];exact h i hi)

theorem Field.errno (h : Field s off len m n) (a : Layout s process)
    (err : UInt32) (fit : off+len ≤ 216) :
    Field s off len m (setErrno process n err) := by
  intro i hi
  refine Eq.trans (writeN_outside _ _ _ _ 4 ?_) (h i hi)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact a.tls _ (by omega)

theorem Field.thread (h : Field s off len m n) (a : Layout s process)
    (v : Val) (fit : off+len ≤ 216) :
    Field s off len m (n.writeSize .q (process.thread+8) v) := by
  intro i hi
  refine Eq.trans (WordApart.read ?_ _ _) (h i hi)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact a.head _ (by omega)

theorem Field.store (h : Field s off len m n) (pos : Nat) (sz : Size) (v : Val)
    (fit : off+len ≤ 216) (endAt : pos+sz.bytes ≤ 216)
    (sep : pos+sz.bytes ≤ off ∨ off+len ≤ pos) :
    Field s off len m (n.writeSize sz (sp s + BitVec.ofNat 64 pos) v) := by
  intro i hi
  refine Eq.trans (writeN_outside _ _ _ _ sz.bytes ?_) (h i hi)
  intro j hj eq
  rw [BitVec.add_assoc,BitVec.add_assoc (sp s),BitVec.add_right_inj] at eq
  have val := congrArg BitVec.toNat eq
  simp [BitVec.toNat_add] at val
  omega

def SavedMode (s : Cpu) (old : CancelState) (m : Mem) :=
  m.readSize .d (sp s+168) = (cancelWord old).toBitVec.zeroExtend 64

theorem SavedMode.keep {old : CancelState} (h : SavedMode s old m) (d : Field s 168 4 m n) :
    SavedMode s old n := d.dword.trans h

theorem acquired_mode (a : Layout s process) (u : Cpu) (old : CancelState) (r : QueueOutput) :
    SavedMode s old (queueMemory s u process old r) := by
  have saved : SavedMode s old ((pushed s 80 u.mem).writeSize .d (sp s+168)
      ((cancelWord old).toBitVec.zeroExtend 64)) :=
    read_errno _ ⟨0,sp s+168⟩ (cancelWord old)
  exact saved.keep (((Field.refl s 168 4 _).push 85 (by decide)).errno a r.errno (by decide))

end Timer

end Discv5.ShellReceive.MacOS.X86_64
