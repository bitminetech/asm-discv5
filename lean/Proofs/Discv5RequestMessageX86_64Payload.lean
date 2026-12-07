import Proofs.Discv5RequestMessageX86_64Dispatch
import Proofs.Discv5RequestMessageX86_64UInt
import Proofs.Discv5RequestMessageEthLib

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spills spillAddress offset_in read_word_unchanged writeN_outside)

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

def SameTemp (s : Cpu) (m n : Mem) : Prop :=
  ∀ p, (temporary s).Contains p → m.read p = n.read p

def payloadBytes (s : Cpu) : List (BitVec 8) :=
  payload (requestIdValue s) (requestType s) (sequence s) (distances s)

def prefixBytes (s : Cpu) : List (BitVec 8) := 136#8 :: idBytes s

theorem prefix_size (s : Cpu) : (prefixBytes s).length = 9 := by
  simp [prefixBytes, idBytes, StoreBE.ethlibEncode_eq_encode]

theorem uint_bound (value : Address) : (uintBytes value).length ≤ 9 := by
  change (RLPUInt.ethlibReference value).length ≤ 9
  rw [RLPUInt.ethlibReference_eq]
  exact RLPUInt.reference_bound value

theorem SameTemp.trans {s : Cpu} {a b c : Mem} (before : SameTemp s a b) (after : SameTemp s b c) :
    SameTemp s a c :=
  fun p inside => (before p inside).trans (after p inside)

theorem temp_call_eq {auth : Authority} {s : Cpu} (entry : Entry auth s) (m : Mem) (resume : Address) :
    SameTemp s (m.writeSize .q (spillAddress s 8) resume) m := by
  intro p inside
  unfold Mem.writeSize
  apply writeN_outside
  intro i hi eq
  exact entry.temporarySeparate (stack s) (by simp) p
    (eq ▸ slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 8) hi) inside

theorem read_stable {auth : Authority} {s : Cpu} {m : Mem} (entry : Entry auth s) (frame : Frame s m)
    (loan : Region) (listed : loan ∈ readRegions s) (off : Nat) (fit : off + 8 ≤ loan.size) :
    m.readSize .q (loan.base + BitVec.ofNat 64 off) =
      s.mem.readSize .q (loan.base + BitVec.ofNat 64 off) := by
  apply read_word_unchanged
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply frame
  exact stable_outside entry (List.mem_append_right _ listed)
    (offset_in (entry.inputsValid loan listed) (by omega))

theorem writeBytes_eq (m : Mem) (p : Address) (bytes : List (BitVec 8)) :
    StoreBE.X86_64.writeBytes m p bytes = Discv5.Copy.X86_64.writeBytes m p bytes := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih =>
    change StoreBE.X86_64.writeBytes (m.write p b) (p + 1#64) rest = _
    exact ih _ _

theorem writeBytes_append (m : Mem) (p : Address) (front back : List (BitVec 8)) :
    StoreBE.X86_64.writeBytes m p (front ++ back) =
      StoreBE.X86_64.writeBytes (StoreBE.X86_64.writeBytes m p front) (p + BitVec.ofNat 64 front.length) back := by
  induction front generalizing m p with
  | nil => simp [StoreBE.X86_64.writeBytes]
  | cons b rest ih =>
    simp only [List.cons_append, StoreBE.X86_64.writeBytes, List.length_cons]
    rw [ih, BitVec.add_assoc, BitVec.ofNat_add]
    exact congrArg (fun q => StoreBE.X86_64.writeBytes
      (StoreBE.X86_64.writeBytes (m.write p b) (p + 1#64) rest) (p + q) back) (BitVec.add_comm _ _)

theorem writes_same_at {m n : Mem} (p a : Address) (bytes : List (BitVec 8))
    (same : m.read a = n.read a) :
    (StoreBE.X86_64.writeBytes m p bytes).read a = (StoreBE.X86_64.writeBytes n p bytes).read a := by
  induction bytes generalizing m n p with
  | nil => exact same
  | cons b rest ih =>
    apply ih
    by_cases sameAddress : p = a
    · subst p
      simp
    · rw [Mem.read_write_ne _ _ _ _ (Ne.symm sameAddress), Mem.read_write_ne _ _ _ _ (Ne.symm sameAddress)]
      exact same

theorem SameTemp.written {s : Cpu} {m n : Mem} (same : SameTemp s m n)
    (p : Address) (bytes : List (BitVec 8)) :
    SameTemp s (StoreBE.X86_64.writeBytes m p bytes) (StoreBE.X86_64.writeBytes n p bytes) :=
  fun x within => writes_same_at p x bytes (same x within)

theorem SameTemp.read_prefix {auth : Authority} {s : Cpu} {m n : Mem} (entry : Entry auth s)
    (same : SameTemp s m n) (off size : Nat) (fit : off + size ≤ 37) :
    Discv5.Copy.X86_64.readBytes m (source s + BitVec.ofNat 64 off) size =
      Discv5.Copy.X86_64.readBytes n (source s + BitVec.ofNat 64 off) size := by
  apply MsgFinish.X86_64.readBytes_eq
  intro i hi
  exact same _ (temp_point entry off size i fit hi)

private theorem prefix_image (m : Mem) (p : Address) (id : List (BitVec 8)) :
    StoreBE.X86_64.writeBytes (m.writeSize .b p 136) (p + 1#64) id =
      StoreBE.X86_64.writeBytes m p (136#8 :: id) := by
  unfold Mem.writeSize
  rfl

theorem id_prefix {auth : Authority} {s t : Cpu} (entry : Entry auth s) {i : Site} (ready : Dispatch s t i) :
    SameTemp s t.mem (StoreBE.X86_64.writeBytes (spills s 6) (source s) (prefixBytes s)) := by
  have agree : SameTemp s
      (StoreBE.X86_64.writeBytes ((initialized s).writeSize .q (spillAddress s 8) (sitePC s.rip 15))
        (source s + 1#64) (idBytes s))
      (StoreBE.X86_64.writeBytes (initialized s) (source s + 1#64) (idBytes s)) :=
    SameTemp.written (temp_call_eq entry (initialized s) (sitePC s.rip 15)) (source s + 1#64) (idBytes s)
  have image := prefix_image (spills s 6) (source s) (idBytes s)
  unfold prefixBytes
  rw [← image]
  change SameTemp s t.mem (StoreBE.X86_64.writeBytes (initialized s) (source s + 1#64) (idBytes s))
  exact ready.memory.symm ▸ agree

end Discv5.RequestMessage.X86_64
