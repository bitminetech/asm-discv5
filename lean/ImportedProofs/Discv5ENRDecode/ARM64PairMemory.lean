import ImportedProofs.Discv5ENRDecode.ARM64PairContinue
import ImportedProofs.Discv5ENRDecode.ARM64PrepareRLP

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Discv5.Zero.ARM64 (Within)
open Crypto.ARM64.Imported (canRead_write32 canRead_write64)
open Discv5.Bucket.ARM64 (write_bytes_preserves_read)

theorem pairSlotMemory_frame (base : BitVec 64) (s : State) :
    PairFrame (s.readReg64 .x17) s.mem (pairSlotMemory base s) :=
  (pairWritePrefix_frame base s).trans
    ((PairFrame.write32 _ 8 _ (by decide)).trans (PairFrame.write32 _ 12 _ (by decide)))

theorem pairContinuedMemory_frame (base : BitVec 64) (s : State) :
    (∀ a, ¬ Within (s.readReg64 .x17) 24 a → ¬ Within (s.readReg64 .x21) 136 a →
      (pairContinuedMemory base s).cells a = s.mem.cells a) ∧
    ∀ a, (pairContinuedMemory base s).perm a = s.mem.perm a := by
  have slot := pairSlotMemory_frame base s
  by_cases string : s.mem.read64 (s.readReg64 .x12) = 1#64
  · rw [pairContinuedMemory, if_pos string]
    have h := stringFieldFrame (pairDispatchState base s)
    change FieldFrame (s.readReg64 .x21) (pairSlotMemory base s)
      (stringFieldMemory (pairDispatchState base s)) at h
    exact ⟨fun a apartSlot apartFields => (h.1 a apartFields).trans (slot.1 a apartSlot),
      fun a => (h.2 a).trans (slot.2 a)⟩
  · rw [pairContinuedMemory, if_neg string]
    exact ⟨fun a apartSlot _ => slot.1 a apartSlot, slot.2⟩

theorem pairContinuedMemory_keep {base : BitVec 64} {s : State} {a : BitVec 64}
    (slot : ¬ Within (s.readReg64 .x17) 24 a)
    (fields : ¬ Within (s.readReg64 .x21) 136 a) :
    (pairContinuedMemory base s).read8 a = s.mem.read8 a := by
  simp only [Memory.read8, (pairContinuedMemory_frame base s).1 a slot fields]

theorem pairSlotMemory_canRead {base : BitVec 64} {s : State} {addr : BitVec 64} {n : Nat}
    (ready : s.mem.canRead addr n = true) :
    (pairSlotMemory base s).canRead addr n = true := by
  unfold pairSlotMemory pairWritePrefix
  simp only [State.setMem, State.setPC]
  repeat' apply canRead_write32
  exact ready

private theorem stringFieldMemory_canRead {s : State} {addr : BitVec 64} {n : Nat}
    (ready : s.mem.canRead addr n = true) :
    (stringFieldMemory s).canRead addr n = true := by
  cases exactCase : fieldCase s with
  | ignore | id | invalidId =>
    simpa only [stringFieldMemory, exactCase] using ready
  | ipv4 =>
    simp only [stringFieldMemory, exactCase, ipv4FieldMemory]
    split
    · apply canRead_write64
      apply canRead_write32
      exact ready
    · exact ready
  | ipv6 =>
    simp only [stringFieldMemory, exactCase, ipv6FieldMemory]
    split
    · repeat' apply canRead_write64
      exact ready
    · exact ready
  | udp4 | udp6 =>
    simp only [stringFieldMemory, exactCase, portFieldMemory]
    split
    · repeat' apply canRead_write64
      exact ready
    · exact ready
  | secp =>
    simp only [stringFieldMemory, exactCase, secpFieldMemory]
    split
    · exact write_bytes_preserves_read _ _ _ _ _ ready
    · exact ready

theorem pairContinuedMemory_canRead {base : BitVec 64} {s : State} {addr : BitVec 64} {n : Nat}
    (ready : s.mem.canRead addr n = true) :
    (pairContinuedMemory base s).canRead addr n = true := by
  unfold pairContinuedMemory
  split
  · apply stringFieldMemory_canRead
    exact pairSlotMemory_canRead ready
  · exact pairSlotMemory_canRead ready

theorem canWrite_ofSamePerm {m n : Memory} (perm : ∀ a, n.perm a = m.perm a)
    (a : BitVec 64) (width : Nat) : n.canWrite a width = m.canWrite a width := by
  unfold Memory.canWrite
  induction width generalizing a with
  | zero => rfl
  | succ width ih => simp only [Memory.allPerm, perm, ih]

theorem canExec_ofSameCells {m n : Memory} (a : BitVec 64) (width : Nat)
    (cells : ∀ i < width, n.cells (a + BitVec.ofNat 64 i) = m.cells (a + BitVec.ofNat 64 i)) :
    n.canExec a width = m.canExec a width := by
  simp only [Memory.canExec, Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ cells]

theorem loadImage_ofSameCells {base : BitVec 64} {m n : Memory}
    (image : Discv5.LoadBE.ARM64.ImageLoaded base m)
    (cells : ∀ i < 32, n.cells (base + BitVec.ofNat 64 i) = m.cells (base + BitVec.ofNat 64 i)) :
    Discv5.LoadBE.ARM64.ImageLoaded base n := by
  intro i
  have data := image i
  let pc := base + BitVec.ofNat 64 (4 * i.val)
  have same (j : Nat) (hi : j < 4) : n.cells (pc + BitVec.ofNat 64 j) =
      m.cells (pc + BitVec.ofNat 64 j) := by
    have bound := i.isLt
    rw [show pc = _ from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (by omega)
  exact ⟨data.1, (canExec_ofSameCells pc 4 same).trans data.2.1,
    (Discv5.ENREndpoint.ARM64.read32_same pc same).trans data.2.2⟩

theorem copyImage_ofSameCells {base : BitVec 64} {m n : Memory}
    (image : Discv5.Copy.ARM64.ImageLoaded base m)
    (cells : ∀ i < 48, n.cells (base + BitVec.ofNat 64 i) = m.cells (base + BitVec.ofNat 64 i)) :
    Discv5.Copy.ARM64.ImageLoaded base n := by
  intro i
  have data := image i
  let pc := base + BitVec.ofNat 64 (4 * i.val)
  have same (j : Nat) (hi : j < 4) : n.cells (pc + BitVec.ofNat 64 j) =
      m.cells (pc + BitVec.ofNat 64 j) := by
    have bound := i.isLt
    rw [show pc = _ from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (by omega)
  exact ⟨data.1, (canExec_ofSameCells pc 4 same).trans data.2.1,
    (Discv5.ENREndpoint.ARM64.read32_same pc same).trans data.2.2⟩

end Discv5.ENRDecode.ARM64
