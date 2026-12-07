import Proofs.Discv5MsgFinishRISCV64Copy
import Proofs.Discv5MsgFinishRISCV64Return

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement patchWord word_regs)

set_option maxRecDepth 14000

def messageLength (s : Machine) : Nat := 1 + (header (length s)).length + (length s).toNat

def outputMemory (p : Placement) (s : Machine) : Machine :=
  patchWord (afterCopyMemory p s) (p.physical (destination s + 16#64)) (BitVec.ofNat 64 (messageLength s))

def countTrace (base : Address) (s : Machine) : List Access :=
  [event base 39, event base 40, event base 41 (destination s + 16#64)]

theorem message_count (s : Machine) :
    payloadAddress s + length s - typeAddress s = BitVec.ofNat 64 (messageLength s) := by
  let start := typeAddress s
  let n := (length s).toNat
  let h := (header (length s)).length
  have next : headerAddress s = start + 1#64 := by
    unfold start typeAddress headerAddress
    rw [BitVec.add_assoc]
    rfl
  rw [payloadAddress, next]
  change (start + BitVec.ofNat 64 1 + BitVec.ofNat 64 h + length s) - start = BitVec.ofNat 64 (1 + h + n)
  have moved : start + BitVec.ofNat 64 1 + BitVec.ofNat 64 h + length s =
      BitVec.ofNat 64 (1 + h + n) + start := by
    have len : BitVec.ofNat 64 n = length s := BitVec.ofNat_toNat 64 (length s)
    calc
      _ = ((BitVec.ofNat 64 1 + BitVec.ofNat 64 h) + BitVec.ofNat 64 n) + start := by
        rw [len, BitVec.add_assoc start, BitVec.add_assoc start, BitVec.add_comm start]
      _ = _ := by rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  rw [moved, BitVec.add_sub_cancel]

theorem set_count {p : Placement} {s u : Machine} {base : Address} (entry : Entry p s base)
    (before : CopyDone p s u base) :
    ∃ t, BodyReplay base (link s) u (countTrace base s) t ∧ Cursor p s base 42 t ∧
      t.mem = (outputMemory p s).mem := by
  have msg : Gpr.read (prepared base 39 u) .x19 = some (destination s) :=
    (read_put_other _ _ _ _ (by decide)).trans before.messageReg
  obtain ⟨h39, c40⟩ := before.cursor.addAt (j := 40) entry .x5 .x19 (destination s) 24 msg rfl rfl
  let t40 := writeAdvance base 39 u .x5 (typeAddress s) (sitePC base 40)
  have c40' : Cursor p s base 40 t40 := c40
  have dst40 : Gpr.read (prepared base 40 t40) .x10 = some (payloadAddress s + length s) := by
    simp (config := {decide := true}) only [t40, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, before.dst]
  have type40 : Gpr.read (prepared base 40 t40) .x5 = some (typeAddress s) := by
    simp (config := {decide := true}) only [t40, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  obtain ⟨h40, c41⟩ := c40'.subAt (j := 41) entry .x5 .x10 .x5
    (payloadAddress s + length s) (typeAddress s) dst40 type40 rfl rfl
  let value := payloadAddress s + length s - typeAddress s
  let t41 := writeAdvance base 40 t40 .x5 value (sitePC base 41)
  have c41' : Cursor p s base 41 t41 := c41
  have number : Gpr.read (prepared base 41 t41) .x5 = some value := by
    simp (config := {decide := true}) only [t41, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  have dest : t41.regs.get? .x19 = some (destination s) := by
    simp (config := {decide := true}) only [t41, t40, prepared, writeAdvance, Gpr.write, read_put_other, before.messageReg]
  have room : 25 ≤ (output s).size := by change 25 ≤ 24 + 1 + _ + _; omega
  obtain ⟨h41, c42⟩ := c41'.storeWord (j := 42) entry .x5 value (destination s + 16#64)
    (destination s) 16 number dest rfl (output_span entry 16 8 (by omega))
      (output_aligned entry 16 (by omega) (by decide)) rfl rfl
  refine ⟨_, h39.append (h40.append h41), c42, ?_⟩
  change (patchWord (prepared base 41 t41) _ value).mem = _
  unfold outputMemory
  rw [show value = BitVec.ofNat 64 (messageLength s) from message_count s]
  exact output_word_memory _ _ before.contents

end Discv5.MsgFinish.RISCV64
