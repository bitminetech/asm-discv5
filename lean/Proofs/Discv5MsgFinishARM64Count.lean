import Proofs.Discv5MsgFinishARM64Copy

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in wordBytes write64_bytes read_from_byte_grants slot)
open Discv5.Model.NodeCount.ARM64 (writeAt write_other write_same)
open Discv5.Copy.ARM64 (writeBytes_outside readBytes_length)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def messageLength (s : State) : Nat :=
  1 + (header (length s)).length + (length s).toNat

def outputMemory (s : State) : Memory :=
  (((initialized s).writeBytes (headerAddress s) (header (length s))).writeBytes
    (payloadStart s) (readPayload s)).write64 (destination s + 16#64) (BitVec.ofNat 64 (messageLength s))

def countTrace (s : State) : List Access :=
  [plain s.pc 28, plain s.pc 29, ⟨sitePC s.pc 30, none, some (destination s + 16#64, 8)⟩]

structure Counted (initial s : State) : Prop where
  cursor : Cursor initial 31 s
  memory : s.mem = outputMemory initial

theorem set_count {initial s : State} (entry : Entry initial) (after : AfterCopy initial s) :
    ∃ t, Replay initial.pc (returnPC initial) s (countTrace initial) t ∧ Counted initial t := by
  obtain ⟨h28, c29⟩ := after.cursor.addAt (j := 29) entry 9 21 24 (by decide) (by decide) rfl rfl
  rw [after.messageReg] at h28 c29
  let u := writeAt s 9 (typeAddress initial) (sitePC initial.pc 29)
  have at29 : Cursor initial 29 u := c29
  obtain ⟨h29, c30⟩ := at29.subRegsAt (j := 30) entry 9 0 9 (by decide) rfl rfl
  have out : u.readReg64 (.gpr 0) = payloadStart initial + BitVec.ofNat 64 (length initial).toNat :=
    (write_other s 9 0 _ _ (by decide)).trans after.dest
  have start : u.readReg64 (.gpr 9) = typeAddress initial := write_same s 9 _ _ (by decide)
  have count : u.readReg64 (.gpr 0) - u.readReg64 (.gpr 9) = BitVec.ofNat 64 (messageLength initial) := by
    rw [out, start]
    let a := typeAddress initial
    let h := (header (length initial)).length
    let n := (length initial).toNat
    change (a + BitVec.ofNat 64 1 + BitVec.ofNat 64 h + BitVec.ofNat 64 n) - a =
      BitVec.ofNat 64 (1 + h + n)
    have sum : a + BitVec.ofNat 64 1 + BitVec.ofNat 64 h + BitVec.ofNat 64 n =
        BitVec.ofNat 64 (1 + h + n) + a := by
      rw [BitVec.add_comm _ a, BitVec.ofNat_add, BitVec.ofNat_add]
      simp only [BitVec.add_assoc]
    rw [sum, BitVec.add_sub_cancel]
  rw [count] at h29 c30
  let v := writeAt u 9 (BitVec.ofNat 64 (messageLength initial)) (sitePC initial.pc 30)
  have cur : Cursor initial 30 v := c30
  have dst : v.readReg64 (.gpr 21) = destination initial := by
    unfold v u
    rw [write_other _ 9 21 _ _ (by decide), write_other _ 9 21 _ _ (by decide)]
    exact after.messageReg
  have fits : 16 + 8 ≤ (output initial).size := by
    change 24 ≤ 24 + 1 + _ + _
    omega
  obtain ⟨h30, c31⟩ := cur.storeWordAt (j := 31) entry (.gpr 9) 21 16 fits dst rfl rfl
  refine ⟨_, h28.append (h29.append h30), c31, ?_⟩
  have wrote :
      (writeWord v (destination initial + BitVec.ofNat 64 16) (v.readReg64 (.gpr 9)) (sitePC initial.pc 31)).mem =
        v.mem.write64 (destination initial + BitVec.ofNat 64 16) (v.readReg64 (.gpr 9)) := rfl
  rw [wrote, show v.readReg64 (.gpr 9) = BitVec.ofNat 64 (messageLength initial) from
    write_same u 9 _ _ (by decide)]
  have initialMem : v.mem = s.mem := rfl
  rw [initialMem, after.memory]
  rfl

private theorem stack_cell_after {s : State} (entry : Entry s) {m : Memory} (off : Nat)
    (bytes : List (BitVec 8)) (fits : off + bytes.length ≤ (output s).size)
    {a : Address} (outside : (stack s).Contains a) :
    (m.writeBytes (destination s + BitVec.ofNat 64 off) bytes).cells a = m.cells a := by
  apply writeBytes_outside
  rintro ⟨i, h, rfl⟩
  exact entry.separateStack _ (by simp) _ (output_point entry off _ i fits h) outside

private theorem stack_cell_output {s : State} (entry : Entry s) {a : Address} (inside : (stack s).Contains a) :
    (outputMemory s).cells a = (spilled s).cells a := by
  have fit : 25 + (header (length s)).length + (length s).toNat ≤ (output s).size := Nat.le_refl _
  have lo : 25 ≤ (output s).size := by omega
  have hdr : headerAddress s = destination s + BitVec.ofNat 64 25 := by
    unfold headerAddress typeAddress
    rw [BitVec.add_assoc]
    rfl
  have len : (readPayload s).length = (length s).toNat := readBytes_length _ _ _
  unfold outputMemory initialized
  simp only [write64_bytes]
  rw [payload_offset, hdr]
  rw [stack_cell_after entry 16 _ (by change 16 + 8 ≤ _; omega) inside]
  rw [stack_cell_after entry (25 + (header (length s)).length) _ (by rw [len]; exact fit) inside]
  rw [stack_cell_after entry 25 _ (by omega) inside]
  have one (m : Memory) :
      m.write8 (typeAddress s) ((kind s).truncate 8) =
        m.writeBytes (destination s + BitVec.ofNat 64 24) [((kind s).truncate 8)] := rfl
  rw [one]
  have base (m : Memory) (bytes : List (BitVec 8)) :
      m.writeBytes (destination s) bytes = m.writeBytes (destination s + BitVec.ofNat 64 0) bytes := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [base]
  rw [stack_cell_after entry 24 _ (by change 24 + 1 ≤ _; omega) inside]
  rw [stack_cell_after entry 8 _ (by change 8 + 8 ≤ _; omega) inside]
  rw [stack_cell_after entry 0 _ (by change 0 + 8 ≤ _; omega) inside]
  exact stack_cell_after entry 16 _ (by change 16 + 8 ≤ _; omega) inside

theorem stack_output_word {s : State} (entry : Entry s) (frame : MemFrame s (outputMemory s))
    {k : Nat} (fits : k < 12) :
    (outputMemory s).canRead (slot (stack s).base k) 8 = true ∧
    (outputMemory s).read64 (slot (stack s).base k) = (spilled s).read64 (slot (stack s).base k) := by
  have point (i : Nat) (hi : i < 8) : (stack s).Contains (slot (stack s).base k + BitVec.ofNat 64 i) := by
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (stack_valid entry) (by change 8 * k + i < 96; omega)
  refine ⟨frame.read _ _ ?_, ?_⟩
  · apply read_from_byte_grants
    intro i hi
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.stackRead _ (by omega)
  · exact Discv5.ENREndpoint.ARM64.read64_same _ (fun i hi => stack_cell_output entry (point i hi))

end Discv5.MsgFinish.ARM64
