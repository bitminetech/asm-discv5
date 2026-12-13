import ImportedProofs.Secp256k1PublicKey.RISCV64.Certification
import ImportedProofs.Secp256k1PublicKey.RISCV64.UserPublish

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (scalar DataGrants)
open Crypto.P256.ModPow.RISCV64 (allowed_after)
open Secp256k1PointDouble.RISCV64 (restore_grants)

private theorem allowed_step (op : Op) (s : CPU) (a : Access)
    (permitted : a.permitted s.mem = true) : a.permitted (op.step s).mem = true := by
  cases op with
  | core op => exact allowed_after op s a permitted
  | orImmediate => exact permitted

theorem allowed_after_run (ops : List Op) (s : CPU) (a : Access)
    (permitted : a.permitted s.mem = true) : a.permitted (executeWrapper ops s).mem = true := by
  induction ops generalizing s with
  | nil => exact permitted
  | cons op tail ih => exact ih (op.step s) (allowed_step op s a permitted)

private theorem data_append (a b : List Op) (s : CPU) :
    DataAdmitted s (a ++ b) ↔ DataAdmitted s a ∧ DataAdmitted (executeWrapper a s) b := by
  induction a generalizing s with
  | nil => simp [DataAdmitted, executeWrapper]
  | cons op tail ih =>
    change (_ ∧ DataAdmitted (op.step s) (tail ++ b)) ↔ (_ ∧ DataAdmitted (op.step s) tail) ∧ _
    rw [ih]
    exact and_assoc.symm

private theorem data_core {s : CPU} {ops : List Crypto.X25519.Invert.RISCV64.Op}
    (read : DataGrants ops s) : DataAdmitted s (ops.map Op.core) := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih => exact ⟨read.1, ih read.2⟩

private def storeByte (src : Reg) (off i : Nat) : List Op :=
  [.core (scalar (.srli 31 src (BitVec.ofNat 6 (56 - i * 8))) 4),
   .core (scalar (.store .byte 31 18 (BitVec.ofNat 64 (off + i))) 4)]

set_option linter.unusedSimpArgs false in
private theorem storeByte_control (src : Reg) (off i : Nat) (s : CPU) :
    (executeWrapper (storeByte src off i) s).reg 18 = s.reg 18 ∧
    (executeWrapper (storeByte src off i) s).reg 2 = s.reg 2 := by
  simp (config := {decide := true}) [storeByte, executeWrapper, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    CPU.advance, CPU.put, CPU.write, CPU.reg]

set_option linter.unusedSimpArgs false in
private theorem storeByte_data (src : Reg) (off i : Nat) (s : CPU)
    (write : (Access.write (s.reg 18 + BitVec.ofNat 64 (off + i)) .byte).permitted s.mem = true) :
    DataAdmitted s (storeByte src off i) := by
  simp (config := {decide := true}) [storeByte, DataAdmitted, Op.step, Op.accesses, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, CPU.advance, CPU.put,
    Crypto.RISCV64.reg_put, CPU.reg, Vector.getElem_set]
  simpa only [CPU.reg] using write

theorem storeBE_data (src : Reg) (off : Nat) (s : CPU)
    (write : ∀ i < 8, (Access.write (s.reg 18 + BitVec.ofNat 64 (off + i)) .byte).permitted s.mem = true) :
    DataAdmitted s (storeBE src off) := by
  have go (indices : List Nat) (t : CPU) (inside : ∀ i ∈ indices, i < 8)
      (write : ∀ i < 8, (Access.write (t.reg 18 + BitVec.ofNat 64 (off + i)) .byte).permitted t.mem = true) :
      DataAdmitted t (indices.flatMap (storeByte src off)) := by
    induction indices generalizing t with
    | nil => trivial
    | cons i rest ih =>
      rw [List.flatMap_cons, data_append]
      refine ⟨storeByte_data src off i t (write i (inside i List.mem_cons_self)), ?_⟩
      apply ih _ (fun j member => inside j (List.mem_cons_of_mem _ member))
      intro j fit
      rw [(storeByte_control src off i t).1]
      exact allowed_after_run _ t _ (write j fit)
  exact go _ s (fun i h => List.mem_range.mp h) write

theorem restore_data (s : CPU)
    (read : ∀ i < 13, (Access.read (s.reg 2 + BitVec.ofNat 64 (288 + 8 * i)) .double).permitted s.mem = true) :
    DataAdmitted s (closeFrame.map Op.core) :=
  data_core (restore_grants s read)

set_option maxRecDepth 30000 in
theorem close_certified {base : Addr} {s : CPU} (text : TextAdmission base s)
    (pc : s.pc = base + 0x338#64)
    (read : ∀ i < 13, (Access.read (s.reg 2 + BitVec.ofNat 64 (288 + 8 * i)) .double).permitted s.mem = true) :
    WrapperCertified base s (closeFrame.map Op.core) := by
  apply linear_fragment_certified (off := 0x338) text pc
  · decide +kernel
  · decide +kernel
  · exact restore_data s read

structure PublicationAccess (s : CPU) : Prop where
  parity : (Access.read (s.reg 2 + 256#64) .double).permitted s.mem = true
  coordinate : ∀ i < 4, (Access.read (s.reg 2 + (224#64 + BitVec.ofNat 64 (8 * i))) .double).permitted s.mem = true
  output : ∀ i < 33, (Access.write (s.reg 18 + BitVec.ofNat 64 i) .byte).permitted s.mem = true
  restore : ∀ i < 13, (Access.read (s.reg 2 + BitVec.ofNat 64 (288 + 8 * i)) .double).permitted s.mem = true

set_option linter.unusedSimpArgs false in
private theorem tag_data {s : CPU} (h : PublicationAccess s) : DataAdmitted s writeTag := by
  have parity := h.parity
  have output := h.output 0 (by decide)
  simp (config := {decide := true}) [writeTag, DataAdmitted, Op.step, Op.accesses, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg,
    Vector.getElem_set, Vector.set_set, BitVec.add_zero]
  exact ⟨parity, by simpa using output⟩

set_option linter.unusedSimpArgs false in
private theorem coordinate_data {s : CPU}
    (read : ∀ i < 4, (Access.read (s.reg 2 + (224#64 + BitVec.ofNat 64 (8 * i))) .double).permitted s.mem = true) :
    DataAdmitted s readCoordinate := by
  have w0 := read 0 (by decide)
  have w1 := read 1 (by decide)
  have w2 := read 2 (by decide)
  have w3 := read 3 (by decide)
  simp (config := {decide := true}) [readCoordinate, DataAdmitted, Op.step, Op.accesses, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg, Vector.getElem_set]
  exact ⟨w0,w1,w2,w3⟩

set_option linter.unusedSimpArgs false in
private theorem tag_ptrs (s : CPU) :
    (executeWrapper writeTag s).reg 2 = s.reg 2 ∧ (executeWrapper writeTag s).reg 18 = s.reg 18 := by
  rw [tag_effect]
  simp (config := {decide := true}) [tag, CPU.advance, CPU.put, CPU.reg, Vector.getElem_set]

set_option linter.unusedSimpArgs false in
private theorem coordinate_ptr (s : CPU) : (executeWrapper readCoordinate s).reg 18 = s.reg 18 := by
  rw [coordinate_effect]
  simp (config := {decide := true}) [loadedCoordinate, CPU.advance, CPU.put, CPU.reg, Vector.getElem_set]

theorem storeBE_ptr (src : Reg) (off : Nat) (s : CPU) :
    (executeWrapper (storeBE src off) s).reg 18 = s.reg 18 := by
  have go (indices : List Nat) (t : CPU) :
      (executeWrapper (indices.flatMap (storeByte src off)) t).reg 18 = t.reg 18 := by
    induction indices generalizing t with
    | nil => rfl
    | cons i rest ih =>
      rw [List.flatMap_cons, executeWrapper_append, ih]
      exact (storeByte_control src off i t).1
  exact go _ s

private theorem output_after (a : List Op) (s : CPU)
    (equal : (executeWrapper a s).reg 18 = s.reg 18)
    (output : ∀ i < 33, (Access.write (s.reg 18 + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    ∀ i < 33, (Access.write ((executeWrapper a s).reg 18 + BitVec.ofNat 64 i) .byte).permitted
      (executeWrapper a s).mem = true := by
  intro i fit
  rw [equal]
  exact allowed_after_run a s _ (output i fit)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem PublicationAccess.data {s : CPU} (h : PublicationAccess s) : DataAdmitted s publish := by
  let t0 := executeWrapper writeTag s
  let t1 := executeWrapper readCoordinate t0
  let t2 := executeWrapper (storeBE 17 1) t1
  let t3 := executeWrapper (storeBE 16 9) t2
  let t4 := executeWrapper (storeBE 15 17) t3
  have d1 : DataAdmitted t0 readCoordinate := by
    apply coordinate_data
    intro i fit
    rw [show t0.reg 2 = s.reg 2 from (tag_ptrs s).1]
    exact allowed_after_run writeTag s _ (h.coordinate i fit)
  have output0 := output_after writeTag s (tag_ptrs s).2 h.output
  have output1 := output_after readCoordinate t0 (coordinate_ptr t0) output0
  have output2 := output_after (storeBE 17 1) t1 (storeBE_ptr 17 1 t1) output1
  have output3 := output_after (storeBE 16 9) t2 (storeBE_ptr 16 9 t2) output2
  have output4 := output_after (storeBE 15 17) t3 (storeBE_ptr 15 17 t3) output3
  unfold publish
  simp only [List.append_assoc, data_append]
  exact ⟨tag_data h, d1, storeBE_data 17 1 t1 (fun i fit => output1 (1 + i) (by omega)),
    storeBE_data 16 9 t2 (fun i fit => output2 (9 + i) (by omega)),
    storeBE_data 15 17 t3 (fun i fit => output3 (17 + i) (by omega)),
    storeBE_data 14 25 t4 (fun i fit => output4 (25 + i) (by omega)), by trivial⟩

set_option maxRecDepth 30000 in
theorem PublicationAccess.certified {base : Addr} {s : CPU} (h : PublicationAccess s)
    (text : TextAdmission base s) (pc : s.pc = base + 0x220#64) :
    WrapperCertified base s successExitOps := by
  have publishReady : WrapperCertified base s publish := by
    apply linear_fragment_certified (off := 0x220) text pc
    · decide +kernel
    · decide +kernel
    · exact h.data
  apply publishReady.append
  apply close_certified (text.after publishReady)
  · rw [show executeWrapper publish s = published s from rfl, (publish_effect s).pc, pc, BitVec.add_assoc]
    rfl
  · intro i fit
    rw [show executeWrapper publish s = published s from rfl, (publish_effect s).stack]
    exact allowed_after_run publish s _ (h.restore i fit)

private def byteStoreGroups (out : Addr) (off : Nat) (indices : List Nat) : List (List Access) :=
  indices.flatMap fun i => [[], [Access.write (out + BitVec.ofNat 64 (off + i)) .byte]]

set_option linter.unusedSimpArgs false in
private theorem storeByte_trace (s : CPU) (src : Reg) (off i : Nat) :
    dataTrace (storeByte src off i) s = [[], [.write (s.reg 18 + BitVec.ofNat 64 (off + i)) .byte]] := by
  simp (config := {decide := true}) [storeByte, dataTrace, Op.step, Op.accesses, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg,
    Vector.getElem_set]

private theorem storeBE_trace (s : CPU) (src : Reg) (off : Nat) :
    dataTrace (storeBE src off) s = byteStoreGroups (s.reg 18) off (List.range 8) := by
  have go (idx : List Nat) (t : CPU) :
      dataTrace (idx.flatMap (storeByte src off)) t = byteStoreGroups (t.reg 18) off idx := by
    induction idx generalizing t with
    | nil => rfl
    | cons i tail ih =>
      rw [List.flatMap_cons, dataTrace_append, storeByte_trace, ih, (storeByte_control _ _ _ _).1]
      rfl
  exact go _ s

set_option linter.unusedSimpArgs false in
private theorem tag_trace (s : CPU) : dataTrace writeTag s =
    [[.read (s.reg 2 + 256#64) .double], [], [], [.write (s.reg 18) .byte]] := by
  simp (config := {decide := true}) [writeTag, dataTrace, Op.step, Op.accesses, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg,
    Vector.getElem_set, Vector.set_set]

set_option linter.unusedSimpArgs false in
private theorem publish_coordinate_trace (s : CPU) : dataTrace readCoordinate s =
    [[.read (s.reg 2 + 224#64) .double], [.read (s.reg 2 + 232#64) .double],
      [.read (s.reg 2 + 240#64) .double], [.read (s.reg 2 + 248#64) .double]] := by
  simp (config := {decide := true}) [readCoordinate, dataTrace, Op.step, Op.accesses, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg,
    Vector.getElem_set]

def publishGroups (sp dst : Addr) : List (List Access) :=
  [[.read (sp + 256#64) .double], [], [], [.write dst .byte]] ++
  [[.read (sp + 224#64) .double], [.read (sp + 232#64) .double],
   [.read (sp + 240#64) .double], [.read (sp + 248#64) .double]] ++
  byteStoreGroups dst 1 (List.range 8) ++ byteStoreGroups dst 9 (List.range 8) ++
  byteStoreGroups dst 17 (List.range 8) ++ byteStoreGroups dst 25 (List.range 8) ++ [[]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem publish_trace (s : CPU) : dataTrace publish s = publishGroups (s.reg 2) (s.reg 18) := by
  unfold publish
  simp only [dataTrace_append, executeWrapper_append, tag_trace, publish_coordinate_trace, storeBE_trace,
    (tag_ptrs _).1, (tag_ptrs _).2, coordinate_ptr, storeBE_ptr]
  rfl

end Discv5.Imported.Secp256k1PublicKey.RISCV64
