import Proofs.Discv5PacketEncodeARM64Extract

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

open Discv5.Baseline

def sizeBytes1 (s : State) :=
  putByte (s) (((s).readReg64 (.gpr 10)).truncate 8)
def sizeBytesWritten (s : State) :=
  putByte (sizeBytes1 s) (((sizeBytes1 s).readReg64 (.gpr 9)).truncate 8)

def sizeBytesTrace (s : State) : List (State × Instr) :=
  [(s, .str .B8 (.gpr 10) (.PostIndex .x0 1)),
   (sizeBytes1 s, .str .B8 (.gpr 9) (.PostIndex .x0 1))]

theorem sizeBytes_path (rel : Relocations base p calls) (start : Cursor base calls 61 s)
    (fit : Region.Valid ⟨base,624⟩)
    (grant : ∀ j < 2, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 j) 1 = true)
    (apart : ∀ j < 2, ¬Region.Contains ⟨base,624⟩ (s.readReg64 .x0 + BitVec.ofNat 64 j)) :
    let t := sizeBytesWritten s
    Path base calls s (sizeBytesTrace s) t ∧ Cursor base calls 63 t ∧
    t.readReg64 .x0 = s.readReg64 .x0 + 2#64 ∧ t.sp = s.sp := by
  let u1 := sizeBytes1 s
  have a0 : s.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 0 := by
    change s.readReg64 .x0 = _
    simp
  have w0 : s.mem.canWrite (s.readReg64 .x0) 1 = true := by
    rw [a0]
    exact grant 0 (by decide)
  obtain ⟨e0,c1⟩ := store_byte (j := 62) rel start fit (.gpr 10) rfl rfl w0
    (by rw [a0]; exact apart 0 (by decide))
  change Cursor base calls 62 u1 at c1
  let u2 := sizeBytesWritten s
  have a1 : u1.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 1 := by
    change s.readReg64 .x0 + (1 : Addr) = _
    rfl
  have w1 : u1.mem.canWrite (u1.readReg64 .x0) 1 = true := by
    rw [a1]
    have perm (a : Addr) : u1.mem.perm a = s.mem.perm a := by
      simp only [sizeBytes1,u1,putByte,State.advancePC,State.writeReg64,
        State.setMem,Discv5.StoreBE.ARM64.write8_perm]
    unfold Memory.canWrite
    rw [same_grant perm]
    exact grant 1 (by decide)
  obtain ⟨e1,c2⟩ := store_byte (j := 63) rel c1 fit (.gpr 9) rfl rfl w1
    (by rw [a1]; exact apart 1 (by decide))
  change Cursor base calls 63 u2 at c2
  refine ⟨e0.append (e1),c2,?_,rfl⟩
  change s.readReg64 .x0 + (1 : Addr) + (1 : Addr) = _
  simp only [BitVec.add_assoc]
  rfl

theorem sizeBytes_effect {n : Addr} (hi : s.readReg64 (.gpr 10) = n >>> 8)
    (lo : s.readReg64 (.gpr 9) = n) :
    let t := sizeBytesWritten s
    let addr := s.readReg64 .x0
    t.mem.read8 addr = (n >>> 8).truncate 8 ∧
    t.mem.read8 (addr+1) = n.truncate 8 ∧
    (∀ a, a ≠ addr → a ≠ addr+1 → t.mem.cells a = s.mem.cells a) := by
  let u := sizeBytes1 s
  have a := store_value s ((s.readReg64 (.gpr 10)).truncate 8)
  have b := store_value u ((u.readReg64 (.gpr 9)).truncate 8)
  have low : u.readReg64 (.gpr 9) = n := lo
  have other : s.readReg64 .x0 ≠ u.readReg64 .x0 := by
    change s.readReg64 .x0 ≠ s.readReg64 .x0 + 1
    simp
  have same : (sizeBytesWritten s).mem.read8 (s.readReg64 .x0) =
      u.mem.read8 (s.readReg64 .x0) := by
    have eq : (sizeBytesWritten s).mem.cells (s.readReg64 .x0) = u.mem.cells (s.readReg64 .x0) :=
      b.2.2.1 _ other
    rw [Memory.read8,Memory.read8,eq]
  exact ⟨same.trans (a.2.1.trans (congrArg (BitVec.truncate 8) hi)),
    b.2.1.trans (congrArg (BitVec.truncate 8) low),
    fun addr left right => (b.2.2.1 addr right).trans (a.2.2.1 addr left)⟩

end Discv5.PacketEncode.ARM64
