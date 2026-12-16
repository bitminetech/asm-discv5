import Proofs.Discv5PacketEncodeARM64Byte

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

open Discv5.Baseline

def version1 (s : State) :=
  ((s).writeReg64 (.gpr 9) 0#64).advancePC
def version2 (s : State) :=
  putByte (version1 s) (((version1 s).readReg64 (.gpr 9)).truncate 8)
def version3 (s : State) :=
  ((version2 s).writeReg64 (.gpr 9) 1#64).advancePC
def version4 (s : State) :=
  putByte (version3 s) (((version3 s).readReg64 (.gpr 9)).truncate 8)
def versionWritten (s : State) :=
  putByte (version4 s) (((version4 s).readReg64 (.gpr 24)).truncate 8)

def versionTrace (s : State) : List (State × Instr) :=
  [(s, .moveWide .W32 .MOVZ (.gpr 9) 0 0),
   (version1 s, .str .B8 (.gpr 9) (.PostIndex .x0 1)),
   (version2 s, .moveWide .W32 .MOVZ (.gpr 9) 1 0),
   (version3 s, .str .B8 (.gpr 9) (.PostIndex .x0 1)),
   (version4 s, .str .B8 (.gpr 24) (.PostIndex .x0 1))]

theorem version_path (rel : Relocations base p calls) (start : Cursor base calls 51 s)
    (fit : Region.Valid ⟨base,624⟩)
    (grant : ∀ j < 3, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 j) 1 = true)
    (apart : ∀ j < 3, ¬Region.Contains ⟨base,624⟩ (s.readReg64 .x0 + BitVec.ofNat 64 j)) :
    let t := versionWritten s
    Path base calls s (versionTrace s) t ∧ Cursor base calls 56 t ∧
    t.readReg64 .x0 = s.readReg64 .x0 + 3#64 ∧ t.sp = s.sp := by
  let u1 := version1 s
  have e0 : Path base calls s [(s,.moveWide .W32 .MOVZ (.gpr 9) 0 0)] u1 :=
    start.more rel rfl rfl (.done _)
  have c1 : Cursor base calls 52 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  let u2 := version2 s
  have a1 : u1.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 0 := by
    change s.readReg64 .x0 = _
    simp
  have w1 : u1.mem.canWrite (u1.readReg64 .x0) 1 = true := by
    rw [a1]
    exact grant 0 (by decide)
  obtain ⟨e1,c2⟩ := store_byte (j := 53) rel c1 fit (.gpr 9) rfl rfl w1
    (by rw [a1]; exact apart 0 (by decide))
  change Cursor base calls 53 u2 at c2
  let u3 := version3 s
  have e2 : Path base calls u2 [(u2,.moveWide .W32 .MOVZ (.gpr 9) 1 0)] u3 :=
    c2.more rel rfl rfl (.done _)
  have c3 : Cursor base calls 54 u3 := by
    refine ⟨c2.live,?_,c2.image⟩
    change u2.pc + 4#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]; rfl
  let u4 := version4 s
  have a3 : u3.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 1 := by
    change s.readReg64 .x0 + (1 : Addr) = _
    rfl
  have w3 : u3.mem.canWrite (u3.readReg64 .x0) 1 = true := by
    rw [a3]
    have perm (a : Addr) : u3.mem.perm a = s.mem.perm a := by
      simp only [version3,version2,version1,u3,putByte,State.advancePC,State.writeReg64,
        State.setMem,Discv5.StoreBE.ARM64.write8_perm]
    unfold Memory.canWrite
    rw [same_grant perm]
    exact grant 1 (by decide)
  obtain ⟨e3,c4⟩ := store_byte (j := 55) rel c3 fit (.gpr 9) rfl rfl w3
    (by rw [a3]; exact apart 1 (by decide))
  change Cursor base calls 55 u4 at c4
  let u5 := versionWritten s
  have a4 : u4.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 2 := by
    change s.readReg64 .x0 + (1 : Addr) + (1 : Addr) = _
    rw [BitVec.add_assoc]; rfl
  have w4 : u4.mem.canWrite (u4.readReg64 .x0) 1 = true := by
    rw [a4]
    have perm (a : Addr) : u4.mem.perm a = s.mem.perm a := by
      simp only [version4,version3,version2,version1,u4,putByte,State.advancePC,State.writeReg64,
        State.setMem,Discv5.StoreBE.ARM64.write8_perm]
    unfold Memory.canWrite
    rw [same_grant perm]
    exact grant 2 (by decide)
  obtain ⟨e4,c5⟩ := store_byte (j := 56) rel c4 fit (.gpr 24) rfl rfl w4
    (by rw [a4]; exact apart 2 (by decide))
  change Cursor base calls 56 u5 at c5
  refine ⟨e0.append (e1.append (e2.append (e3.append (e4)))),c5,?_,rfl⟩
  change s.readReg64 .x0 + (1 : Addr) + (1 : Addr) + (1 : Addr) = _
  simp only [BitVec.add_assoc]
  rfl

def authWidths1 (s : State) :=
  ((s).writeReg64 (.gpr 9) 64#64).advancePC
def authWidths2 (s : State) :=
  putByte (authWidths1 s) (((authWidths1 s).readReg64 (.gpr 9)).truncate 8)
def authWidths3 (s : State) :=
  ((authWidths2 s).writeReg64 (.gpr 9) 33#64).advancePC
def authWidthsWritten (s : State) :=
  putByte (authWidths3 s) (((authWidths3 s).readReg64 (.gpr 9)).truncate 8)

def authWidthsTrace (s : State) : List (State × Instr) :=
  [(s, .moveWide .W32 .MOVZ (.gpr 9) 64 0),
   (authWidths1 s, .str .B8 (.gpr 9) (.PostIndex .x0 1)),
   (authWidths2 s, .moveWide .W32 .MOVZ (.gpr 9) 33 0),
   (authWidths3 s, .str .B8 (.gpr 9) (.PostIndex .x0 1))]

theorem authWidths_path (rel : Relocations base p calls) (start : Cursor base calls 70 s)
    (fit : Region.Valid ⟨base,624⟩)
    (grant : ∀ j < 2, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 j) 1 = true)
    (apart : ∀ j < 2, ¬Region.Contains ⟨base,624⟩ (s.readReg64 .x0 + BitVec.ofNat 64 j)) :
    let t := authWidthsWritten s
    Path base calls s (authWidthsTrace s) t ∧ Cursor base calls 74 t ∧
    t.readReg64 .x0 = s.readReg64 .x0 + 2#64 ∧ t.sp = s.sp := by
  let u1 := authWidths1 s
  have e0 : Path base calls s [(s,.moveWide .W32 .MOVZ (.gpr 9) 64 0)] u1 :=
    start.more rel rfl rfl (.done _)
  have c1 : Cursor base calls 71 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  let u2 := authWidths2 s
  have a1 : u1.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 0 := by
    change s.readReg64 .x0 = _
    simp
  have w1 : u1.mem.canWrite (u1.readReg64 .x0) 1 = true := by
    rw [a1]
    exact grant 0 (by decide)
  obtain ⟨e1,c2⟩ := store_byte (j := 72) rel c1 fit (.gpr 9) rfl rfl w1
    (by rw [a1]; exact apart 0 (by decide))
  change Cursor base calls 72 u2 at c2
  let u3 := authWidths3 s
  have e2 : Path base calls u2 [(u2,.moveWide .W32 .MOVZ (.gpr 9) 33 0)] u3 :=
    c2.more rel rfl rfl (.done _)
  have c3 : Cursor base calls 73 u3 := by
    refine ⟨c2.live,?_,c2.image⟩
    change u2.pc + 4#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]; rfl
  let u4 := authWidthsWritten s
  have a3 : u3.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 1 := by
    change s.readReg64 .x0 + (1 : Addr) = _
    rfl
  have w3 : u3.mem.canWrite (u3.readReg64 .x0) 1 = true := by
    rw [a3]
    have perm (a : Addr) : u3.mem.perm a = s.mem.perm a := by
      simp only [authWidths3,authWidths2,authWidths1,u3,putByte,State.advancePC,State.writeReg64,
        State.setMem,Discv5.StoreBE.ARM64.write8_perm]
    unfold Memory.canWrite
    rw [same_grant perm]
    exact grant 1 (by decide)
  obtain ⟨e3,c4⟩ := store_byte (j := 74) rel c3 fit (.gpr 9) rfl rfl w3
    (by rw [a3]; exact apart 1 (by decide))
  change Cursor base calls 74 u4 at c4
  refine ⟨e0.append (e1.append (e2.append (e3))),c4,?_,rfl⟩
  change s.readReg64 .x0 + (1 : Addr) + (1 : Addr) = _
  simp only [BitVec.add_assoc]
  rfl

end Discv5.PacketEncode.ARM64
