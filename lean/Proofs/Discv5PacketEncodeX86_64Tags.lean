import Proofs.Discv5PacketEncodeX86_64Byte

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Discv5.Baseline

private def tagEA (disp : Val) : Ea := {base := some .rax,disp}

def version1 (s : Cpu) (base : Val) :=
  putByte (s) (sitePC base 50) (s.regs.rax + 0#64) (0#64)
def version2 (s : Cpu) (base : Val) :=
  putByte (version1 s base) (sitePC base 51) (s.regs.rax + 1#64) (1#64)
def versionWritten (s : Cpu) (base : Val) :=
  putByte (version2 s base) (sitePC base 52) (s.regs.rax + 2#64) (s.regs.r15 &&& 255#64)

def versionTrace (s : Cpu) (base : Val) : List (Cpu × Instr) :=
  [(s, ⟨.mov .b (.mem (tagEA 0)) (.imm 0), 3⟩),
   (version1 s base, ⟨.mov .b (.mem (tagEA 1)) (.imm 1), 4⟩),
   (version2 s base, ⟨.mov .b (.mem (tagEA 2)) (.reg .r15), 4⟩)]

theorem version_path (rel : Relocations base p calls) (start : Cursor base calls 49 s)
    (fit : Region.Valid ⟨base,extent⟩)
    (apart : ∀ j < 3, ¬Region.Contains ⟨base,extent⟩ (s.regs.rax + BitVec.ofNat 64 j)) :
    let t := versionWritten s base
    Path base s (versionTrace s base) t ∧ Cursor base calls 52 t ∧
    t.regs = s.regs := by
  let u1 := version1 s base
  have next0 : s.rip + BitVec.ofNat 64 3 = sitePC base 50 := by
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have effect0 : step ⟨.mov .b (.mem (tagEA 0)) (.imm 0), 3⟩ s =
      putByte s (sitePC base 50) (s.regs.rax + 0#64)
        (0#64) := by
    have e := immediate_byte s (tagEA 0) 3 0 start.live rfl
    dsimp only at e
    rw [next0] at e
    have address : (tagEA 0).addr s (sitePC base 50) = s.regs.rax + 0#64 := by
      change (tagEA 0).addr s (sitePC base 50) = _
      simp [tagEA,Ea.addr,Ea.offset,Regs.get]
    rw [address] at e
    exact e
  obtain ⟨e0,c1⟩ := store_byte rel start fit _ _ _ rfl effect0 (apart 0 (by decide))
  change Cursor base calls 50 u1 at c1
  let u2 := version2 s base
  have next1 : u1.rip + BitVec.ofNat 64 4 = sitePC base 51 := by
    rw [c1.pc,sitePC,BitVec.add_assoc]; rfl
  have effect1 : step ⟨.mov .b (.mem (tagEA 1)) (.imm 1), 4⟩ u1 =
      putByte u1 (sitePC base 51) (s.regs.rax + 1#64)
        (1#64) := by
    have e := immediate_byte u1 (tagEA 1) 4 1 c1.live rfl
    dsimp only at e
    rw [next1] at e
    have address : (tagEA 1).addr u1 (sitePC base 51) = s.regs.rax + 1#64 := by
      change (tagEA 1).addr s (sitePC base 51) = _
      simp [tagEA,Ea.addr,Ea.offset,Regs.get]
    rw [address] at e
    exact e
  obtain ⟨e1,c2⟩ := store_byte rel c1 fit _ _ _ rfl effect1 (apart 1 (by decide))
  change Cursor base calls 51 u2 at c2
  let u3 := versionWritten s base
  have next2 : u2.rip + BitVec.ofNat 64 4 = sitePC base 52 := by
    rw [c2.pc,sitePC,BitVec.add_assoc]; rfl
  have effect2 : step ⟨.mov .b (.mem (tagEA 2)) (.reg .r15), 4⟩ u2 =
      putByte u2 (sitePC base 52) (s.regs.rax + 2#64)
        (s.regs.r15 &&& 255#64) := by
    have e := register_byte u2 (tagEA 2) 4 .r15 c2.live rfl
    dsimp only at e
    rw [next2] at e
    have address : (tagEA 2).addr u2 (sitePC base 52) = s.regs.rax + 2#64 := by
      change (tagEA 2).addr s (sitePC base 52) = _
      simp [tagEA,Ea.addr,Ea.offset,Regs.get]
    rw [address] at e
    exact e
  obtain ⟨e2,c3⟩ := store_byte rel c2 fit _ _ _ rfl effect2 (apart 2 (by decide))
  change Cursor base calls 52 u3 at c3
  exact ⟨e0.append (e1.append (e2)),c3,rfl⟩

def authWidths1 (s : Cpu) (base : Val) :=
  putByte (s) (sitePC base 72) (s.regs.rax + 0#64) (64#64)
def authWidthsWritten (s : Cpu) (base : Val) :=
  putByte (authWidths1 s base) (sitePC base 73) (s.regs.rax + 1#64) (33#64)

def authWidthsTrace (s : Cpu) (base : Val) : List (Cpu × Instr) :=
  [(s, ⟨.mov .b (.mem (tagEA 0)) (.imm 64), 3⟩),
   (authWidths1 s base, ⟨.mov .b (.mem (tagEA 1)) (.imm 33), 4⟩)]

theorem authWidths_path (rel : Relocations base p calls) (start : Cursor base calls 71 s)
    (fit : Region.Valid ⟨base,extent⟩)
    (apart : ∀ j < 2, ¬Region.Contains ⟨base,extent⟩ (s.regs.rax + BitVec.ofNat 64 j)) :
    let t := authWidthsWritten s base
    Path base s (authWidthsTrace s base) t ∧ Cursor base calls 73 t ∧
    t.regs = s.regs := by
  let u1 := authWidths1 s base
  have next0 : s.rip + BitVec.ofNat 64 3 = sitePC base 72 := by
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have effect0 : step ⟨.mov .b (.mem (tagEA 0)) (.imm 64), 3⟩ s =
      putByte s (sitePC base 72) (s.regs.rax + 0#64)
        (64#64) := by
    have e := immediate_byte s (tagEA 0) 3 64 start.live rfl
    dsimp only at e
    rw [next0] at e
    have address : (tagEA 0).addr s (sitePC base 72) = s.regs.rax + 0#64 := by
      change (tagEA 0).addr s (sitePC base 72) = _
      simp [tagEA,Ea.addr,Ea.offset,Regs.get]
    rw [address] at e
    exact e
  obtain ⟨e0,c1⟩ := store_byte rel start fit _ _ _ rfl effect0 (apart 0 (by decide))
  change Cursor base calls 72 u1 at c1
  let u2 := authWidthsWritten s base
  have next1 : u1.rip + BitVec.ofNat 64 4 = sitePC base 73 := by
    rw [c1.pc,sitePC,BitVec.add_assoc]; rfl
  have effect1 : step ⟨.mov .b (.mem (tagEA 1)) (.imm 33), 4⟩ u1 =
      putByte u1 (sitePC base 73) (s.regs.rax + 1#64)
        (33#64) := by
    have e := immediate_byte u1 (tagEA 1) 4 33 c1.live rfl
    dsimp only at e
    rw [next1] at e
    have address : (tagEA 1).addr u1 (sitePC base 73) = s.regs.rax + 1#64 := by
      change (tagEA 1).addr s (sitePC base 73) = _
      simp [tagEA,Ea.addr,Ea.offset,Regs.get]
    rw [address] at e
    exact e
  obtain ⟨e1,c2⟩ := store_byte rel c1 fit _ _ _ rfl effect1 (apart 1 (by decide))
  change Cursor base calls 73 u2 at c2
  exact ⟨e0.append (e1),c2,rfl⟩

end Discv5.PacketEncode.X86_64
