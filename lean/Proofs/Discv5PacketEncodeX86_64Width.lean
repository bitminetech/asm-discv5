import Proofs.Discv5PacketEncodeX86_64Extract

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Discv5.Baseline

private def sizeEA (disp : Val) : Ea := {base := some .rdi,disp}

def sizeBytes1 (s : Cpu) (base : Val) :=
  putByte (s) (sitePC base 62) (s.regs.rdi + 0#64) (s.regs.rax &&& 255#64)
def sizeBytesWritten (s : Cpu) (base : Val) :=
  putByte (sizeBytes1 s base) (sitePC base 63) (s.regs.rdi + 1#64) (s.regs.rcx &&& 255#64)

def sizeBytesTrace (s : Cpu) (base : Val) : List (Cpu × Instr) :=
  [(s, ⟨.mov .b (.mem (sizeEA 0)) (.reg .rax), 2⟩),
   (sizeBytes1 s base, ⟨.mov .b (.mem (sizeEA 1)) (.reg .rcx), 3⟩)]

theorem sizeBytes_path (rel : Relocations base p calls) (start : Cursor base calls 61 s)
    (fit : Region.Valid ⟨base,extent⟩)
    (apart : ∀ j < 2, ¬Region.Contains ⟨base,extent⟩ (s.regs.rdi + BitVec.ofNat 64 j)) :
    let t := sizeBytesWritten s base
    Path base s (sizeBytesTrace s base) t ∧ Cursor base calls 63 t ∧
    t.regs = s.regs := by
  let u1 := sizeBytes1 s base
  have next0 : s.rip + BitVec.ofNat 64 2 = sitePC base 62 := by
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have effect0 : step ⟨.mov .b (.mem (sizeEA 0)) (.reg .rax), 2⟩ s =
      putByte s (sitePC base 62) (s.regs.rdi + 0#64)
        (s.regs.rax &&& 255#64) := by
    have e := register_byte s (sizeEA 0) 2 .rax start.live rfl
    dsimp only at e
    rw [next0] at e
    have address : (sizeEA 0).addr s (sitePC base 62) = s.regs.rdi + 0#64 := by
      change (sizeEA 0).addr s (sitePC base 62) = _
      simp [sizeEA,Ea.addr,Ea.offset,Regs.get]
    rw [address] at e
    exact e
  obtain ⟨e0,c1⟩ := store_byte rel start fit _ _ _ rfl effect0 (apart 0 (by decide))
  change Cursor base calls 62 u1 at c1
  let u2 := sizeBytesWritten s base
  have next1 : u1.rip + BitVec.ofNat 64 3 = sitePC base 63 := by
    rw [c1.pc,sitePC,BitVec.add_assoc]; rfl
  have effect1 : step ⟨.mov .b (.mem (sizeEA 1)) (.reg .rcx), 3⟩ u1 =
      putByte u1 (sitePC base 63) (s.regs.rdi + 1#64)
        (s.regs.rcx &&& 255#64) := by
    have e := register_byte u1 (sizeEA 1) 3 .rcx c1.live rfl
    dsimp only at e
    rw [next1] at e
    have address : (sizeEA 1).addr u1 (sitePC base 63) = s.regs.rdi + 1#64 := by
      change (sizeEA 1).addr s (sitePC base 63) = _
      simp [sizeEA,Ea.addr,Ea.offset,Regs.get]
    rw [address] at e
    exact e
  obtain ⟨e1,c2⟩ := store_byte rel c1 fit _ _ _ rfl effect1 (apart 1 (by decide))
  change Cursor base calls 63 u2 at c2
  exact ⟨e0.append (e1),c2,rfl⟩

theorem sizeBytes_effect {n : Val} (base : Val)
    (hi : s.regs.rax.truncate 8 = (n >>> 8).truncate 8)
    (lo : s.regs.rcx = n) :
    let t := sizeBytesWritten s base
    let addr := s.regs.rdi
    t.mem.read addr = (n >>> 8).truncate 8 ∧
    t.mem.read (addr+1#64) = n.truncate 8 ∧
    (∀ a, a ≠ addr → a ≠ addr+1#64 → t.mem.read a = s.mem.read a) := by
  have mask (x : Val) : (x &&& 255#64).truncate 8 = x.truncate 8 := by
    change (x &&& 255#64).setWidth 8 = x.setWidth 8
    rw [BitVec.setWidth_and,show (255#64).setWidth 8 = BitVec.allOnes 8 by rfl,BitVec.and_allOnes]
  let u := sizeBytes1 s base
  have first := store_value s (sitePC base 62) (s.regs.rdi + 0#64) (s.regs.rax &&& 255#64)
  have last := store_value u (sitePC base 63) (s.regs.rdi + 1#64) (s.regs.rcx &&& 255#64)
  have zero : s.regs.rdi + 0#64 = s.regs.rdi := by simp
  have other : s.regs.rdi ≠ s.regs.rdi + 1#64 := by simp
  have high : u.mem.read s.regs.rdi = (s.regs.rax &&& 255#64).truncate 8 := by
    have h : u.mem.read (s.regs.rdi + 0#64) = (s.regs.rax &&& 255#64).truncate 8 := first.1
    rwa [zero] at h
  exact ⟨(last.2 _ other).trans (high.trans ((mask _).trans hi)),
    last.1.trans ((mask _).trans (congrArg (BitVec.truncate 8) lo)),
    fun a left right => (last.2 a right).trans (first.2 a (by rw [zero]; exact left))⟩

end Discv5.PacketEncode.X86_64
