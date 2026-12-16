import Models.Discv5PacketEncodeWindow
import Proofs.Discv5PacketEncodeARM64Resume

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

open Discv5.Zero.ARM64 (Within)

private theorem every_byte (m : Memory) (a : Addr) (n : Nat) (test : Option Perm → Bool)
    (each : ∀ i < n, m.allPerm test (a + BitVec.ofNat 64 i) 1 = true) :
    m.allPerm test a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first := each 0 (by omega)
    simp only [BitVec.add_zero,Memory.allPerm,Bool.and_true] at first
    rw [Memory.allPerm,first,Bool.true_and]
    apply ih
    intro i fit
    have next := each (1+i) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at next
    exact next

private theorem every_read (m : Memory) (a : Addr) (n : Nat)
    (each : ∀ i < n, m.canRead (a + BitVec.ofNat 64 i) 1 = true) :
    m.canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first : m.canRead a 1 = true := by simpa using each 0 (by omega)
    rw [Nat.add_comm n 1,Copy.ARM64.canRead_split,first,Bool.true_and]
    apply ih
    intro i fit
    have next := each (1+i) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at next
    exact next

theorem copy_entry {s : State} {input output : Region} {dst src len : Address}
    (window : CopyWindow input output dst src len)
    (live : s.status = .Running) (d : s.readReg64 .x0 = dst) (r : s.readReg64 .x1 = src)
    (n : s.readReg64 .x2 = len) (sp : s.sp.toNat % 16 = 0)
    (image : Copy.ARM64.ImageLoaded s.pc s.mem) (fit : Region.Valid ⟨s.pc,48⟩)
    (text : Region.Disjoint ⟨s.pc,48⟩ output)
    (outside : ¬Region.Contains ⟨s.pc,48⟩ (s.readReg64 .lr))
    (align : (s.readReg64 .lr).toNat % 4 = 0)
    (exec : s.mem.canExec (s.readReg64 .lr) 4 = true)
    (read : ∀ a, input.Contains a → s.mem.canRead a 1 = true)
    (write : ∀ a, output.Contains a → s.mem.canWrite a 1 = true) : Copy.ARM64.Entry s := by
  have inside {reg : Region} {a : Address} (valid : reg.Valid) (atByte : Within reg.base reg.size a) :
      reg.Contains a := by
    obtain ⟨i,hi,rfl⟩ := atByte
    exact offset_in valid hi
  have count : Copy.ARM64.size s = len.toNat := congrArg BitVec.toNat n
  refine ⟨?_,fit,?_,?_,sp,align,exec⟩
  · rw [count]
    refine ⟨⟨image,live,fun h => outside (inside fit h)⟩,count,?_,?_,?_,?_⟩
    · rw [d]
      apply every_byte
      exact fun _ h => write _ (window.write _ (offset_in window.destination h))
    · rw [r]
      apply every_read
      exact fun _ h => read _ (window.read _ (offset_in window.source h))
    · rw [d]
      exact fun a h k => window.separate text a (inside fit h) (inside window.destination k)
    · rw [r,d]
      exact fun a h k => window.apart a (inside window.source h) (inside window.destination k)
  · rw [Copy.ARM64.source,r,count]
    exact window.source
  · rw [Copy.ARM64.destination,d,count]
    exact window.destination

end Discv5.PacketEncode.ARM64
