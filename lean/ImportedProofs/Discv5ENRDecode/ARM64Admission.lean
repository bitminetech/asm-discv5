import ImportedProofs.Discv5ENRDecode.ARM64Gate
import ImportedProofs.Discv5ENRDecode.ARM64ZeroCall
import Proofs.Discv5BucketARM64Memory

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.Zero.ARM64 (fill Within Cursor ImageLoaded Away fill_outside)
open Discv5.Bucket.ARM64 (read64_bytes write_bytes_preserves_read)
open Discv5.Copy.ARM64 (writeBytes_outside readBytes_outside)
open Crypto.ARM64.Imported (codeLoaded_iff)

set_option maxRecDepth 8192

theorem fillCode {m : Memory} {program : Program} {dst : BitVec 64}
    (loaded : program.CodeLoaded m)
    (apart : ∀ i < program.code.length, ¬ Within dst 3208 (program.base + BitVec.ofNat 64 i)) :
    program.CodeLoaded (fill m dst 3208) := by
  obtain ⟨align, valid, instructionBytes⟩ := codeLoaded_iff.mp loaded
  refine codeLoaded_iff.mpr ⟨align, valid, ?_⟩
  intro i hi
  have keep := fill_outside m dst (program.base + BitVec.ofNat 64 i) (apart i hi)
  simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, keep] using instructionBytes i hi

theorem fillReadWord {m : Memory} {dst ptr : BitVec 64}
    (apart : ∀ i < 8, ¬ Within dst 3208 (ptr + BitVec.ofNat 64 i)) :
    (fill m dst 3208).read64 ptr = m.read64 ptr := by
  rw [read64_bytes, read64_bytes m]
  congr 1
  apply readBytes_outside
  rintro _ ⟨i, hi, rfl⟩
  exact apart i hi

/-- Once stack saves are in place and capacity suffices, ENR clears the
entire result and branches on the unchanged ByteList count. -/
theorem admitRecord {base : BitVec 64} {target : Callee → BitVec 64} {s : State} {imm : BitVec 26}
    (pc : s.pc = base + 0x1c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (scratch : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (enough : 10240 ≤ (s.mem.read64 (s.readReg64 .x1)).toNat)
    (count : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true)
    (outWrite : s.mem.canWrite (s.readReg64 .x2) 3208 = true)
    (zeroImage : ImageLoaded (target .zero) s.mem)
    (zeroReturn : ZeroLink base target)
    (validOut : (s.readReg64 .x2).toNat + 3208 ≤ 2 ^ 64)
    (stackAligned : s.sp.toNat % 16 = 0)
    (zeroApart : Away (target .zero) (s.readReg64 .x2) 3208)
    (imageApart : ∀ i < (program base target).code.length,
      ¬ Within (s.readReg64 .x2) 3208 (base + BitVec.ofNat 64 i))
    (countApart : ∀ i < 8, ¬ Within (s.readReg64 .x2) 3208
      (s.readReg64 .x0 + 16 + BitVec.ofNat 64 i))
    (disp : target .zero - (base + 0x44) = imm.signExtend 64 <<< 2) :
    let n := (s.mem.read64 (s.readReg64 .x0 + 16)).toNat
    ∃ t, Steps (program base target) s t ∧
      t.mem = fill s.mem (s.readReg64 .x2) 3208 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = 4 ∧ t.readReg64 .x19 = s.readReg64 .x0 ∧
      t.readReg64 .x20 = s.readReg64 .x1 ∧ t.readReg64 .x21 = s.readReg64 .x2 ∧
      t.pc = base + (if n = 0 ∨ 300 < n then 0x494 else 0x5c) := by
  obtain ⟨a, sa, amem, asp, arun, apc, arg0, arg1, arg2⟩ := saveArguments pc live loaded
  obtain ⟨b, ab, bmem, bsp, brun, _, b19, b20, b21, bpc⟩ :=
    scratchGate apc arun (amem.symm ▸ loaded) (by rwa [amem, arg1])
  have mb := bmem.trans amem
  rw [amem, arg1, if_neg (Nat.not_lt.mpr enough)] at bpc
  obtain ⟨c, bc, cmem, csp, crun, cpc, lr, argOut, width, c19, c20, c21⟩ :=
    enterZero bpc brun (mb.symm ▸ loaded) disp
  have mc := cmem.trans mb
  have destination := argOut.trans (b21.trans arg2)
  have cursor : Cursor (target .zero) (base + 0x48) c 3208 := by
    refine ⟨⟨mc.symm ▸ zeroImage, crun, zeroReturn.outside⟩, by rw [width]; decide, ?_, ?_⟩
    · rwa [mc, destination]
    · rwa [destination]
  obtain ⟨d, cd, dpc, drun, dsp, d19, d20, d21, dmem⟩ := zeroRunsInCaller cpc lr cursor
    zeroReturn (mc.symm ▸ loaded) (by rwa [destination]) (by rwa [csp, bsp, asp])
  have memory : d.mem = fill s.mem (s.readReg64 .x2) 3208 := by rw [dmem, mc, destination]
  have encoded := d19.trans (c19.trans (b19.trans arg0))
  have read : d.mem.canRead (d.readReg64 .x19 + 16) 8 = true := by
    rw [memory, encoded]
    exact write_bytes_preserves_read _ _ _ _ _ count
  obtain ⟨t, dt, tmem, tsp, trun, status, t19, t20, t21, tpc⟩ :=
    recordLengthGate dpc drun (memory.symm ▸ fillCode loaded imageApart) read
  have countSame := fillReadWord (m := s.mem) countApart
  rw [memory, encoded, countSame] at tpc
  exact ⟨t, appendSteps (appendSteps (appendSteps (appendSteps sa ab) bc) cd) dt,
    tmem.trans memory, tsp.trans (dsp.trans (csp.trans (bsp.trans asp))), trun, status,
    t19.trans encoded, t20.trans (d20.trans (c20.trans (b20.trans arg1))),
    t21.trans (d21.trans (c21.trans (b21.trans arg2))), tpc⟩

end Discv5.ENRDecode.ARM64
