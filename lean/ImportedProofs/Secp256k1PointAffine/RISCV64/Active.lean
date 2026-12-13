import ImportedProofs.Secp256k1PointAffine.RISCV64.ProductCore

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Loaded Replay Images)
open Crypto.Baseline (Region)
open Crypto.P256.ModPow.RISCV64 (Readable Writable allowed_after)
open Crypto.Poly1305.RISCV64 (CodeGrants)

theorem Readable.replay {Label : Type} {images : Images Label} {s t : CPU} {events : List (List Access)}
    {r : Region} (data : Readable s.mem r) (path : Replay images s events t) : Readable t.mem r := by
  refine ⟨data.extent, data.aligned, ?_⟩
  intro p h
  have allowed : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using data.bytes p h
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using path.keeps_access _ allowed

theorem Writable.replay {Label : Type} {images : Images Label} {s t : CPU} {events : List (List Access)}
    {r : Region} (data : Writable s.mem r) (path : Replay images s events t) : Writable t.mem r := by
  refine ⟨data.extent, data.aligned, ?_⟩
  intro p h
  have allowed : (Access.write p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using data.bytes p h
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using path.keeps_access _ allowed

structure NativeMemory (s t : CPU) : Prop where
  image : Loaded (familyAt s.pc) t.mem
  wrapperExec : CodeGrants instructions s.pc t
  multiplyExec : t.mem.canExec (mulBase s.pc) (Crypto.P256.ModMul.RISCV64.codeRegion (mulBase s.pc)).bytes = true
  stackRead : Readable t.mem (callStack s)
  stackWrite : Writable t.mem (callStack s)
  outputRead : Readable t.mem (callOutput s)
  outputWrite : Writable t.mem (callOutput s)
  inputRead : Readable t.mem (callInput s)
  fieldRead : Readable t.mem (fieldRecord s)

theorem mul_even {s : CPU} (c : WrapperEntry s) : (mulBase s.pc).toNat % 2 = 0 := by
  have even := c.codeAligned
  change (s.pc + 368#64).toNat % 2 = 0
  rw [BitVec.toNat_add]
  change (s.pc.toNat + 368) % 2 ^ 64 % 2 = 0
  omega

theorem NativeMemory.initial {s : CPU} (c : WrapperEntry s) : NativeMemory s s := by
  refine ⟨c.image, c.exec, ?_, c.stackRead, c.stackWrite, c.outputRead, c.outputWrite, c.input, c.field⟩
  have exec := c.codeExecutable .multiply
  change s.mem.canExec ((familyAt s.pc).address .multiply) _ = true at exec
  rw [multiply_address] at exec
  exact exec

theorem NativeMemory.after {s t u : CPU} {events : List (List Access)} (c : WrapperEntry s)
    (rights : NativeMemory s t) (path : Replay (familyAt s.pc) t events u) : NativeMemory s u := by
  have wrapperGrant : CodeGrants ((familyAt s.pc).bytes .wrapper) ((familyAt s.pc).address .wrapper) t := rights.wrapperExec
  refine ⟨path.keeps_code rights.image, path.keeps_exec wrapperGrant, ?_,
    Readable.replay rights.stackRead path, Writable.replay rights.stackWrite path,
    Readable.replay rights.outputRead path, Writable.replay rights.outputWrite path,
    Readable.replay rights.inputRead path, Readable.replay rights.fieldRead path⟩
  let bytes := (Crypto.P256.ModMul.RISCV64.codeRegion (mulBase s.pc)).bytes
  have granted : (Access.fetch (mulBase s.pc) bytes).permitted t.mem = true := by
    exact Bool.and_eq_true_iff.mpr ⟨by simp [mul_even c], rights.multiplyExec⟩
  exact (Bool.and_eq_true_iff.mp (path.keeps_access _ granted)).2

structure Pointers (s t : CPU) : Prop where
  sp : t.reg 2 = s.reg 2 - 176#64
  xy : t.reg 9 = s.reg 10
  point : t.reg 18 = s.reg 11
  table : t.reg 27 = (fieldRecord s).base

theorem PowerReturned.pointers {s t : CPU} (info : PowerReturned s t) : Pointers s t :=
  ⟨info.sp, info.xy, info.point, info.table⟩

end Discv5.Imported.Secp256k1PointAffine.RISCV64
