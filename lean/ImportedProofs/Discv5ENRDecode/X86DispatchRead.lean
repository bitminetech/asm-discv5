import ImportedProofs.Discv5ENRDecode.X86Names

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record)

variable {a : Authority} {wire : ByteArray} {s t : Cpu} {off : Nat} {key value : Record}

theorem Payload.grant {m : Mem} {ptr : Val} (p : Payload a m ptr wire) (i n : Nat)
    (bound : i + n ≤ wire.size) :
    DataPermitted a ⟨false, ptr + BitVec.ofNat 64 i, n⟩ := by
  rintro _ ⟨j, inside, rfl⟩
  change j < n at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact p.read (i+j) (by omega) _ ⟨0, (by decide : 0 < 1), by simp⟩

def halfLoad (t : Cpu) (dst src : GPR) (n : Nat) : Cpu :=
  {t with
    regs := t.regs.set dst (Value.writeView .d (t.regs.get dst)
      (Value.zext .w (t.mem.readSize .w (t.regs.get src))))
    rip := t.rip + BitVec.ofNat 64 n}

theorem half_step (t : Cpu) (dst src : GPR) (n : Nat) (live : t.ms = none) :
    step ⟨.movx .zero .d .w dst (.mem {base := some src}), n⟩ t = halfLoad t dst src n := by
  rw [step_movx_memsrc _ _ _ _ _ live rfl]
  simp [halfLoad, Cpu.readMem, Ea.addr, Ea.offset]

def wireHalf (wire : ByteArray) (i : Nat) : Val :=
  ((wire.data[i+1]!.toBitVec.setWidth 64) <<< 8) ||| wire.data[i]!.toBitVec.setWidth 64

theorem Payload.read_half {m : Mem} {ptr : Val} (p : Payload a m ptr wire)
    (i : Nat) (bound : i + 2 ≤ wire.size) :
    m.readSize .w (ptr + BitVec.ofNat 64 i) = wireHalf wire i := by
  have next : ptr + BitVec.ofNat 64 i + 1 = ptr + BitVec.ofNat 64 (i+1) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl
  change m.readN _ 2 = _
  rw [Mem.readN, Mem.readN, Mem.readN, next, p.bytes i (by omega), p.bytes (i+1) (by omega)]
  rw [wireHalf, getElem!_pos wire.data i (by change i < wire.size; omega),
    getElem!_pos wire.data (i+1) (by change i+1 < wire.size; omega)]
  simp
  rfl

def halfValue (v : Val) := Value.trunc .d (Value.zext .w v)

theorem half_read {ptr : Val} (p : Payload a t.mem ptr wire) (dst src : GPR) (n i : Nat)
    (atPtr : t.regs.get src = ptr + BitVec.ofNat 64 i) (bound : i + 2 ≤ wire.size) :
    (halfLoad t dst src n).regs.get dst = halfValue (wireHalf wire i) := by
  simp only [halfLoad, Regs.get_set_same, atPtr, p.read_half i bound]
  rfl

end Discv5.ENRDecode.X86_64
