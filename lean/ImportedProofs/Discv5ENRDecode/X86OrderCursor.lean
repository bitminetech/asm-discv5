import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86OrderDecision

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

structure KeyBytes (a : Authority) (m : Mem) (ptr : Val) (bytes : List UInt8) : Prop where
  read : ∀ i < bytes.length, DataPermitted a ⟨false, ptr + BitVec.ofNat 64 i, 1⟩
  value : ∀ i, ∀ hi : i < bytes.length, m.read (ptr + BitVec.ofNat 64 i) = bytes[i].toBitVec

structure OrderInputs (a : Authority) (s : Cpu) (left right : List UInt8) : Prop where
  first : KeyBytes a s.mem (s.regs.get .rdi) left
  second : KeyBytes a s.mem (s.regs.get .rsi) right
  prev : (s.regs.get .r8).toNat = left.length
  next : (s.regs.get .rdx).toNat = right.length

variable {left right : List UInt8} {u : Cpu}
variable {base : Val} {layout : LinkLayout} {t : Cpu} {a : Authority}

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem OrderInputs.kept (o : OrderInputs a t left right) (f : OrderFrame t u) :
    OrderInputs a u left right := by
  constructor
  · rw [f.mem, f.prior]; exact o.first
  · rw [f.mem, f.key]; exact o.second
  · rw [f.savedWidth]; exact o.prev
  · rw [f.width]; exact o.next

theorem Payload.keyBytes {m : Mem} {ptr : Val} {wire : ByteArray} {r : Record}
    (p : Payload a m ptr wire) (fit : r.offset + r.length ≤ wire.size) :
    KeyBytes a m (ptr + BitVec.ofNat 64 r.offset) (rowBytes wire r) := by
  have len : (rowBytes wire r).length = r.length := by simp [rowBytes]
  constructor
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact p.read _ (by omega)
  · intro i hi
    have bound : r.offset + i < wire.size := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, p.bytes _ bound]
    simp only [rowBytes, List.getElem_map, List.getElem_range, getElem!_pos wire.data (r.offset + i)
      (show r.offset + i < wire.data.size from bound)]
    rfl

theorem OrderInputs.step (o : OrderInputs a t left right) (live : t.ms = none)
    (pc : t.rip = base + 377#64) (i : Nat) (leftFits : i < left.length) (rightFits : i < right.length)
    (cursor : (t.regs.get .rcx).toNat = i)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a) :
    ∃ seen u, Limited 8 (family base layout) a t seen u ∧
      seen = compareEvents base (t.regs.get .rdi) (t.regs.get .rsi) i left[i].toBitVec right[i].toBitVec ∧
      OrderFrame t u ∧
      (if left[i] = right[i] then u.rip = base + 353#64 ∧ (u.regs.get .rcx).toNat = i + 1
       else u.rip = if left[i] < right[i] then base + 402#64 else base + 1158#64) := by
  have index : t.regs.get .rcx = BitVec.ofNat 64 i := by rw [← cursor]; simp
  obtain ⟨seen, u, ⟨run, bound⟩, obs, frame, result⟩ := order_compare live pc image code
    (by rw [index]; exact o.first.read _ leftFits) (by rw [index]; exact o.second.read _ rightFits)
  rw [readKey, readKey, index, o.first.value _ leftFits, o.second.value _ rightFits] at result
  rw [cursor, readKey, readKey, index, o.first.value _ leftFits, o.second.value _ rightFits] at obs
  refine ⟨seen, u, ⟨run, by count_steps⟩, obs, frame, ?_⟩
  split
  next eq =>
    rw [if_pos (congrArg UInt8.toBitVec eq)] at result
    refine ⟨result.1, ?_⟩
    have prev := o.prev
    rw [result.2, ← index, BitVec.toNat_add, cursor]
    change (i + 1) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  next ne =>
    rw [if_neg (fun eq => ne (UInt8.toBitVec_inj.mp eq))] at result
    exact result

end Discv5.ENRDecode.X86_64
