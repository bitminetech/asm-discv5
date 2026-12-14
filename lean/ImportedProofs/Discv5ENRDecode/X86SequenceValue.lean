import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86Leading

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

open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape)

structure Payload (a : Authority) (m : Mem) (ptr : Val) (wire : ByteArray) : Prop where
  bytes : ∀ i, ∀ h : i < wire.size, m.read (ptr + BitVec.ofNat 64 i) = wire[i].toBitVec
  read : ∀ i < wire.size, DataPermitted a ⟨false, ptr + BitVec.ofNat 64 i, 1⟩

variable {a : Authority} {base : Val} {layout : LinkLayout} {s t : Cpu} {rows : Array Record}
  {wire : ByteArray}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

def sequenceValueEvents (base ptr : Val) (s : Cpu) (row : Record) :=
  let first := blockEvents base .at216 {rcx := rowPtr s 2}
  if 8 < row.length then first else first ++
    leadingEvents base (ptr + BitVec.ofNat 64 row.offset) (BitVec.ofNat 64 row.length)

theorem sequence_value (pc : t.rip = base + 216#64) (r : AtRoot s t rows)
    (cursor : t.regs.get .rcx = rowPtr s 2) (g : TableRights s a)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a)
    (wf : WellFormed rows wire) (limit : wire.size ≤ 300)
    (header : 2 < rows.size ∧ (recordAt rows 2).kind = .bytes)
    (payload : Payload a t.mem (t.regs.get .r13) wire) :
    ∃ trace u, Limited 48 (family base layout) a t trace u ∧
      trace = sequenceValueEvents base (t.regs.get .r13) s (recordAt rows 2) ∧ AtRoot s u rows ∧
      u.regs.get .r13 = t.regs.get .r13 ∧ u.mem = t.mem ∧
      ((sequenceShape wire rows ∧ u.rip = base + 251#64 ∧
        u.regs.get .rdi = t.regs.get .r13 + BitVec.ofNat 64 (recordAt rows 2).offset ∧
        u.regs.get .rsi = BitVec.ofNat 64 (recordAt rows 2).length) ∨
       (¬sequenceShape wire rows ∧ u.rip = base + 1158#64)) := by
  have target : canonical (base + 1158#64) = true := (code.code 1158 (by rw [size_eq]; decide)).1
  have fields := (wf.record 2 header.1).2.2
  rw [header.2] at fields
  have fit : (recordAt rows 2).offset + (recordAt rows 2).length ≤ wire.size := fields.2
  have bound : (recordAt rows 2).length ≤ 300 := by omega
  obtain ⟨steps, ready, start, count, dest⟩ := width_checked r g pc target cursor header.1 bound
  have first := Run.replay (b := .at216) steps pc image code
  have firstEq : parentTrace Block.at216.ops t = blockEvents base .at216 {rcx := rowPtr s 2} :=
    trace216 r.regs.live rfl pc cursor
  by_cases big : 8 < (recordAt rows 2).length
  · exact ⟨_, _, ⟨first, by count_steps⟩,
    by simp only [sequenceValueEvents, if_pos big, firstEq], ready, rfl, rfl, .inr ⟨fun ok => Nat.not_le.mpr big ok.2.1,
      dest.trans (if_pos big)⟩⟩
  rw [if_neg big] at dest
  have read (nonempty : (sequenceWidth t).regs.get .rsi ≠ 0) :
      DataPermitted a ⟨false, (sequenceWidth t).regs.get .rdi, 1⟩ := by
    have pos : (recordAt rows 2).length ≠ 0 := by
      intro zero
      apply nonempty
      rw [count, zero]; rfl
    rw [start]; exact payload.read _ (by omega)
  obtain ⟨seen, u, ⟨checked, testBound⟩, leadingEq, result, regs, memory, jump⟩ := leading_check ready dest
    (first.keeps_code ⟨code.code, code.separate⟩ image) code read
  have accepted := leading_iff fit limit count (by
    intro inside
    rw [start]; exact payload.bytes _ inside)
  have word : u.regs.get .r13 = t.regs.get .r13 := by rw [regs]; rfl
  refine ⟨_, _, ⟨first.append checked, by count_steps⟩,
    by simp only [sequenceValueEvents, if_neg big, firstEq, leadingEq, start, count], result, word, memory, ?_⟩
  by_cases canonical : leadingValid wire (recordAt rows 2)
  · rw [if_pos (accepted.mpr canonical)] at jump
    exact .inl ⟨⟨header, Nat.le_of_not_gt big, canonical⟩, jump, by rw [regs, start], by rw [regs, count]⟩
  · rw [if_neg (mt accepted.mp canonical)] at jump
    exact .inr ⟨fun yes => canonical yes.2.2, jump⟩

end Discv5.ENRDecode.X86_64
