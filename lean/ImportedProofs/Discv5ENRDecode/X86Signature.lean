import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86FieldTest

import ImportedProofs.Discv5ENRDecode.X86OrderEvents
import ImportedProofs.Discv5ENRDecode.X86TraceEntry
import ImportedProofs.Discv5ENRDecode.X86TracePrefix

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
open Portable (signatureShape)

def signatureTest (t : Cpu) := tested t .rcx 16 64 5 .ne 972

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu} {rows : Array Record}

theorem check_signature_length (r : AtRoot s t rows) (g : TableRights s a)
    (pc : t.rip = base + 175#64) (target : canonical (base + 1158#64) = true)
    (pointer : t.regs.get .rcx = rowPtr s 1) (inside : 1 < rows.size)
    (bound : (recordAt rows 1).length ≤ 300) :
    Run a t Block.at175.ops (signatureTest t) ∧ AtRoot s (signatureTest t) rows ∧
    (signatureTest t).regs.get .rcx = rowPtr s 1 ∧
    (signatureTest t).rip = if (recordAt rows 1).length = 64 then base + 186#64 else base + 1158#64 := by
  have read : DataPermitted a ⟨false, t.regs.get .rcx + 16, 8⟩ := by
    rw [pointer, rowPtr, BitVec.add_assoc]
    exact g.read 72 (by decide)
  have test := run_test a t .rcx 16 64 5 .ne 972 r.regs.live read
    (by simp only [pc, BitVec.add_assoc]; exact target)
  refine ⟨test, r.test .., pointer, ?_⟩
  have size : t.mem.readSize .q (t.regs.get .rcx + 16) = BitVec.ofNat 64 (recordAt rows 1).length := by
    rw [pointer]; exact (r.table.row 1 inside).length
  have eq : BitVec.ofNat 64 (recordAt rows 1).length = 64 ↔ (recordAt rows 1).length = 64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  simp only [signatureTest, tested, compared, jumped, cmp_ne, size, ne_eq, eq,
    pc, BitVec.add_assoc, ite_not]
  rfl

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def signatureCheckEvents (base : Val) (s : Cpu) (rows : Array Record) :=
  let first := blockEvents base .at150 {rsp := localBase s}
  let both := first ++ blockEvents base .at161 {r14 := rootAddress s}
  if rows.size ≤ 1 then first else if (recordAt rows 1).kind = .bytes then
    both ++ blockEvents base .at175 {rcx := rowPtr s 1}
  else both

theorem signature_checked {wire : ByteArray} (wf : WellFormed rows wire)
    (size : wire.size ≤ 300) (pc : t.rip = base + 150#64) (r : AtRoot s t rows)
    (g : TableRights s a) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) :
    ∃ trace u, Limited 32 (family base layout) a t trace u ∧ trace = signatureCheckEvents base s rows ∧
      AtRoot s u rows ∧
      u.regs.get .r13 = t.regs.get .r13 ∧ u.mem = t.mem ∧
      ((signatureShape rows ∧ u.rip = base + 186#64 ∧ u.regs.get .rcx = rowPtr s 1) ∨
       (¬signatureShape rows ∧ u.rip = base + 1158#64)) := by
  have target : canonical (base + 1158#64) = true := (code.code 1158 (by rw [size_eq]; decide)).1
  obtain ⟨test, ready, step⟩ := r.checkCount g 1 (by decide) 997
    (by simp only [pc, BitVec.add_assoc]; exact target)
  have first := Run.replay (b := .at150) test pc image code
  have firstEq : parentTrace Block.at150.ops t = blockEvents base .at150 {rsp := localBase s} :=
    trace150 r.regs.live rfl pc r.regs.stack
  rw [pc] at step
  by_cases short : rows.size ≤ 1
  · rw [if_pos short] at step
    exact ⟨_, _, ⟨first, by count_steps⟩,
      by simp only [signatureCheckEvents, if_pos short, firstEq], ready, rfl, rfl, .inr ⟨fun ok => by have := ok.1; omega,
      step.trans (by simp [BitVec.add_assoc])⟩⟩
  rw [if_neg short] at step
  have inside : 1 < rows.size := by omega
  have pc' : (checkCount t 1 997).rip = base + 161#64 := step.trans (by simp [BitVec.add_assoc])
  obtain ⟨test', ready', cursor, next⟩ := ready.checkKind g 1 inside 983
    (by simp only [pc', BitVec.add_assoc]; exact target)
  have second := first.append (Run.replay (b := .at161) test' pc'
    (first.keeps_code ⟨code.code, code.separate⟩ image) code)
  have midEq : parentTrace Block.at161.ops (checkCount t 1 997) =
      blockEvents base .at161 {r14 := rootAddress s} := trace161 ready.regs.live rfl pc' ready.root
  rw [pc'] at next
  by_cases bytes : (recordAt rows 1).kind = .bytes
  · rw [if_pos bytes] at next
    have fields := (wf.record 1 inside).2.2
    rw [bytes] at fields
    have length : (recordAt rows 1).length ≤ 300 := by have := fields.2; omega
    have middle : (checkKind (checkCount t 1 997) 1 983).rip = base + 175#64 :=
      next.trans (by simp [BitVec.add_assoc])
    obtain ⟨last, final, key, dest⟩ := check_signature_length ready' g middle target cursor inside length
    have done := second.append (Run.replay (b := .at175) last middle
      (second.keeps_code ⟨code.code, code.separate⟩ image) code)
    have lastEq : parentTrace Block.at175.ops (checkKind (checkCount t 1 997) 1 983) =
        blockEvents base .at175 {rcx := rowPtr s 1} := trace175 ready'.regs.live rfl middle cursor
    refine ⟨_, _, ⟨done, by count_steps⟩,
      by simp only [signatureCheckEvents, if_neg short, if_pos bytes, firstEq, midEq, lastEq], final, rfl, rfl, ?_⟩
    by_cases right : (recordAt rows 1).length = 64
    · exact .inl ⟨⟨inside, bytes, right⟩, dest.trans (if_pos right), key⟩
    · exact .inr ⟨fun ok => right ok.2.2, dest.trans (if_neg right)⟩
  · rw [if_neg bytes] at next
    exact ⟨_, _, ⟨second, by count_steps⟩,
      by simp only [signatureCheckEvents, if_neg short, if_neg bytes, firstEq, midEq], ready', rfl, rfl, .inr ⟨fun ok => bytes ok.2.1, next.trans (by simp [BitVec.add_assoc])⟩⟩

end Discv5.ENRDecode.X86_64
