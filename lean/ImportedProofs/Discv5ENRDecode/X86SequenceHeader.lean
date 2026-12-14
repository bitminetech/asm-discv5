import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86Signature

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

open Rlp.Reference (Record recordAt)
open Discv5.Bucket.X86_64 (writeN_outside read_write_word)

def rememberSignature (t : Cpu) := storeWord t .rsp 40 .rcx 5

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu} {rows : Array Record}

theorem AtRoot.remember (r : AtRoot s t rows) (g : TableRights s a)
    (cursor : t.regs.get .rcx = rowPtr s 1) :
    Run a t [⟨.mov .q (.mem (baseAddress .rsp 40)) (.reg .rcx), 5⟩] (rememberSignature t) ∧
    AtRoot s (rememberSignature t) rows ∧
    (rememberSignature t).mem = localWrite s t.mem 40 (rowPtr s 1) ∧
    (rememberSignature t).mem.readSize .q (localBase s + 40#64) = rowPtr s 1 := by
  have sp : t.regs.get .rsp = localBase s := r.regs.stack
  have write : DataPermitted a ⟨true, t.regs.get .rsp + 40, 8⟩ := by
    rw [sp]; exact g.write 40 (by decide)
  have memory : (rememberSignature t).mem = localWrite s t.mem 40 (rowPtr s 1) := by
    change t.mem.writeSize .q (t.regs.get .rsp + 40) (t.regs.get .rcx) = _
    rw [cursor, sp]; rfl
  have live : (rememberSignature t).ms = none := r.regs.live
  have frame := r.frame.local_write live rfl (by decide : 40 + 8 ≤ 56) memory
  have saved : (rememberSignature t).mem.readSize .q (localBase s) = t.mem.readSize .q (localBase s) := by
    rw [memory]
    apply Mem.readN_congr
    intro i inside
    change i < 8 at inside
    apply writeN_outside
    intro j bound
    change j < 8 at bound
    have small : (BitVec.ofNat 64 i).toNat < 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact inside
    have low : (BitVec.ofNat 64 j).toNat < 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact bound
    change _ ≠ localBase s + 40#64 + BitVec.ofNat 64 j
    bv_omega
  refine ⟨run_store _ _ _ _ _ _ r.regs.live write,
    ⟨⟨live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
      frame, ?_, r.root, saved.trans r.count⟩, memory, ?_⟩
  · rw [memory]; exact r.table.local_write g (by decide : 40 + 8 ≤ 56) _
  · rw [memory]; exact read_write_word _ _ _

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def sequenceHeaderEvents (base : Val) (s : Cpu) (size : Nat) :=
  let first := blockEvents base .at186 {rsp := localBase s}
  if size ≤ 2 then first else first ++ blockEvents base .at202 {r14 := rootAddress s}

theorem sequence_header (pc : t.rip = base + 186#64) (r : AtRoot s t rows)
    (cursor : t.regs.get .rcx = rowPtr s 1) (g : TableRights s a)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a) :
    ∃ trace u, Limited 32 (family base layout) a t trace u ∧ trace = sequenceHeaderEvents base s rows.size ∧
      AtRoot s u rows ∧
      u.regs.get .r13 = t.regs.get .r13 ∧ u.mem = localWrite s t.mem 40 (rowPtr s 1) ∧
      u.mem.readSize .q (localBase s + 40#64) = rowPtr s 1 ∧
      (((2 < rows.size ∧ (recordAt rows 2).kind = .bytes) ∧
        u.rip = base + 216#64 ∧ u.regs.get .rcx = rowPtr s 2) ∨
       (¬(2 < rows.size ∧ (recordAt rows 2).kind = .bytes) ∧ u.rip = base + 1158#64)) := by
  have target : canonical (base + 1158#64) = true := (code.code 1158 (by rw [size_eq]; decide)).1
  obtain ⟨store, ready, mem, saved⟩ := r.remember g cursor
  have here : (rememberSignature t).rip = base + 191#64 := by
    change t.rip + 5#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  obtain ⟨test, counted, step⟩ := ready.checkCount g 2 (by decide) 956
    (by simp only [here, BitVec.add_assoc]; exact target)
  have first := Run.replay (b := .at186) (store.append test) pc image code
  have firstEq : parentTrace Block.at186.ops t = blockEvents base .at186 {rsp := localBase s} :=
    trace186 r.regs.live rfl pc r.regs.stack
  rw [here] at step
  by_cases short : rows.size ≤ 2
  · rw [if_pos short] at step
    exact ⟨_, _, ⟨first, by count_steps⟩,
      by simp only [sequenceHeaderEvents, if_pos short, firstEq], counted, rfl, mem, saved, .inr ⟨fun ok => by have := ok.1; omega,
      step.trans (by simp [BitVec.add_assoc])⟩⟩
  rw [if_neg short] at step
  have inside : 2 < rows.size := by omega
  have pc' : (checkCount (rememberSignature t) 2 956).rip = base + 202#64 :=
    step.trans (by simp [BitVec.add_assoc])
  obtain ⟨test', ready', field, next⟩ := counted.checkKind g 2 inside 942
    (by simp only [pc', BitVec.add_assoc]; exact target)
  have second := first.append (Run.replay (b := .at202) test' pc'
    (first.keeps_code ⟨code.code, code.separate⟩ image) code)
  rw [pc'] at next
  have midEq : parentTrace Block.at202.ops (checkCount (rememberSignature t) 2 956) =
      blockEvents base .at202 {r14 := rootAddress s} := trace202 counted.regs.live rfl pc' counted.root
  refine ⟨_, _, ⟨second, by count_steps⟩,
    by simp only [sequenceHeaderEvents, if_neg short, firstEq, midEq], ready', rfl, mem, saved, ?_⟩
  by_cases bytes : (recordAt rows 2).kind = .bytes
  · rw [if_pos bytes] at next
    exact .inl ⟨⟨inside, bytes⟩, next.trans (by simp [BitVec.add_assoc]), field⟩
  · rw [if_neg bytes] at next
    exact .inr ⟨fun ok => bytes ok.2, next.trans (by simp [BitVec.add_assoc])⟩

end Discv5.ENRDecode.X86_64
