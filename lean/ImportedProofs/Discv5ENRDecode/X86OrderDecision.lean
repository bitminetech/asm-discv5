import ImportedProofs.Discv5ENRDecode.X86OrderEvents
import ImportedProofs.Discv5ENRDecode.X86OrderStep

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

variable {base : Val} {layout : LinkLayout} {t : Cpu} {a : Authority}

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem order_compare (live : t.ms = none) (pc : t.rip = base + 377#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a)
    (prev : DataPermitted a ⟨false, t.regs.get .rdi + t.regs.get .rcx, 1⟩)
    (next : DataPermitted a ⟨false, t.regs.get .rsi + t.regs.get .rcx, 1⟩) :
    ∃ seen u, Limited 8 (family base layout) a t seen u ∧
      seen = compareEvents base (t.regs.get .rdi) (t.regs.get .rsi) (t.regs.get .rcx).toNat
        (readKey t .rdi) (readKey t .rsi) ∧ OrderFrame t u ∧
      (if readKey t .rdi = readKey t .rsi then
         u.rip = base + 353#64 ∧ u.regs.get .rcx = t.regs.get .rcx + 1
       else u.rip = if (readKey t .rdi).toNat < (readKey t .rsi).toNat then base + 402#64
         else base + 1158#64) := by
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨code.code, code.separate⟩
  have run := run_comparedKeys a t live prev next (by
    rw [pc, BitVec.add_assoc]; exact (code.code 402 (by rw [size_eq]; decide)).1)
  have first := run.replay (b := .at377) pc image code
  have here : (branchKeys t).rip = if (readKey t .rdi).toNat < (readKey t .rsi).toNat
      then base + 402#64 else base + 391#64 := by
    simp only [branchKeys, jumped, comparedKeys, pc, BitVec.add_assoc, cmp_byte_b]; rfl
  have firstEq : parentTrace Block.at377.ops t = blockEvents base .at377
      {rdi := t.regs.get .rdi, rsi := t.regs.get .rsi, rcx := BitVec.ofNat 64 (t.regs.get .rcx).toNat} :=
    trace377 live rfl pc rfl (by change t.regs.rcx = BitVec.ofNat 64 t.regs.rcx.toNat; simp) rfl
  split at here
  next lt =>
    refine ⟨_, _, ⟨first, by count_steps⟩,
      by simpa only [compareEvents, if_pos lt] using firstEq, ⟨live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [if_neg (by intro eq; rw [eq] at lt; omega), if_pos lt]
    exact here
  next ge =>
    let v := jumped (branchKeys t) .a 761 6
    have more : Run a (branchKeys t) Block.at391.ops v :=
      run_jcc _ _ .a 761 6 run.live (by
        simp only [here, BitVec.add_assoc]; exact (code.code 1158 (by rw [size_eq]; decide)).1)
    have second := more.replay (b := .at391) here (first.keeps_code keep image) code
    have dest : v.rip = if (readKey t .rsi).toNat < (readKey t .rdi).toNat
        then base + 1158#64 else base + 397#64 := by
      have flags : (branchKeys t).flags = Flags.sub .d ((readKey t .rdi).zeroExtend 64)
          ((readKey t .rsi).zeroExtend 64) t.flags := rfl
      simp only [v, jumped, flags, here, BitVec.add_assoc, cmp_byte_a]; rfl
    have nextEq : parentTrace Block.at391.ops (branchKeys t) = blockEvents base .at391 {} :=
      trace391 run.live rfl here
    split at dest
    next gt =>
      refine ⟨_, v, ⟨first.append second, by count_steps⟩,
        by simp only [compareEvents, if_neg ge, if_pos gt, firstEq, nextEq], ⟨live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      rw [if_neg (by intro eq; rw [eq] at gt; omega), if_neg ge]
      exact dest
    next le =>
      have eq : readKey t .rdi = readKey t .rsi := BitVec.eq_of_toNat_eq (by omega)
      have advance := run_advanceKey a v more.live (by
        simp only [dest, BitVec.add_assoc]; exact (code.code 353 (by rw [size_eq]; decide)).1)
      have last := advance.replay (b := .at397) dest ((first.append second).keeps_code keep image) code
      refine ⟨_, _, ⟨(first.append second).append last, by count_steps⟩,
        by simp only [compareEvents, if_neg ge, if_neg le, firstEq, nextEq]
           exact congrArg _ (trace397 more.live rfl dest), ⟨live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      rw [if_pos eq]
      refine ⟨?_, rfl⟩
      simp only [advanceKey, dest, BitVec.add_assoc]
      rfl

end Discv5.ENRDecode.X86_64
