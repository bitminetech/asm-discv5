import ImportedProofs.Discv5ENRDecode.X86OrderEvents
import ImportedProofs.Discv5ENRDecode.X86OrderCompare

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

def prevLength (t : Cpu) := compareQ t .rcx .r8 .b 10 2
def bothLengths (t : Cpu) := compareQ (prevLength t) .rdx .r8 .a 39 2
def nextLength (t : Cpu) := compareQ (prevLength t) .rcx .rdx .ae 781 6

variable {base : Val} {layout : LinkLayout} {t : Cpu} {a : Authority}

set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

theorem order_widths (live : t.ms = none) (pc : t.rip = base + 353#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a) :
    ∃ seen u, Limited 6 (family base layout) a t seen u ∧
      seen = widthEvents base (t.regs.get .rcx).toNat (t.regs.get .r8).toNat (t.regs.get .rdx).toNat ∧ OrderFrame t u ∧
      u.regs.get .rcx = t.regs.get .rcx ∧ u.rip =
        if (t.regs.get .rcx).toNat < (t.regs.get .r8).toNat then
          if (t.regs.get .rcx).toNat < (t.regs.get .rdx).toNat then base + 377#64 else base + 1158#64
        else if (t.regs.get .r8).toNat < (t.regs.get .rdx).toNat then base + 402#64 else base + 1158#64 := by
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨code.code, code.separate⟩
  have head : Run a t Block.at353.ops (prevLength t) :=
    run_compareQ a t .rcx .r8 .b 10 2 live (by
      simp only [pc, BitVec.add_assoc]
      exact (code.code 368 (by rw [size_eq]; decide)).1)
  have first := head.replay (b := .at353) pc image code
  have splitPC : (prevLength t).rip = if (t.regs.get .rcx).toNat < (t.regs.get .r8).toNat
      then base + 368#64 else base + 358#64 := by
    simp only [prevLength, compareQ, jumped, compared, cmp_b, pc, BitVec.add_assoc]; rfl
  have left : parentTrace Block.at353.ops t = blockEvents base .at353 {} := trace353 live rfl pc
  split at splitPC
  next earlier =>
    have more : Run a (prevLength t) Block.at368.ops (nextLength t) :=
      run_compareQ a _ .rcx .rdx .ae 781 6 live (by
        simp only [splitPC, BitVec.add_assoc]
        exact (code.code 1158 (by rw [size_eq]; decide)).1)
    have next := more.replay (b := .at368) splitPC (first.keeps_code keep image) code
    refine ⟨_, nextLength t, ⟨first.append next, by count_steps⟩,
      by rw [widthEvents, if_pos earlier, left]; exact congrArg _ (trace368 head.live rfl splitPC), ⟨live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    simp only [nextLength, compareQ, jumped, compared, splitPC, cmp_ae, BitVec.add_assoc, if_pos earlier]
    change (if (t.regs.get .rdx).toNat ≤ (t.regs.get .rcx).toNat then base + 1158#64 else base + 377#64) = _
    split <;> split <;> first | rfl | omega
  next done =>
    have more : Run a (prevLength t) Block.at358.ops (bothLengths t) :=
      run_compareQ a _ .rdx .r8 .a 39 2 live (by
        simp only [splitPC, BitVec.add_assoc]
        exact (code.code 402 (by rw [size_eq]; decide)).1)
    have second := more.replay (b := .at358) splitPC (first.keeps_code keep image) code
    have decision : (bothLengths t).rip = if (t.regs.get .r8).toNat < (t.regs.get .rdx).toNat
        then base + 402#64 else base + 363#64 := by
      simp only [bothLengths, compareQ, jumped, compared, splitPC, cmp_a, BitVec.add_assoc]; rfl
    rw [if_neg done]
    have right : parentTrace Block.at358.ops (prevLength t) = blockEvents base .at358 {} :=
      trace358 head.live rfl splitPC
    split at decision
    next short =>
      exact ⟨_, bothLengths t, ⟨first.append second, by count_steps⟩,
        by rw [widthEvents, if_neg done, if_pos short, left, right], ⟨live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, decision.trans (if_pos short).symm⟩
    next long =>
      have fail : Run a (bothLengths t) Block.at363.ops (jumpTo (bothLengths t) 790 5) :=
        run_jump a _ 790 5 live (by
          simp only [decision, BitVec.add_assoc]
          exact (code.code 1158 (by rw [size_eq]; decide)).1)
      have last := fail.replay (b := .at363) decision ((first.append second).keeps_code keep image) code
      refine ⟨_, _, ⟨(first.append second).append last, by count_steps⟩,
        by rw [widthEvents, if_neg done, if_neg long, left, right]
           exact congrArg _ (trace363 more.live rfl decision), ⟨live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
      rw [if_neg long, jumpTo]; dsimp only
      rw [decision, BitVec.add_assoc, BitVec.add_assoc]; rfl

end Discv5.ENRDecode.X86_64
