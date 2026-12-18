import ImportedProofs.Secp256k1ECDH.RISCV64.PublicBody
import ImportedProofs.Secp256k1LiftX.RISCV64.PublicReturn
import ImportedProofs.Secp256k1LiftX.RISCV64.Determinism

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64 (Access)
open Secp256k1PublicKey (validScalar)
open Secp256k1LiftX.RISCV64 (SamePublic imageAt first_return_prefix serial_public)
open Crypto.P256.ModAdd (Words)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

structure PublicInputs (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  source : s.reg 10 = t.reg 10
  key : s.reg 11 = t.reg 11
  output : s.reg 12 = t.reg 12
  tag : inputTag s = inputTag t
  coordinate : inputX s = inputX t
  validity : (peerPoint s).isSome = true →
    (validScalar (scalarWords s).value ↔ validScalar (scalarWords t).value)

theorem PublicInputs.peer {s t : CPU} (p : PublicInputs s t) : peerPoint s = peerPoint t := by
  unfold peerPoint
  rw [p.tag, p.coordinate]

private theorem words_injective (left right : Words) (eq : left.value = right.value) : left = right := by
  have v (w : Words) :
      w.value = w.low.toNat + 18446744073709551616 * w.midLow.toNat +
        340282366920938463463374607431768211456 * w.midHigh.toNat +
        6277101735386680763835789423207666416102355444464034512896 * w.high.toNat := by
    simp only [Words.value, Crypto.P256.ModAdd.B, Nat.reducePow]
  rw [v, v] at eq
  cases left
  cases right
  simp only [Words.mk.injEq] at *
  repeat' apply And.intro
  all_goals apply BitVec.eq_of_toNat_eq; omega

private theorem outside {s : CPU} (h : Entry s) :
    ¬ (imageAt (liftState s)).Contains ((liftState s).reg 1) := by
  rw [child_image, (lift_entry s).lr]
  intro hit
  have lower : (s.pc + 0x16f0#64).toNat ≤ (s.pc + 0x28#64).toNat := hit.1
  have extent : s.pc.toNat + 0x28e8 ≤ 2 ^ 64 := h.imageRead.extent
  rw [BitVec.toNat_add, BitVec.toNat_add] at lower
  change (s.pc.toNat + 0x16f0) % 2 ^ 64 ≤ (s.pc.toNat + 0x28) % 2 ^ 64 at lower
  omega

theorem PublicInputs.lift {s t u v : CPU} {left right : List (List Access)}
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t)
    (initial : liftEvents s = liftEvents t)
    (ls : LiftTrace s u left) (lt : LiftTrace t v right)
    (retS : u.pc = s.pc + 0x28#64) (retT : v.pc = t.pc + 0x28#64) :
    left = right := by
  obtain ⟨_, formS, pathS⟩ := ls
  obtain ⟨_, formT, pathT⟩ := lt
  have l := lift_entry s
  have k := lift_entry t
  have pair : SamePublic (liftState s) (liftState t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [l.pc, k.pc, p.pc]
    · rw [l.stack, k.stack, p.stack]
    · rw [l.output, k.output, p.stack]
    · rw [l.input, k.input, p.source]
    · rw [l.lr, k.lr, p.pc]
    · apply BitVec.eq_of_toNat_eq
      rw [hs.entry.lift_input.1, ht.entry.lift_input.1, p.tag]
    · apply words_injective
      rw [hs.entry.lift_input.2, ht.entry.lift_input.2, p.coordinate]
  have ca := lift_ready hs.entry hs.liftFetch
  have cb := lift_ready ht.entry ht.liftFetch
  obtain ⟨_, _, _, sa, sb, ra, rb, _⟩ :=
    serial_public pair ca cb (hs.entry.lift_constants hs.table) (ht.entry.lift_constants ht.table)
  unfold liftImages liftOffset at pathS pathT
  rw [← l.pc] at pathS
  rw [← k.pc] at pathT
  have one := ((first_return_prefix ca (outside hs.entry) sa ra.pc pathS).2 (retS.trans l.lr.symm)).1
  have two := ((first_return_prefix cb (outside ht.entry) sb rb.pc pathT).2 (retT.trans k.lr.symm)).1
  rw [formS, formT, one, two, initial]

end Discv5.Imported.Secp256k1ECDH.RISCV64
