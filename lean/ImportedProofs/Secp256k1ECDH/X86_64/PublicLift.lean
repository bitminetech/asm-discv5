import ImportedProofs.Secp256k1ECDH.X86_64.PublicBody
import ImportedProofs.Secp256k1LiftX.X86_64.PublicReturn

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Secp256k1PublicKey (validScalar)
open Secp256k1LiftX.X86_64 (schedule_prefix)
open Crypto.P256.ModAdd (Words)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

structure PublicInputs (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  source : s.regs.get .rdi = t.regs.get .rdi
  key : s.regs.get .rsi = t.regs.get .rsi
  output : s.regs.get .rdx = t.regs.get .rdx
  tag : inputTag s = inputTag t
  coordinate : inputX s = inputX t
  validity : (peerPoint s).isSome = true →
    (validScalar (scalarWords s).value ↔ validScalar (scalarWords t).value)

theorem PublicInputs.peer {s t : Cpu} (p : PublicInputs s t) : peerPoint s = peerPoint t := by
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

theorem PublicInputs.lift {s t u v : Cpu} {a b : Authority} {left right : List Event}
    (p : PublicInputs s t) (hs : Resources s a) (ht : Resources t b)
    (initial : liftCallEvents s = liftCallEvents t)
    (ls : LiftTrace s u a left) (lt : LiftTrace t v b right)
    (retS : u.rip = s.rip + 0x26#64) (retT : v.rip = t.rip + 0x26#64) :
    left = right := by
  obtain ⟨_, formS, pathS⟩ := ls
  obtain ⟨_, formT, pathT⟩ := lt
  have l := hs.entry.lift_args
  have k := ht.entry.lift_args
  have pair : Secp256k1LiftX.X86_64.PublicInputs (liftState s) (liftState t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [l.target, k.target, p.pc]
    · rw [l.stack, k.stack, p.stack]
    · rw [l.work, k.work, p.stack]
    · rw [l.input, k.input, p.source]
    · rw [hs.entry.lift_link, ht.entry.lift_link, p.pc]
    · apply BitVec.eq_of_toNat_eq
      rw [hs.entry.lift_tag hs.rights, ht.entry.lift_tag ht.rights, p.tag]
    · apply words_injective
      rw [hs.entry.lift_coordinate hs.rights, ht.entry.lift_coordinate ht.rights, p.coordinate]
  have ca := hs.entry.admit_lift hs.rights
  have cb := ht.entry.admit_lift ht.rights
  obtain ⟨_, _, _, sa, sb, ra, rb, _⟩ := pair.serial ca cb
  have one := ((schedule_prefix (env := idle (scope s)) ca.image ca.returnOutside
    (idle_replay sa 0) ra (idle_replay pathS 0)).2 (retS.trans hs.entry.lift_link.symm)).1
  have two := ((schedule_prefix (env := idle (scope t)) cb.image cb.returnOutside
    (idle_replay sb 0) rb (idle_replay pathT 0)).2 (retT.trans ht.entry.lift_link.symm)).1
  rw [formS, formT, one, two, initial]

end Discv5.Imported.Secp256k1ECDH.X86_64
