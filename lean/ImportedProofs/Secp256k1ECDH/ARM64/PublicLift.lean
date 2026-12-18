import ImportedProofs.Secp256k1ECDH.ARM64.PublicBody
import ImportedProofs.Secp256k1LiftX.ARM64.PublicReturn

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open Secp256k1PublicKey (validScalar)
open Secp256k1LiftX.ARM64 (WrapperPublic)
open Discv5.MessageDecrypt.ARM64 (idle)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Imported (instructionObservation)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

structure PublicInputs (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  source : s.readReg64 .x0 = t.readReg64 .x0
  key : s.readReg64 .x1 = t.readReg64 .x1
  output : s.readReg64 .x2 = t.readReg64 .x2
  tag : inputTag s = inputTag t
  coordinate : inputX s = inputX t
  validity : (peerPoint s).isSome = true →
    (validScalar (scalarWords s).value ↔ validScalar (scalarWords t).value)

theorem PublicInputs.peer {s t : State} (p : PublicInputs s t) : peerPoint s = peerPoint t := by
  unfold peerPoint
  rw [p.tag, p.coordinate]

def liftPrefix (s : State) :=
  decodedEvents openFrame s ++ [instructionObservation liftBranch (liftSite s)]

theorem PublicInputs.lift {s t u v : State} {left right : List InstructionObservation}
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t)
    (initial : liftPrefix s = liftPrefix t)
    (ls : hasLiftTrace s u left) (lt : hasLiftTrace t v right)
    (retS : u.pc = s.pc + 0x38#64) (retT : v.pc = t.pc + 0x38#64) :
    left = right := by
  obtain ⟨_, formS, pathS, _⟩ := ls
  obtain ⟨_, formT, pathT, _⟩ := lt
  have l := hs.entry.liftRegisters
  have k := ht.entry.liftRegisters
  have pair : WrapperPublic (liftState s) (liftState t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [l.pc, k.pc, p.pc]
    · rw [l.sp, k.sp, p.stack]
    · rw [l.work, k.work, l.sp, k.sp, p.stack]
    · rw [l.peer, k.peer, p.source]
    · rw [l.link, k.link, p.pc]
    · apply BitVec.eq_of_toNat_eq
      rw [hs.entry.liftTag, ht.entry.liftTag, p.tag]
    · rw [hs.entry.liftCoordinate, ht.entry.liftCoordinate, p.coordinate]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, leftPrefix, rightPrefix⟩ :=
    pair.first_return_trace hs.entry.liftEntry ht.entry.liftEntry hs.entry.liftContinuation
      ht.entry.liftContinuation (idle _) (idle _) 0 0
  have one := (leftPrefix _ _ pathS).2 (retS.trans l.link.symm)
  have two := (rightPrefix _ _ pathT).2 (retT.trans k.link.symm)
  rw [formS, formT, one, two]
  exact congrArg (· ++ _) initial

end Discv5.Imported.Secp256k1ECDH.ARM64
