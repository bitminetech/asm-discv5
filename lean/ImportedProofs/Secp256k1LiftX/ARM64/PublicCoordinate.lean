import ImportedProofs.Secp256k1LiftX.ARM64.PublicEntry
import Proofs.P256PointLoad.ARMRangeTiming

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.PointLoad.ARM64
  (PublicAddresses Coordinate checkCore coordinate_reads_public compare_effect modulus_effect read_coordinate)

private def testCore := checkCore 1
private def rangeBranch : Instr := .bCond .CS 0x148
private theorem range_ops : Block.coordinate.ops = testCore ++ [rangeBranch] := by decide +kernel

private theorem core_position (s : State)
    (input : Crypto.P256.PointLoad.ARM64.CoordinateGrants (coordinatePointer s))
    (table : Crypto.P256.PointLoad.ARM64.modulusGrants (coordinateRead s)) :
    (runDecoded testCore s).pc = s.pc + 52#64 ∧
    (runDecoded testCore s).sp = s.sp ∧ (runDecoded testCore s).status = s.status := by
  have pointer := coordinate_pointer s
  have frame := coordinate_pointer_frame s
  have read := read_coordinate _ input
  have loaded := modulus_effect _ table
  have compared := compare_effect (modulusRead s)
  change (runDecoded Crypto.P256.PointLoad.ARM64.compareModulus (modulusRead s)).pc = _ ∧
    (runDecoded Crypto.P256.PointLoad.ARM64.compareModulus (modulusRead s)).sp = _ ∧
    (runDecoded Crypto.P256.PointLoad.ARM64.compareModulus (modulusRead s)).status = _
  refine ⟨?_, compared.stack.trans (loaded.stack.trans (read.stack.trans frame.1)),
    compared.status.trans (loaded.running.trans (read.status.trans pointer.2.2.2))⟩
  rw [compared.pc, modulusRead, loaded.pc, coordinateRead, read.pc, pointer.2.2.1]
  simp only [BitVec.add_assoc]
  rfl

theorem WrapperPublic.coordinate_events {s t : State} (same : WrapperPublic s t)
    (hs : LiftEntry s) (ht : LiftEntry t) :
    decodedEvents Block.coordinate.ops (afterTag s) = decodedEvents Block.coordinate.ops (afterTag t) := by
  let a := afterTag s
  let b := afterTag t
  have ps := tag_outcome s hs.entryGeometry.prefix
  have pt := tag_outcome t ht.entryGeometry.prefix
  have loc : a.pc = b.pc := by
    change (afterTag s).pc = (afterTag t).pc
    rw [ps.pc, pt.pc, same.pc]
    exact congrArg (fun tag : BitVec 8 => t.pc + if tag = 2#8 ∨ tag = 3#8 then 0x40#64 else 0x1bc#64) same.tag
  have sp : a.sp = b.sp := ps.stack.trans ((congrArg (· - 288#64) same.sp).trans pt.stack.symm)
  have input : a.readReg64 .x20 = b.readReg64 .x20 := ps.input.trans (same.pointAddress.trans pt.input.symm)
  have table : a.readReg64 .x28 = b.readReg64 .x28 :=
    ps.modulus.trans ((congrArg (· + BitVec.ofNat 64 modulusOffset) same.pc).trans pt.modulus.symm)
  obtain ⟨tableS, valS⟩ := hs.modulusResources.rangeResources hs.entryGeometry
  obtain ⟨tableT, valT⟩ := ht.modulusResources.rangeResources ht.entryGeometry
  have posS := core_position a hs.entryGeometry.coordinateGrant tableS
  have posT := core_position b ht.entryGeometry.coordinateGrant tableT
  have shared : PublicAddresses a b :=
    ⟨loc, sp, ps.output.trans (same.resultAddress.trans pt.output.symm), input, table⟩
  have core : decodedEvents testCore a = decodedEvents testCore b :=
    coordinate_reads_public shared .x (posS.2.2.trans ps.live) (posT.2.2.trans pt.live)
  have endS := coordinate_decision a hs.entryGeometry.coordinateGrant tableS
  have endT := coordinate_decision b ht.entryGeometry.coordinateGrant tableT
  have agree : (afterCoordinate s).pc = (afterCoordinate t).pc := by
    change (runDecoded Block.coordinate.ops a).pc = (runDecoded Block.coordinate.ops b).pc
    rw [endS.pc, endT.pc, loc, valS, valT, hs.entryGeometry.coordinateUnchanged, ht.entryGeometry.coordinateUnchanged]
    exact congrArg (fun x : Nat => b.pc + if x < prime then 56#64 else 380#64) same.coordinate
  have finalSP : (afterCoordinate s).sp = (afterCoordinate t).sp :=
    endS.stack.trans (sp.trans endT.stack.symm)
  have endEq (u : State) : execute rangeBranch (runDecoded testCore (afterTag u)) = afterCoordinate u := by
    change runDecoded [rangeBranch] (runDecoded testCore (afterTag u)) = _
    rw [← run_append, ← range_ops, afterCoordinate]
  have branch : instructionObservation rangeBranch (runDecoded testCore a) =
      instructionObservation rangeBranch (runDecoded testCore b) := by
    change (⟨(runDecoded testCore a).pc, (execute rangeBranch (runDecoded testCore a)).pc,
      (runDecoded testCore a).sp, (execute rangeBranch (runDecoded testCore a)).sp, []⟩ :
      InstructionObservation) =
      ⟨(runDecoded testCore b).pc, (execute rangeBranch (runDecoded testCore b)).pc,
        (runDecoded testCore b).sp, (execute rangeBranch (runDecoded testCore b)).sp, []⟩
    rw [show _ = afterCoordinate s from endEq s, show _ = afterCoordinate t from endEq t,
      posS.1, posT.1, loc, posS.2.1, posT.2.1, sp, agree, finalSP]
  rw [range_ops, decodedEvents_append, decodedEvents_append]
  exact congrArg₂ List.append core (congrArg List.singleton branch)

end Discv5.Imported.Secp256k1LiftX.ARM64
