import ImportedProofs.Secp256k1PublicKey.ARM64.Arguments
import Proofs.P256ModPow.ARMMemory

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Secp256k1PointAdd.ARM64 (copy32)

def poolAddress (s : State) (offset : BitVec 64) : State :=
  (s.writeReg64 .x17 (s.pc + offset)).advancePC

private theorem pool_address (s : State) (offset : BitVec 64) :
    runDecoded [.adr false .x17 offset] s = poolAddress s offset := by
  rfl

def prepareX (s : State) := poolAddress (runDecoded captureScalar s) 0x1b98
def prepareY (s : State) := runDecoded (copy32 .x17 .sp 0 32) (prepareX s)
def prepareZ (s : State) := poolAddress (runDecoded (copy32 .x17 .sp 32 64) (prepareY s)) 0x1a94
def beforeArguments (s : State) := runDecoded (copy32 .x17 .sp 40 96) (prepareZ s)

structure PrepareMemory (s : State) : Prop where
  scalar : WriteBlock s.mem s.sp
  readX : ReadBlock (prepareX s).mem ((prepareX s).readReg64 .x17)
  writeX : WriteBlock (prepareX s).mem ((prepareX s).sp + 32#64)
  readY : ReadBlock (prepareY s).mem ((prepareY s).readReg64 .x17 + 32#64)
  writeY : WriteBlock (prepareY s).mem ((prepareY s).sp + 64#64)
  readZ : ReadBlock (prepareZ s).mem ((prepareZ s).readReg64 .x17 + 40#64)
  writeZ : WriteBlock (prepareZ s).mem ((prepareZ s).sp + 96#64)

structure Prepared (s t : State) : Prop where
  dst : t.readReg64 .x0 = s.sp + 128#64
  scalar : t.readReg64 .x1 = s.sp
  generator : t.readReg64 .x2 = s.sp + 32#64
  pc : t.pc = s.pc + 104#64
  stack : t.sp = s.sp
  memory : t.mem = writeLimbs (prepareZ s).mem (s.sp + 96#64)
    (readLimbs (prepareZ s).mem (s.pc + 0x1afc#64))
  live : t.status = s.status
  output : t.readReg64 .x20 = s.readReg64 .x20

private theorem pool_ptr (s : State) (d : BitVec 64) :
    (poolAddress s d).readReg64 .x17 = s.pc + d ∧
      (poolAddress s d).readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [poolAddress, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem prepare_effect (s : State) (align : s.spAligned = true) (grants : PrepareMemory s) :
    Prepared s (runDecoded prepareMul s) := by
  let a := runDecoded captureScalar s
  let b := prepareX s
  let c := prepareY s
  let d := runDecoded (copy32 .x17 .sp 32 64) c
  let e := prepareZ s
  let f := beforeArguments s
  have capture := capture_effect s align grants.scalar
  have alignB : b.spAligned = true := by
    change (a.sp &&& 15#64 == 0#64) = true
    rw [capture.sp]
    exact align
  have copyX := copy_effect b 0 32 (by decide) (by decide) alignB
    (by simpa only [BitVec.add_zero] using grants.readX) grants.writeX
  have alignC : c.spAligned = true := by
    change (c.sp &&& 15#64 == 0#64) = true
    rw [show c.sp = b.sp from copyX.sp]
    exact alignB
  have copyY := copy_effect c 32 64 (by decide) (by decide) alignC grants.readY grants.writeY
  have alignE : e.spAligned = true := by
    change (d.sp &&& 15#64 == 0#64) = true
    rw [copyY.sp, show c.sp = _ from copyX.sp]
    exact alignB
  have copyZ := copy_effect e 40 96 (by decide) (by decide) alignE grants.readZ grants.writeZ
  have args := mul_arguments f
  have stackD : d.sp = s.sp := copyY.sp.trans (copyX.sp.trans capture.sp)
  have stackF : f.sp = s.sp := copyZ.sp.trans stackD
  have pcD : d.pc = s.pc + 64#64 := by
    rw [copyY.pc, show c.pc = _ from copyX.pc, show b.pc = a.pc + 4#64 from rfl, capture.pc]
    simp [BitVec.add_assoc]
  have pcF : f.pc = s.pc + 92#64 := by
    rw [show f.pc = _ from copyZ.pc, show e.pc = d.pc + 4#64 from rfl, pcD]
    simp [BitVec.add_assoc]
  have z : e.readReg64 .x17 + 40#64 = s.pc + 0x1afc#64 := by
    rw [show e.readReg64 .x17 = _ from (pool_ptr d 0x1a94).1, pcD]
    simp [BitVec.add_assoc]
  have model : runDecoded prepareMul s = runDecoded argumentRegisters f := by
    simp only [prepareMul, run_append, pool_address, f, beforeArguments, prepareZ, prepareY, prepareX]
  rw [model]
  refine ⟨?_, args.scalar.trans stackF, ?_, ?_, args.stack.trans stackF, ?_, ?_, ?_⟩
  · rw [args.dst, stackF]
  · rw [args.generator, stackF]
  · rw [args.pc, pcF]
    simp [BitVec.add_assoc]
  · rw [args.memory, show f.mem = _ from copyZ.mem, show e.sp = s.sp from stackD, z]
  · exact args.live.trans (copyZ.live.trans (copyY.live.trans (copyX.live.trans capture.live)))
  · exact args.output.trans (copyZ.output.trans ((pool_ptr d _).2.trans
      (copyY.output.trans (copyX.output.trans ((pool_ptr a _).2.trans capture.output)))))

end Discv5.Imported.Secp256k1PublicKey.ARM64
