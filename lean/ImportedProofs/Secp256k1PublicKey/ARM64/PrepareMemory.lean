import ImportedProofs.Secp256k1PublicKey.ARM64.Prepare

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (Memory State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Secp256k1PointAdd.ARM64 (copy32)

private theorem read_after_limbs {m : Memory} {dst src : BitVec 64}
    (w : Crypto.P256.ModAdd.Words) (ready : ReadBlock m src) : ReadBlock (writeLimbs m dst w) src :=
  ⟨writeWords_canRead m dst (wordAt w) 4 _ _ ready.1,
    writeWords_canRead m dst (wordAt w) 4 _ _ ready.2,
    writeWords_canRead m dst (wordAt w) 4 _ _ ready.3,
    writeWords_canRead m dst (wordAt w) 4 _ _ ready.4⟩

private theorem write_after_limbs {m : Memory} {dst out : BitVec 64}
    (w : Crypto.P256.ModAdd.Words) (ready : WriteBlock m out) : WriteBlock (writeLimbs m dst w) out :=
  ⟨(writeWords_canWrite m dst (wordAt w) 4 _ _).trans ready.1,
    (writeWords_canWrite m dst (wordAt w) 4 _ _).trans ready.2,
    (writeWords_canWrite m dst (wordAt w) 4 _ _).trans ready.3,
    (writeWords_canWrite m dst (wordAt w) 4 _ _).trans ready.4⟩

structure PrepareResources (s : State) : Prop where
  aligned : s.spAligned = true
  scalar : WriteBlock s.mem s.sp
  generatorX : ReadBlock s.mem (s.pc + 0x1ba4#64)
  generatorY : ReadBlock s.mem (s.pc + 0x1bc4#64)
  generatorZ : ReadBlock s.mem (s.pc + 0x1afc#64)
  stackX : WriteBlock s.mem (s.sp + 32#64)
  stackY : WriteBlock s.mem (s.sp + 64#64)
  stackZ : WriteBlock s.mem (s.sp + 96#64)

structure PrepareEffects (s : State) : Prop where
  capture : (prepareX s).mem = writeLimbs s.mem s.sp (Crypto.P256.PointLoad.ARM64.limbs s)
  x : (prepareY s).mem = writeLimbs (prepareX s).mem (s.sp + 32#64)
    (readLimbs (prepareX s).mem (s.pc + 0x1ba4#64))
  y : (prepareZ s).mem = writeLimbs (prepareY s).mem (s.sp + 64#64)
    (readLimbs (prepareY s).mem (s.pc + 0x1bc4#64))
  z : (runDecoded prepareMul s).mem = writeLimbs (prepareZ s).mem (s.sp + 96#64)
    (readLimbs (prepareZ s).mem (s.pc + 0x1afc#64))

private theorem pool_reg (s : State) (off : BitVec 64) :
    (poolAddress s off).readReg64 .x17 = s.pc + off := by
  simp [poolAddress, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem PrepareResources.effects {s : State} (h : PrepareResources s) :
    PrepareMemory s ∧ PrepareEffects s := by
  let a := runDecoded captureScalar s
  let b := prepareX s
  let c := prepareY s
  let d := runDecoded (copy32 .x17 .sp 32 64) c
  let e := prepareZ s
  have capture := capture_effect s h.aligned h.scalar
  have bPC : b.pc = s.pc + 16#64 := by
    change a.pc + 4#64 = _
    rw [show a.pc = _ from capture.pc]
    simp [BitVec.add_assoc]
  have bStack : b.sp = s.sp := capture.sp
  have bAlign : b.spAligned = true := by
    change (b.sp &&& 15#64 == 0#64) = true
    rw [bStack]
    exact h.aligned
  have bMemory : b.mem = _ := capture.mem
  have bSource : b.readReg64 .x17 = s.pc + 0x1ba4#64 := by
    change (poolAddress a 0x1b98).readReg64 .x17 = _
    rw [pool_reg, show a.pc = _ from capture.pc]
    simp [BitVec.add_assoc]
  have bRead : ReadBlock b.mem (b.readReg64 .x17) := by
    rw [bMemory, bSource]
    exact read_after_limbs _ h.generatorX
  have bWrite : WriteBlock b.mem (b.sp + 32#64) := by
    rw [bMemory, bStack]
    exact write_after_limbs _ h.stackX
  have cCopy := copy_effect b 0 32 (by decide) (by decide) bAlign
    (by simpa only [BitVec.add_zero] using bRead) bWrite
  have cSp : c.sp = s.sp := cCopy.sp.trans bStack
  have cAlignment : c.spAligned = true := by
    change (c.sp &&& 15#64 == 0#64) = true
    rw [cSp]
    exact h.aligned
  have cRead : ReadBlock c.mem (c.readReg64 .x17 + 32#64) := by
    rw [show c.mem = _ from cCopy.mem, show c.readReg64 .x17 = _ from cCopy.pool, bSource, bMemory]
    have address : s.pc + 0x1ba4#64 + 32#64 = s.pc + 0x1bc4#64 := by simp [BitVec.add_assoc]
    rw [address]
    exact read_after_limbs _ (read_after_limbs _ h.generatorY)
  have cWrite : WriteBlock c.mem (c.sp + 64#64) := by
    rw [show c.mem = _ from cCopy.mem, cSp, bMemory]
    exact write_after_limbs _ (write_after_limbs _ h.stackY)
  have dCopy := copy_effect c 32 64 (by decide) (by decide) cAlignment cRead cWrite
  have dSp : d.sp = s.sp := dCopy.sp.trans cSp
  have dPC : d.pc = s.pc + 64#64 := by
    rw [show d.pc = _ from dCopy.pc, show c.pc = _ from cCopy.pc, bPC]
    simp [BitVec.add_assoc]
  have eSource : e.readReg64 .x17 + 40#64 = s.pc + 0x1afc#64 := by
    change (poolAddress d 0x1a94).readReg64 .x17 + 40#64 = _
    rw [pool_reg, dPC]
    simp [BitVec.add_assoc]
  have eMemory : e.mem = d.mem := rfl
  have eSp : e.sp = s.sp := dSp
  have zReads : ReadBlock e.mem (e.readReg64 .x17 + 40#64) := by
    rw [eMemory, show d.mem = _ from dCopy.mem, show c.mem = _ from cCopy.mem, bMemory, eSource]
    exact read_after_limbs _ (read_after_limbs _ (read_after_limbs _ h.generatorZ))
  have zWrites : WriteBlock e.mem (e.sp + 96#64) := by
    rw [eMemory, show d.mem = _ from dCopy.mem, show c.mem = _ from cCopy.mem, bMemory, eSp]
    exact write_after_limbs _ (write_after_limbs _ (write_after_limbs _ h.stackZ))
  let prepared : PrepareMemory s := ⟨h.scalar, bRead, bWrite, cRead, cWrite, zReads, zWrites⟩
  have p := prepare_effect s h.aligned prepared
  refine ⟨prepared, ⟨bMemory, ?_, ?_, p.memory⟩⟩
  · rw [show c.mem = _ from cCopy.mem, BitVec.add_zero, bStack, bSource]
  · rw [eMemory, show d.mem = _ from dCopy.mem, cSp, show c.readReg64 .x17 = _ from cCopy.pool, bSource]
    simp [BitVec.add_assoc, c]

theorem PrepareResources.grants {s : State} (h : PrepareResources s) : PrepareMemory s := h.effects.1

end Discv5.Imported.Secp256k1PublicKey.ARM64
