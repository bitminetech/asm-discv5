import ImportedProofs.Secp256k1ECDH.ARM64.Peer

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Secp256k1PublicKey (validScalar)

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length frameMem savedRegister writeWords_word)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs)
open Crypto.P256.PointLoad.ARM64 (compareModulus limbs)
open Crypto.Kzg.FrFromDigest (digestWords)

structure ScalarMemory (base : BitVec 64) (s : State) : Prop where
  scalarRead : ReadBlock s.mem (s.readReg64 .x19)
  tableRead : ReadBlock s.mem (base + BitVec.ofNat 64 orderOffset)
  order : readLimbs s.mem (base + BitVec.ofNat 64 orderOffset) = orderLimbs

structure ScalarChecked (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + (if validScalar (digestWords s.mem (s.readReg64 .x19)).value then 0x88#64 else 0xec#64)
  stack : t.sp = s.sp
  live : t.status = .Running
  memory : t.mem = s.mem
  code : t.readReg64 .x0 = 4#64
  scalar : limbs t = digestWords s.mem (s.readReg64 .x19)
  output : t.readReg64 .x20 = s.readReg64 .x20

def atCompare (s : State) := runDecoded front s
def scalarEvents (s : State) := decodedEvents front s ++ validationEvents (atCompare s)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
theorem scalar_replay {base : BitVec 64} (s : State) (entry : ScalarMemory base s)
    (start : s.pc = base + 0x3c#64) (active : s.status = .Running)
    (image : (program base).CodeLoaded s.mem) :
    LinkedExecution (images base) s (scalarEvents s) (checkedScalar (atCompare s)) ∧
      (scalarEvents s).length = 19 ∧ ScalarChecked base s (checkedScalar (atCompare s)) := by
  let input := runDecoded (readScalar ++ readOrder) s
  let decision := checkedScalar input
  have table : s.pc + 0x1964#64 = base + BitVec.ofNat 64 orderOffset := by
    rw [start]
    simp [orderOffset, BitVec.add_assoc]
  have reads := read_front s entry.scalarRead (by rw [table]; exact entry.tableRead)
  have inputPC : input.pc = base + 0x64#64 := by rw [show input.pc = _ from reads.pc, start]; simp [BitVec.add_assoc]
  have inputOrder : Crypto.P256.PointLoad.ARM64.modulusLimbs input = orderLimbs := by
    rw [reads.order, table, entry.order]
  have inputLive : input.status = .Running := reads.live.trans active
  have effect := validation_effect input inputOrder
  have registers := validation_registers input
  have decisionPC : decision.pc = base + (if validScalar (digestWords s.mem (s.readReg64 .x19)).value then 0x88#64 else 0xec#64) := by
    rw [show decision.pc = _ from effect.1, reads.scalar, inputPC]
    split <;> simp [BitVec.add_assoc]
  have rkey := wrapper_fragment front_code.2 start image inputLive
  have rtest := validation_replay inputPC (rkey.keeps_code image) inputLive
  refine ⟨rkey.append rtest, ?_, decisionPC, effect.2.2.1.trans reads.sp,
    effect.2.2.2.trans inputLive, effect.2.1.trans reads.mem, registers.1.trans reads.failure,
    registers.2.2.2.1.trans reads.scalar, registers.2.2.1.trans reads.output⟩
  simp only [List.length_append, scalarEvents, validationEvents, decodedEvents_length,
    List.length_cons, List.length_nil]
  decide +kernel

end Discv5.Imported.Secp256k1ECDH.ARM64
