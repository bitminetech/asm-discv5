import ImportedProofs.Secp256k1LiftX.ARM64.Children
import Proofs.P256ModPow.ARMTransfers

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (copyWords copy_effect Copied)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

def copyY : List Instr := copyWords .x19 .sp 32 64
def copyZ : List Instr := copyWords .x19 .x28 64 40

theorem publish_code : Block.publish.ops = copyY ++ copyZ ++ [movz .x0 0] := by decide +kernel

def resultY (s : State) : Word := s.readReg64 .x19 + 32#64
def resultZ (s : State) : Word := s.readReg64 .x19 + 64#64
def valueY (s : State) : Word := s.sp + 64#64
def valueOne (s : State) : Word := s.readReg64 .x28 + 40#64

def publishedMemory (s : State) : Arm64.Memory :=
  let first := writeLimbs s.mem (resultY s) (readLimbs s.mem (valueY s))
  writeLimbs first (resultZ s) (readLimbs first (valueOne s))

structure Published (s t : State) : Prop where
  memory : t.mem = publishedMemory s
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 52#64
  status : t.status = s.status
  code : t.readReg64 .x0 = 0#64

theorem publish_effect (s : State) (readY : ReadBlock s.mem (valueY s))
    (readZ : ReadBlock s.mem (valueOne s)) (writeY : WriteBlock s.mem (resultY s))
    (writeZ : WriteBlock s.mem (resultZ s)) :
    Published s (runDecoded Block.publish.ops s) := by
  let first := runDecoded copyY s
  have copiedY : Copied s first .x19 .sp 32 64 := copy_effect s _ _ _ _ (by decide) readY writeY
  have memory : first.mem = writeLimbs s.mem (resultY s) (readLimbs s.mem (valueY s)) := copiedY.memory
  have point : first.readReg64 .x19 = s.readReg64 .x19 := copiedY.saved ⟨1, by decide⟩
  have modulus : first.readReg64 .x28 = s.readReg64 .x28 := copiedY.saved ⟨10, by decide⟩
  have secondRead : ReadBlock first.mem (first.readReg64 .x28 + 40#64) := by
    rw [modulus, memory]
    exact ⟨writeWords_canRead _ _ _ _ _ _ readZ.first, writeWords_canRead _ _ _ _ _ _ readZ.second,
      writeWords_canRead _ _ _ _ _ _ readZ.third, writeWords_canRead _ _ _ _ _ _ readZ.fourth⟩
  have secondWrite : WriteBlock first.mem (first.readReg64 .x19 + 64#64) := by
    rw [point, memory]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [writeLimbs, writeWords_canWrite] using writeZ.first
    · simpa only [writeLimbs, writeWords_canWrite] using writeZ.second
    · simpa only [writeLimbs, writeWords_canWrite] using writeZ.third
    · simpa only [writeLimbs, writeWords_canWrite] using writeZ.fourth
  let second := runDecoded copyZ first
  have copiedZ : Copied first second .x19 .x28 64 40 :=
    copy_effect first _ _ _ _ (by decide) secondRead secondWrite
  rw [publish_code, run_append, run_append]
  change Published s (runDecoded [movz .x0 0] second)
  constructor
  · change second.mem = publishedMemory s
    rw [copiedZ.memory, point, modulus, memory]
    rfl
  · exact copiedZ.stack.trans copiedY.stack
  · change second.pc + 4#64 = _
    rw [copiedZ.pc, copiedY.pc]
    simp only [BitVec.add_assoc]
    rfl
  · exact copiedZ.status.trans copiedY.status
  · rfl

end Discv5.Imported.Secp256k1LiftX.ARM64
