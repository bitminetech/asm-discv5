import Arm64.Trusted.ISA.Semantics
import Models.Discv5MessageDecryptImage

namespace Discv5.MessageDecrypt.ARM64

open Arm64

structure CallWords where
  copy : BitVec 32
  gcm : BitVec 32

structure CallRelocation (base copy gcm : BitVec 64) (words : CallWords) : Prop where
  copyTarget : decode words.copy = some (.bl (copy - (base + 128#64)))
  gcmTarget : decode words.gcm = some (.bl (gcm - (base + 152#64)))

def words (calls : CallWords) : List (BitVec 32) :=
  Image.arm64 calls.copy calls.gcm

def program (base : BitVec 64) (calls : CallWords) : Program :=
  Program.ofWords base (words calls) [] noSyscalls

def guardWords : List (BitVec 32) :=
  [0xeb170318, 0x54000343, 0xf100471f, 0x54000303, 0xd280a309, 0xeb09031f, 0x540002a8]

theorem guard_word_range (calls : CallWords) :
    ((words calls).drop 15).take 7 = guardWords := rfl

def guardInstructions : List Instr :=
  [.addSubShift .W64 .SUBS .x24 .x24 .x23 .LSL 0,
    .bCond .CC 104#64,
    .addSubImm .W64 .SUBS .xzr .x24 17 false,
    .bCond .CC 96#64,
    .moveWide .W64 .MOVZ .x9 1304 0,
    .addSubShift .W64 .SUBS .xzr .x24 .x9 .LSL 0,
    .bCond .HI 84#64]

theorem guard_decoded : guardWords.map decode = guardInstructions.map some := by
  decide +kernel

end Discv5.MessageDecrypt.ARM64
